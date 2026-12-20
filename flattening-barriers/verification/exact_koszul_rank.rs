// Exact modulo-p rank and determinant verifier for degree-p Koszul flattenings K_p(T_{q, blocks}) over F_p.
// Uses transparent u64 modular arithmetic (safe for any prime p < 2^30) and sparse pivot-column elimination.
// Usage: exact_koszul_rank <q> <p_koszul> <node_start> <prime> <b0,b1,...>

use std::collections::HashMap;
use std::env;
use std::time::Instant;

fn mod_pow(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut res = 1u64 % m;
    base %= m;
    while exp > 0 {
        if (exp & 1) == 1 {
            res = (res * base) % m;
        }
        base = (base * base) % m;
        exp >>= 1;
    }
    res
}

fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(k);
    fn rec(start: usize, n: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        let rem = k - cur.len();
        for i in start..=(n - rem) {
            cur.push(i);
            rec(i + 1, n, k, cur, out);
            cur.pop();
        }
    }
    rec(0, n, k, &mut cur, &mut out);
    out
}

fn build_jet_slices(q: usize, blocks: &[usize], m: u64, node_start: i64) -> Vec<Vec<u64>> {
    let n: usize = blocks.iter().sum();
    let mut slices = vec![vec![0u64; n * n]; q];
    for idx_i in 0..q {
        let alpha_i64 = node_start + (idx_i as i64);
        let alpha = ((alpha_i64 % (m as i64)) + (m as i64)) as u64 % m;
        let mut row_off = 0usize;
        for (j, &b) in blocks.iter().enumerate() {
            let mut pows = vec![0u64; b];
            let mut cur_p = 1u64;
            for k in 0..b {
                pows[k] = cur_p;
                cur_p = (cur_p * alpha) % m;
            }
            for d in j..n {
                let mut ff = 1u64;
                for t in 0..j {
                    ff = (ff * ((d - t) as u64)) % m;
                }
                let deriv = (ff * mod_pow(alpha, (d - j) as u64, m)) % m;
                for k in 0..b {
                    slices[idx_i][(row_off + k) * n + d] = (deriv * pows[k]) % m;
                }
            }
            row_off += b;
        }
    }
    slices
}

fn build_koszul_dense_u32(slices: &[Vec<u64>], q: usize, n: usize, pk: usize, m: u64) -> (usize, Vec<u32>) {
    let cols_idx = combinations(q, pk);
    let rows_idx = combinations(q, pk + 1);
    let n_blocks = rows_idx.len();
    assert_eq!(n_blocks, cols_idx.len(), "Expected q = 2*pk + 1");
    let size = n_blocks * n;

    let mut row_map: HashMap<Vec<usize>, usize> = HashMap::with_capacity(n_blocks * 2);
    for (ri, tup) in rows_idx.iter().enumerate() {
        row_map.insert(tup.clone(), ri);
    }

    let mut mat = vec![0u32; size * size];
    for (ci, tup_i) in cols_idx.iter().enumerate() {
        let cb = ci * n;
        for a in 0..q {
            if tup_i.contains(&a) {
                continue;
            }
            let mut pos = 0usize;
            while pos < tup_i.len() && tup_i[pos] < a {
                pos += 1;
            }
            let mut tup_j = Vec::with_capacity(pk + 1);
            tup_j.extend_from_slice(&tup_i[..pos]);
            tup_j.push(a);
            tup_j.extend_from_slice(&tup_i[pos..]);
            let ri = row_map[&tup_j];
            let rb = ri * n;
            let neg = (pos & 1) == 1;
            let sl = &slices[a];
            for rr in 0..n {
                let dst_row = (rb + rr) * size + cb;
                let src_row = rr * n;
                for cc in 0..n {
                    let v = sl[src_row + cc];
                    if v != 0 {
                        mat[dst_row + cc] = if neg { (m - v) as u32 } else { v as u32 };
                    }
                }
            }
        }
    }
    (size, mat)
}

fn mod_rank_dense_sparse_pivot(size: usize, mut mat: Vec<u32>, m: u64) -> (usize, u64) {
    let mut rank = 0usize;
    let mut det = 1u64;
    let mut nz_cols: Vec<usize> = Vec::with_capacity(size);

    for c in 0..size {
        if rank >= size {
            break;
        }
        let mut piv = size;
        for r in rank..size {
            if mat[r * size + c] != 0 {
                piv = r;
                break;
            }
        }
        if piv == size {
            det = 0;
            continue;
        }
        if piv != rank {
            let r_off = rank * size;
            let p_off = piv * size;
            for j in c..size {
                mat.swap(r_off + j, p_off + j);
            }
            if det != 0 {
                det = (m - det) % m;
            }
        }
        let piv_off = rank * size;
        let piv_val = mat[piv_off + c] as u64;
        if det != 0 {
            det = (det * piv_val) % m;
        }
        let inv = mod_pow(piv_val, m - 2, m);
        nz_cols.clear();
        for j in c..size {
            let v = mat[piv_off + j] as u64;
            if v != 0 {
                let nv = (v * inv) % m;
                mat[piv_off + j] = nv as u32;
                if j > c {
                    nz_cols.push(j);
                }
            }
        }
        for r in (rank + 1)..size {
            let r_off = r * size;
            let f = mat[r_off + c] as u64;
            if f == 0 {
                continue;
            }
            mat[r_off + c] = 0;
            let pmf = m - f;
            for &j in &nz_cols {
                let pv = mat[piv_off + j] as u64;
                let cur = mat[r_off + j] as u64;
                mat[r_off + j] = ((cur + pmf * pv) % m) as u32;
            }
        }
        rank += 1;
    }
    (rank, det)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 6 {
        eprintln!("Usage: exact_koszul_rank <q> <pk> <node_start> <prime> <b0,b1,...>");
        std::process::exit(2);
    }
    let q: usize = args[1].parse().unwrap();
    let pk: usize = args[2].parse().unwrap();
    let node_start: i64 = args[3].parse().unwrap();
    let m: u64 = args[4].parse().unwrap();
    let blocks: Vec<usize> = args[5].split(',').map(|s| s.parse().unwrap()).collect();
    let n: usize = blocks.iter().sum();

    let t0 = Instant::now();
    let slices = build_jet_slices(q, &blocks, m, node_start);
    let (size, mat) = build_koszul_dense_u32(&slices, q, n, pk, m);
    let t_build = t0.elapsed().as_secs_f64();
    let t1 = Instant::now();
    let (rank, det) = mod_rank_dense_sparse_pivot(size, mat, m);
    let t_elim = t1.elapsed().as_secs_f64();
    let full = rank == size;
    println!(
        "{{\"q\":{},\"pk\":{},\"n\":{},\"blocks\":{:?},\"node_start\":{},\"prime\":{},\"size\":{},\"rank\":{},\"defect\":{},\"det_mod_p\":{},\"full_rank\":{},\"build_sec\":{:.3},\"elim_sec\":{:.3}}}",
        q, pk, n, blocks, node_start, m, size, rank, size - rank, det, full, t_build, t_elim
    );
}
