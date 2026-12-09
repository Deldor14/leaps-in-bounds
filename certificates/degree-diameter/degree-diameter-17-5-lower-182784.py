"""Deterministic sparse6 generator for N(17, 5) >= 182784 via exact false-twin lift.

Starts from K. Hashimoto's 16-regular route-chart lift G(16, 5) of order 168 * 4^5 = 172032
and diameter 5 (Zenodo DOI: 10.5281/zenodo.24732729), and adds 10752 false twins
(42 base vertices x 256 fiber vertices in the hyperplane x_0 = 0 of GF(4)^5).
This forms an exact 2-packing achieving the theoretical maximum |S| = 172032 / 16 = 10752:
every original vertex gets degree 17, every twin has degree 16, and diameter remains 5.
"""
import sys
import numpy as np


def build_gf4():
    add = np.array([[i ^ j for j in range(4)] for i in range(4)], dtype=np.int32)
    mul = np.array([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]], dtype=np.int32)
    return add, mul


def encode_sparse6_edges(n, high_arr, low_arr):
    # high_arr > low_arr, sorted lexicographically by (high, low)
    k = max(1, (n - 1).bit_length())
    if n < 63:
        head_vals = [n]
    elif n < 258048:
        head_vals = [63, (n >> 12) & 63, (n >> 6) & 63, n & 63]
    else:
        head_vals = [63, 63] + [(n >> (6 * j)) & 63 for j in range(5, -1, -1)]
    m = len(high_arr)
    prev_v = np.empty(m, dtype=np.int64)
    prev_v[0] = 0
    prev_v[1:] = high_arr[:-1]
    diff = high_arr - prev_v
    jumps = diff > 1
    n_pairs = m + int(np.sum(jumps))
    flags = np.zeros(n_pairs, dtype=np.uint8)
    xs = np.zeros(n_pairs, dtype=np.int64)
    jump_offsets = np.cumsum(jumps)
    low_pos = np.arange(m, dtype=np.int64) + jump_offsets
    jump_pos = low_pos[jumps] - 1
    flags[jump_pos] = 1
    xs[jump_pos] = high_arr[jumps]
    non_jump = ~jumps
    flags[low_pos[non_jump]] = (diff[non_jump] == 1).astype(np.uint8)
    flags[low_pos[jumps]] = 0
    xs[low_pos] = low_arr
    shifts = np.arange(k - 1, -1, -1, dtype=np.int64)
    x_bits = ((xs[:, None] >> shifts[None, :]) & 1).astype(np.uint8)
    pair_bits = np.hstack([flags[:, None], x_bits]).ravel()
    padding = (-len(pair_bits)) % 6
    if padding:
        pair_bits = np.concatenate([pair_bits, np.ones(padding, dtype=np.uint8)])
    six = pair_bits.reshape(-1, 6)
    vals = ((six[:, 0] << 5) | (six[:, 1] << 4) | (six[:, 2] << 3) | (six[:, 3] << 2) | (six[:, 4] << 1) | six[:, 5]) + 63
    return b":" + bytes(v + 63 for v in head_vals) + vals.astype(np.uint8).tobytes() + b"\n"


def main():
    add, mul = build_gf4()
    n_B, M, N, u = 4, 7, 6, 4
    pi = [[3, 1, 2, 0], [3, 1, 2, 0], [1, 3, 0, 2], [2, 0, 3, 1]]
    gamma = [[38, 34, 19, 5], [1, 26, 11, 28], [27, 19, 34, 36], [26, 21, 6, 11]]
    H_ord = M * N
    u_pow = [pow(u, y, M) for y in range(N)]
    V_c = n_B * H_ord
    step = np.zeros((V_c, 4), dtype=np.int32)
    for b in range(n_B):
        for h in range(H_ord):
            x1, y1 = divmod(h, N)
            c = b * H_ord + h
            for t in range(4):
                x2, y2 = divmod(gamma[t][b], N)
                nh = ((x1 + u_pow[y1] * x2) % M) * N + ((y1 + y2) % N)
                step[c, t] = pi[t][b] * H_ord + nh

    n_fib = 4 ** 5
    s = 5
    coords = np.zeros((n_fib, s), dtype=np.int32)
    tmp = np.arange(n_fib, dtype=np.int32)
    for idx in range(s):
        coords[:, idx] = tmp % 4
        tmp //= 4
    pows = 4 ** np.arange(s, dtype=np.int32)

    A = np.array([
        [[2, 1, 0, 0, 1], [3, 0, 1, 3, 1], [0, 2, 0, 2, 1], [2, 0, 2, 1, 1], [1, 1, 1, 1, 3]],
        [[1, 2, 2, 0, 2], [2, 2, 1, 2, 1], [1, 2, 1, 0, 3], [1, 1, 3, 3, 0], [1, 1, 2, 2, 2]],
        [[0, 2, 2, 2, 1], [2, 3, 1, 3, 1], [1, 3, 1, 2, 0], [1, 2, 2, 2, 3], [0, 2, 1, 2, 0]],
        [[3, 3, 0, 0, 2], [3, 3, 1, 0, 3], [0, 3, 0, 1, 0], [3, 1, 1, 3, 0], [1, 2, 0, 3, 1]],
    ], dtype=np.int32)
    B = np.array([
        [1, 2, 1, 0, 1],
        [2, 1, 0, 0, 3],
        [1, 1, 2, 0, 3],
        [1, 0, 3, 0, 0],
    ], dtype=np.int32)

    n0 = V_c * n_fib
    adj = np.empty((n0, 16), dtype=np.int32)
    col = 0
    for t in range(4):
        ax = np.zeros((n_fib, s), dtype=np.int32)
        for j in range(s):
            for i in range(s):
                if A[t, i, j] != 0:
                    ax[:, i] = add[ax[:, i], mul[A[t, i, j], coords[:, j]]]
        nc = step[:, t][:, None] * n_fib
        for lam in range(4):
            y = add[ax, mul[lam, B[t]][None, :]]
            adj[:, col] = (nc + (y * pows[None, :]).sum(axis=1)[None, :]).ravel()
            col += 1

    # Base graph edges (high > low), sorted by (high, low)
    s_adj = np.sort(adj, axis=1)
    highs_2d = np.broadcast_to(np.arange(n0, dtype=np.int64)[:, None], (n0, 16))
    mask = s_adj < highs_2d
    base_high = highs_2d[mask]
    base_low = s_adj[mask].astype(np.int64)

    # Exact 2-packing: 42 base vertices x 256 fiber vertices (x_0 == 0, i.e., x % 4 == 0)
    C_set = [
        0, 1, 2, 8, 9, 10, 12, 13, 14, 19, 21, 23, 26, 27, 28, 30, 34, 35, 36, 40, 41,
        127, 128, 129, 135, 136, 137, 139, 140, 141, 144, 146, 148, 153, 154, 155, 156, 157, 161, 162, 163, 167,
    ]
    fib_idx = np.arange(0, n_fib, 4, dtype=np.int64)
    clone_sources = np.concatenate([c * n_fib + fib_idx for c in C_set])
    n_clones = len(clone_sources)

    # Clone edges: each new vertex n0 + i connects to sorted adj[clone_sources[i]] (all < n0 + i)
    clone_nbs = np.sort(adj[clone_sources], axis=1).astype(np.int64)
    clone_high = np.repeat(np.arange(n0, n0 + n_clones, dtype=np.int64), 16)
    clone_low = clone_nbs.ravel()

    high_arr = np.concatenate([base_high, clone_high])
    low_arr = np.concatenate([base_low, clone_low])
    sys.stdout.buffer.write(encode_sparse6_edges(n0 + n_clones, high_arr, low_arr))


if __name__ == "__main__":
    main()
