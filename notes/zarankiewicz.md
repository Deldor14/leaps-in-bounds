# Zarankiewicz numbers

## Conventions

Guy's tables and OEIS A001197, A001198 and A006616 give k_t(n), the fewest 1s that force a t × t submatrix of 1s, which is z(n;t) + 1. OEIS A072567 and A350304 give z(n;2) and z(n;3) themselves, and A339635 gives n² − z(n;t). Collins et al. (2016), Tan (2022) and Davies use z directly.

For n ≤ 2t the values have closed forms, z(n;t) = n² − 2n + 2t − 1 for t + 1 ≤ n ≤ 2t − 1 and 4t² − 3t − 1 for n = 2t (Balbuena et al. 2007, Theorem 1.2, and Griggs and Ouyang 1997 for n = 2t), which the tables agree with. Collins et al.'s Table 7 breaks this at z(10;6) = 95, which should be 91.

## Simulated annealing

Flip one entry at a time, with energy −(number of 1s) + 1.5 × (number of t × t submatrices of 1s), at a temperature cycling between about 0.2 and 0.6. The change in the penalty from flipping (i, j) is the number of (t − 1) × (t − 1) submatrices of 1s in the rows that have a 1 in column j and the columns that have a 1 in row i, found with bitmasks. About 10^8 flips per run take seconds for n ≤ 20 and a few minutes for n = 40.

With 3 or 4 runs of 10^8 flips, it reached the published values of z(n;2) for all n ≤ 32, z(n;3) for n ≤ 15 and n = 17, z(n;4) for n ≤ 13 and z(n;5) for n ≤ 13 and n = 15. z(14;5) = 150 and z(16;5) = 192 took a run of up to 2 × 10^9 flips each. It fell short at z(16;3) = 128 (127 after six runs of 10^9 flips) and at z(n;3) for 18 ≤ n ≤ 24, by 1 at n = 18 and by 19 at n = 24, where the best matrices are cyclic or highly symmetric.

## Circulant matrices

A circulant matrix has each row the one above shifted one place, so it's given by the set S of columns of 1s in row 0, and it's K_{t,t}-free if no t − 1 other rows share t columns of 1s with row 0. A depth-first search over S containing 0, pruning on that test, is exhaustive in seconds for n ≤ 40 and t ≤ 5.

The largest circulants give the best known matrices for z(24;3) = 240 (Davies's), z(26;3) ≥ 260 and z(16;4) ≥ 160, and for z(n;3) at n = 27, 28 and 30 they beat simulated annealing by a wide margin (330 against 305 at n = 30). They are poor for t = 2, where |S| ≤ 6 for n ≤ 40, and for t = 5. Simulated annealing started from the best circulant added nothing to it for t = 3 and n = 27, 28 and 30.

## Deleting and adding rows and columns

Deleting a row and a column, or adding them, moves a matrix to the next n, and the result can then be filled greedily. From the 28 × 28 circulant, deleting a row and a column that cross at a 1 gives 287 at n = 27, and no other pair gives more after filling. Rewriting a circulant matrix in Hankel form `H[i, j] = row_0[(i + j) mod n]` makes it diagonally symmetric (`H = H^T`), so deleting any k indices symmetrically (principal submatrix deletion) preserves symmetry; on the 28 × 28 circulant of weight 308, deleting a 2 × 2 all-ones principal submatrix (`{0, 1}`) leaves weight 268 at n = 26, and deleting a 3 × 3 principal submatrix of weight 8 (`{0, 1, 4}`) leaves weight 250 at n = 25. Adding to it a row and a column with 4 1s each, the most that create no 3 × 3 submatrix of 1s (found by exhaustive search), gives 316 at n = 29. Simulated annealing started there, at temperatures between 0.05 and 0.25, reached 318 in each of 4 runs of 2 × 10^8 flips, and started from 287 and 318 it added nothing. The 30 × 30 circulant does worse: deleting one row and column gives 309 at n = 29, and deleting three gives at most 272 at n = 27 in 3000 random choices.

## Other groups

Replacing the cyclic group by a group G of order n, with row x having its 1s in the columns xS, gives a matrix with no t × t submatrix of 1s if |S ∩ g_2 S ∩ ... ∩ g_t S| ≤ t − 1 for all distinct g_2, ..., g_t other than the identity. The same depth-first search over S for 69 groups of orders 14 to 18, 24 to 30 and 33 to 40 (direct and semidirect products of cyclic groups, dicyclic groups and the Heisenberg group of order 27, which miss some groups of orders 16, 18, 24, 36 and 40) gave more than the cyclic group only for z(25;3), 250 from Z_5 × Z_5 against 225, and z(16;5), 192 from Z_4 × Z_4 against 176. Every row of such a matrix has the same number of 1s.

## Diagonally symmetric search, relaxation and Z3 Exact-SAT LNS

- **Symmetrizability of Davies's extremal matrices (n = 17..24, t = 3)**: Testing whether a square matrix M admits a column permutation α with `M[i, α(j)] = M[j, α(i)]` in Z3 shows that Davies's extremal witnesses for n = 18..24 and `witness-138-six` at n = 17 are all equivalent under row/column permutations to diagonally symmetric matrices (`A = A^T`), whereas `witness-138` at n = 17 is not symmetrizable even though its row and column degree multisets match.
- **Symmetric simulated annealing**: Restricting bit-parallel simulated annealing to `A = A^T` halves the number of decision variables to `n(n + 1)/2` and automatically enforces equal row and column degree distributions (`d_r = c_r`). Using penalized multi-threaded SA (`obj = ones - λ E` with `λ ∈ [2.15, 3.40]` so adding an off-diagonal pair of two 1s cannot pay for a violation) followed by fixed-weight symmetric swap SA reached weights 145, 176 and 193 for `(n, t) = (15, 4)`, `(17, 4)` and `(18, 4)` within seconds per run.
- **Negative results on asymmetric relaxation and Z3 Exact-SAT LNS**: Starting from the symmetric lower-bound matrices (`250` and the `Z_5 × Z_5` weight-250 Cayley sum-matrix at `(25, 3)`, `268` at `(26, 3)`, `287` at `(27, 3)`, `308` at `(28, 3)`, `330` at `(30, 3)`, and `129, 145, 160, 176, 193` for `n = 14..18, t = 4`), both unconstrained 1-bit flip simulated annealing (10 threads, 25–55 s per target) and Z3 5.1.0 `QF_FD` Exact-SAT Large Neighborhood Search (8 parallel workers, 40–65 s per target, 183–365 iterations reconstructing `k ∈ {2, 3, 4}` rows or columns at once using inclusion-maximal fixed-row intersection masks plus Hamming-distance diversification jumps) failed to increase any weight by 1. The lowest residual violation counts seen at `+1` target weight were `E = 2` at `(14, 4)` target 130 and `(17, 4)` target 177, and `E = 9` (from 250 Hankel deletion) or `E = 20` (from `Z_5 × Z_5`) at `(25, 3)` target 251.
- **Non-Lean 11-point block obstruction for `z(24, 25; 3, 3) ≤ 249`**: Enumerating all 21 isomorphism classes of compatible 5-blocks of size `m ≥ 7` on 11 points (via individualization-refinement without nauty) and all 18 cliques of `30 - 2m` compatible 4-blocks confirms no 23-block family (sizes ≤ 5, pairwise intersection ≤ 2) achieves minimum point load ≥ 9 (`min_load` values are 5 at 7 and 13 at 8). Assuming `z(24, 24; 3, 3) = 240`, this yields `z(24, 25; 3, 3) ≤ 249` and row-deletion bounds `259, 279, 300, 322, 344, 367` for `n = 25..30, t = 3`; formalizing these in `formal/` would first require formalizing `z(24; 3) ≤ 240`.

## Roman, row-deletion and closed-form upper bounds

Three elementary pure-kernel upper bound arguments are formalized in `formal/LeapsInBounds/Proofs/ZarankiewiczUpper.lean` (no `native_decide`):

- **Roman (1975) rectangular convexity bound**: double-counting t-element row subsets against column degrees gives `∑ c, choose (deg c) t ≤ (t - 1) * choose m t` on K_{t,t}-free m × n matrices, and combining with the discrete tangent inequality `choose k (t - 1) * d ≤ choose d t + (t - 1) * choose (k + 1) t` yields `Z(m, n, t, t) ≤ ((t - 1) * choose m t + n * (t - 1) * choose (k + 1) t) / choose k (t - 1)` for any k ≥ t - 1. On square m = n matrices this is tight at projective-plane-like parameters for t = 2.
- **Iterated row-deletion averaging**: deleting each row from an (m + 1) × n K_{t,t}-free matrix and summing over all m + 1 rows yields `Z(m + 1, n, t, t) ≤ ⌊(m + 1) * Z(m, n, t, t) / m⌋`. Starting from an m × n rectangular Roman base with m ≤ n − 1 strictly beats square Roman alone at many parameters, including t = 2 (n ∈ {10..12, 18..20, 28..30, 37..40}) and t = 3 (n = 27 from m = 24, n = 30 from m = 24).
- **Zero-counting pigeonhole bounds for n ≤ 2t**: partitioning rows by zero counts forces at least `2n - 2t + 1` zeros when `t ≤ n ≤ 2t - 1` (`z(n; t) ≤ n^2 - 2n + 2t - 1`) and at least `3t + 1` zeros when `n = 2t` (`z(2t; t) ≤ 4t^2 - 3t - 1`).

Limits of these methods: Roman convexity + row deletion uses only single-column degree convexity and ignores global finite-geometric obstructions and parity constraints. Consequently it remains loose where exact finite-geometry/polarity bounds or SAT/ILP refutations are known (such as intermediate t = 2 orders between q^2 + q + 1 values and small t ≥ 3 instances); closing those gaps requires formalizing projective/elliptic-curve/polarity degree refinements or importing LRAT/SAT refutations rather than tuning k or m.
