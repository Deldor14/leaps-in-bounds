# Book Ramsey numbers

Lower-bound searches look for a graph on `V` vertices with no `B_m` (book with `m` pages) and no `B_n` in the complement, which gives `R(B_m, B_n) >= V + 1`. Below, `L_mono(m, n) = max(R(B_{m-1}, B_n), R(B_m, B_{n-1}))` is the lower bound implied by monotonicity, and `upper` is the best known upper bound. Searches covered the off-diagonal pairs `(m, n)` with `m <= n <= 11`.

## Lower bounds: circulant and Abelian Cayley graphs

- **One-block circulants, exhaustively:** all symmetric connection sets `S = -S` in `Z/VZ`, for `V = 5..43` (the minimising-excess version below) and in particular `V <= 37`. This is enough for every `R(B_1, B_n)` and the Paley cases; elsewhere it falls 1 to 4 short of the records. `R(B_3, B_8) >= 22` comes from `V = 21`, with no circulant at `V = 22`. One-block circulants gave only `(3, 9)` 23, `(5, 11)` 30 and `(6, 11)` 31, all beaten by the constructions below.
- **Non-cyclic Abelian groups:** exhaustive search over `(Z/5Z)^2`, `(Z/3Z)^3`, `(Z/2Z)^5` and `Z/4Z x Z/8Z` gave nothing beyond one-block circulants.

## Lower bounds: block-circulant tabu search

Three searches, each minimising the total excess of common neighbours (or common non-neighbours) over all pairs of vertices, run from `upper - 1` vertices downwards over every `(m, n)` with `m <= n <= 11`:

- circulant graphs on `Z_v`, exhaustively (above);
- tabu search over all graphs (single edge flips), which matches the records up to about 28 vertices, such as every `R(B_2, B_n)` and `R(B_3, B_n)` for `n <= 7`;
- tabu search over block-circulant graphs: `b` blocks of `k` vertices, each rotated by `Z_k`, plus 0 to 2 fixed vertices joined to all or none of each block, one variable per edge orbit (at most 200 variables), trying every decomposition `v = bk + f`, fewest variables first. A bit-parallel implementation was used for `k = 2` and `k = 4` blocks.

Together these matched the known lower bound for all 51 constants that had one. Two blocks give most of the records from 22 vertices up; `(4, 6)` came from 3 blocks of 7 and `(7, 10)` from 5 blocks of 7. Constructions that went beyond one-block circulants:

- `R(B_3, B_9) >= 25` (`2 x 12 = 24` vertices; upper bound `26`), `R(B_4, B_11) >= 29` (`4 x 7`; `32`), `R(B_5, B_8) >= 27` (`2 x 13`; `28`), `R(B_6, B_9) >= 31` (`2 x 15`; `32`), `R(B_6, B_10) >= 31` (`2 x 15`; `34`), `R(B_6, B_11) >= 35` (`2 x 17`; `36`).
- `R(B_6, B_10) >= 33` from 4 blocks of `Z/8Z` (upper bound `34`), above the two-block 31.
- `R(B_4, B_10) >= 28` from a 27-vertex 3-block circulant over `Z/9Z` (upper bound `30`), and `R(B_8, B_11) >= 38` from a 37-vertex witness.
- No witness one above the known lower bound was found for the six pairs at gap 1 to the literature upper bound: `(4, 7)` on 22 vertices, `(5, 7)` on 25, `(4, 9)` on 27, `(7, 9)` on 33, `(7, 11)` and `(8, 10)` on 37 (two runs with different seeds, up to 12000 moves and 16 restarts per decomposition; the best for `(4, 7)` left 3 violated units).

## Lower bounds: SAT with symmetric ansatze

- CaDiCaL on `(4, 8)` at `V = 24`: the 1-block `Z/24Z`, 2-block `2 x Z/12Z` and 3-block `3 x Z/8Z` ansatze are UNSAT; a 4-block `4 x Z/6Z` ansatz is SAT, giving `R(B_4, B_8) >= 25` (upper bound `26`).
- `(5, 10)` at prime order `V = 29`, where 1-block `Z/29Z` is UNSAT: 3 orbits of `Z/9Z` plus 2 fixed apex vertices (`3 x 9 + 2 = 29`) is SAT, giving `R(B_5, B_10) >= 30` (upper bound `32`).

### Systematic runs at `upper - 1` and one above the lower bound

CaDiCaL 1.9.5 (through PySAT) on the graphs with a given number of vertices invariant under a group: one variable per edge orbit, and the two conditions encoded with sequential counters for one representative of each orbit of vertex pairs. Ansatze: block-circulant with `b` blocks of `Z/kZ` (`k >= 3`) plus 0 to 2 fixed vertices; the same with every block also reflected (`x -> -x`); and Cayley graphs of `Z/aZ x Z/bZ` and of the semidirect products `Z/aZ rtimes_r Z/bZ` (dihedral groups included). Each ran for at most 180 s. The encoder agrees with the exhaustive circulant search on 25 cases and with the `(4, 8)` results at 24 vertices above.

No witness was found at `upper - 1` for twelve pairs: 164 of the 220 ansatze are UNSAT and 56 timed out. `k x b + f` below means `b` blocks of `Z/kZ` plus `f` fixed vertices, and `r` marks the reflected version.

| Pair | Vertices | UNSAT | Timed out |
| --- | --- | --- | --- |
| (4, 7) | 22 | 17 of 19 | `4x5+2`, `3x7+1` |
| (5, 7) | 25 | 15 of 19 | `5x5+0`, `4x6+1`, `3x8+1`, `3x8+1 r` |
| (3, 9) | 25 | 16 of 19 | `5x5+0`, `4x6+1`, `3x8+1` |
| (4, 8) | 25 | 16 of 19 | `5x5+0`, `4x6+1`, `3x8+1` |
| (4, 9) | 27 | 15 of 18 | `5x5+2`, `3x9+0`, `3x9+0 r` |
| (5, 8) | 27 | 15 of 18 | `5x5+2`, `3x9+0`, `3x9+0 r` |
| (6, 9) | 31 | 11 of 16 | `6x5+1`, `5x6+1`, `5x6+1 r`, `3x10+1`, `3x10+1 r` |
| (7, 9) | 33 | 11 of 16 | `11x3+0`, `8x4+1`, `4x8+1`, `3x11+0`, `3x11+0 r` |
| (6, 10) | 33 | 11 of 16 | `11x3+0`, `8x4+1`, `4x8+1`, `3x11+0`, `3x11+0 r` |
| (6, 11) | 35 | 11 of 16 | `7x5+0`, `5x7+0`, `5x7+0 r`, `3x11+2`, `3x11+2 r` |
| (7, 11) | 37 | 13 of 22 | `9x4+1`, `7x5+2`, `6x6+1`, `6x6+1 r`, `5x7+2`, `5x7+2 r`, `4x9+1`, `3x12+1`, `3x12+1 r` |
| (8, 10) | 37 | 13 of 22 | `9x4+1`, `7x5+2`, `6x6+1`, `6x6+1 r`, `5x7+2`, `5x7+2 r`, `4x9+1`, `3x12+1`, `3x12+1 r` |

So every Cayley graph of these groups, every circulant, and every block-circulant graph with two blocks (plus 0 to 2 fixed vertices) is excluded at `upper - 1`; what's left are the ansatze with three or more blocks listed above, and graphs without such symmetry. These UNSAT results aren't certificates: an upper bound needs a Lean proof.

The same search one vertex above the known lower bound, for eight more pairs, also found no witness: 122 of 160 ansatze are UNSAT and 38 timed out.

| Pair | Vertices | UNSAT | Timed out |
| --- | --- | --- | --- |
| (3, 8) | 22 | 18 of 19 | `3x7+1` |
| (3, 10) | 25 | 15 of 19 | `5x5+0`, `4x6+1`, `3x8+1`, `3x8+1 r` |
| (3, 11) | 28 | 17 of 21 | `7x4+0`, `4x7+0`, `3x9+1`, `3x9+1 r` |
| (4, 10) | 28 | 17 of 21 | `7x4+0`, `4x7+0`, `3x9+1`, `3x9+1 r` |
| (4, 11) | 29 | 12 of 16 | `7x4+1`, `4x7+1`, `3x9+2`, `3x9+2 r` |
| (5, 10) | 30 | 19 of 27 | `10x3+0`, `7x4+2`, `6x5+0`, `5x6+0`, `5x6+0 r`, `4x7+2`, `3x10+0`, `3x10+0 r` |
| (5, 11) | 33 | 11 of 16 | `11x3+0`, `8x4+1`, `4x8+1`, `3x11+0`, `3x11+0 r` |
| (8, 11) | 38 | 13 of 21 | `19x2+0`, `9x4+2`, `6x6+2`, `6x6+2 r`, `4x9+2`, `4x9+2 r`, `3x12+2`, `3x12+2 r` |

In particular for `(3, 10)` no circulant, two-block or Cayley witness exists on 25 vertices, so it stays at its monotonicity baseline `L_mono = 25`. The `(5, 11)` row was a search at `upper - 1`.

## Lower bounds: non-Abelian Cayley graphs

Switching from Abelian to non-Abelian groups unlocked witnesses where cyclic and Abelian Cayley graphs failed:

- `R(B_3, B_11) >= 28` (`V = 27`, Cayley graph on `Z/9Z rtimes_4 Z/3Z`; upper bound `30`),
- `R(B_5, B_11) >= 31` (`V = 30`, Cayley graph on the dihedral group `D_15`; upper bound `34`),
- `R(B_7, B_9) >= 33` (`V = 32`, Cayley graph on `Z/4Z rtimes_3 Z/8Z`, matching the literature bound `33`).

## Lower bounds: further exhaustive negative searches

All exhaustive enumerations below were written in Bend 2 and cross-checked byte-for-byte against compiled Lean 4, on 3 CPU threads. None produced a witness improving an open cell.

- **Direct circulant and 2-block sweeps, and unrestricted simulated annealing, at 22, 24 and 25 vertices.** Exhaustive enumeration gave 0 hits for `(4, 7)` at `v = 22` (`C1`: `2,048` graphs; canonical `C2`: `99,264` = `2,097,152` raw, `6.5 ms`), `(4, 8)` at `v = 24` (`C1`: `4,096`; canonical `C2`: `732,160` = `16,777,216` raw, `25.9 ms`, independently confirming the `Z/24Z` and `2 x Z/12Z` UNSAT results above) and `(4, 8)` at `v = 25` (`C1`: `4,096`, `1.2 ms`). Unrestricted guided Metropolis simulated annealing (3 seeds x 60 s each, `155M` to `204M` moves per run) also returned 0 of 3 on all three (best energies `13`, `22` and `60`).
- **Non-metacyclic and transitive group actions (`303,200` unique graphs across 12 open cells).** Exhaustive search over 11 untried actions (21 open runs, `739,456` evaluations, `33 ms` total in Bend 2 and `216 ms` in Lean 4) found 0 hits: `F_21 + 1` (`v = 22`, `2,048` graphs) on `(3, 8)` and `(4, 7)`; `SL(2, 3) + 1` (`8,192`), `A_4 x Z/2Z + 1` (`65,536`) and `S_4 + 1` (`131,072`) at `v = 25` on `(3, 9)`, `(3, 10)` and `(4, 8)`; `Heis(3)` (`v = 27`, `8,192`) on `(4, 9)` and `(5, 8)` (together with the Abelian and semidirect-product SAT results above, all 5 finite groups of order 27 are excluded for those two pairs); `Heis(3) + 1` (`16,384`) and `PSL(2, 7) / S_3` (`32`) at `v = 28` on `(3, 11)` and `(4, 10)`; `Heis(3) + 2` (`65,536`) and `PSL(2, 7) / S_3 + 1` (`64`) at `v = 29` on `(4, 11)`; `A_5 / Z_2` (`v = 30`, `2,048`) on `(5, 10)`; and `A_5 / Z_2 + 1` (`v = 31`, `4,096`) on `(6, 9)`. Validation on known bounds found real non-metacyclic Cayley witnesses (`F_21` gave 21 hits on `(4, 6)` and 42 on `(4, 7)`; `Heis(3)` gave 9 hits on `(2, 11)` and 9 on `(3, 11)`).
- **Exhaustive `2 x Z/19Z` (`19x2+0`) sweep for `(8, 11)` at `v = 38`.** This settles the ansatz that timed out at 180 s in the CaDiCaL table, the last unresolved 2-block circulant ansatz across the open cells. Quotienting losslessly by `Aut(Z/19Z)/{+-1} x S_2` (`14,602` canonical `(S_A, S_B)` pairs) and `Z/19Z` block-B shifts (`27,596` necklaces), together with a sound single-block necessary filter (`6,073` surviving pairs), reduced all `2^37 = 137,438,953,472` graphs to `167,590,508` canonical graphs (verified exact against unreduced brute force at `k = 5, 7` over 40 triples with 0 mismatches). Result: 0 hits, median `0.47 s` in Bend 2 and `5.26 s` in Lean 4 (3 repeats, 3 CPU threads). Validation on `(9, 10)` at `v = 38` (`7,467` surviving pairs, `206,059,332` canonical graphs) found 2 canonical hits in `0.45 s`.

## Upper bounds: codegree-deficit parity and strongly regular rigidity

### Slack-budget analysis

For any `B_m`-free graph `G` on `p` vertices whose complement is `B_n`-free, combining Goodman's triangle-count identity with the book codegree caps `c_G(u, v) <= m - 1` (red edges) and `c_{G^c}(u, v) <= n - 1` (blue edges) gives the exact integer identity

    2D + sum_i (g_max - g(d_i)) = B_raw(p, m, n) = p * g_max + p(p - 1)(n + 1 - p),

where `g(d) = (3(p - 1) - (n - m))d - 3d^2`, `g_max = max_d g(d)`, and `D >= 0` is the total red-plus-blue codegree deficit. Handshaking inside each vertex's red and blue neighborhoods forces the row deficits to satisfy `row_red(i) == d_i(m - 1) (mod 2)` and `row_blue(i) == (p - 1 - d_i)(n - 1) (mod 2)`. Subtracting each vertex's minimum combined cost `c_min = min_d [(g_max - g(d)) + (d(m - 1) mod 2) + ((p - 1 - d)(n - 1) mod 2)]` and the global degree-sum parity penalty (when the unique minimizer has `p * d*` odd) gives the effective deficit budget `B_eff(p, m, n)`.

Evaluating `B_eff` at `p = upper - 1` across the 20 pairs with `m <= n <= 11` whose upper bound was then `2(m + n) + 2` (`rousseau-sheehan-1978`; `(4, 7)` at `23` from `lidicky-mckinley-pfender-van-overberghe-2024`) separates them into four regimes:

- **Zero slack (`B_eff = 0`, exact SRG rigidity):** the gap-2 cells `(5, 7)` (`p = 25`), `(7, 9)` (`p = 33`), `(8, 10)` (`p = 37`) (settled in Dai and Lin, arXiv:2606.07214, and Kalfus and Lidicky, arXiv:2606.05629), plus `(4, 8)` (`p = 25`) and `(6, 10)` (`p = 33`) at gap 4 with even `n`, and `(5, 8)` (`p = 27`), `(6, 9)` (`p = 31`), `(8, 11)` (`p = 39`) at gap 3 with `n - 1` nonsquare. Every avoiding graph at `p = 2(m + n) + 1` collapses to a unique strongly regular parameter set whose eigenvalues are excluded spectrally.
- **Small positive slack (`B_eff / p < 1`):** `(7, 11)` at `p = 37` (`B_eff = 36`, `B_eff / p = 0.973`, odd `n` at gap 4, direct structural twin of `(5, 9)` at `p = 29` with `B_eff = 28`, `0.966`) and `(4, 10)` at `p = 29` (`B_eff = 28`, `0.966`, gap 6 with even `n`).
- **Medium slack (`B_eff / p = 2.0`):** all four gap-5 cells `(3, 8)` (`p = 23`, `B_eff = 46`), `(4, 9)` (`p = 27`, `54`), `(5, 10)` (`p = 31`, `62`) and `(6, 11)` (`p = 35`, `70`).
- **Large slack (`B_eff / p >= 2.88`):** `(3, 9)` (`p = 25`, `B_eff = 72`), `(5, 11)` (`p = 33`, `96`), `(3, 10)` (`p = 27`, `108`), `(4, 11)` (`p = 31`, `124`), `(3, 11)` (`p = 29`, `144`), and `(4, 7)` at `p = 22` (`B_eff = 132`, `B_eff / p = 6.0`, two below the Rousseau-Sheehan bound `24`).

In general at `p = 2(m + n) + 1`, rewriting the degree quadratic as `12 q(d) = (6d - 12n + 7g)^2 - g^2` (`g = n - m`) shows `B_eff = 0` occurs only for `g in {0, 1, 2, 3}` or (`g = 4` with `n` even), never for odd `n` at gap 4 or for any `g >= 5`.

### Parameterized theorems (`formal/LeapsInBounds/Proofs/BookRamseyGap34.lean`)

Two general upper-bound families, proved with no `native_decide` and only standard axioms:

- **Gap four (`upperBound_sub_four`):** `R(B_{n-4}, B_n) <= 4n - 7` for even `n >= 6` whenever an odd prime `q != 17` divides `4n + 9`. Codegree balance plus odd/even neighborhood parity forces `D = 0` and `(2n - 4)`-regularity, pinning `G` to `srg(4n - 7, 2n - 4, n - 5, n)`. The shifted adjacency matrix `M = 8A - 3J + 20I` satisfies `M^2 = (4n + 9)(16I + J)`, so `M mod q` is nilpotent (`tr = 0`), contradicting `17(4n - 7) == -272 != 0 (mod q)`. This covers every even `n` with `6 <= n < 70` (at `n = 70`, `4n + 9 = 289 = 17^2` is a square and `srg(273, 136, 65, 70)` is spectrally feasible). For `n <= 11` it gives `(4, 8) <= 25` (`q = 41`, `upper_4_8`) and `(6, 10) <= 33` (`q = 7`, `upper_6_10`), and re-proves `(2, 6) <= 17` (`q = 3` or `11`; proved by enumeration in `black-leven-radziszowski-2011`).
- **Gap three (`upperBound_sub_three`):** `R(B_{n-3}, B_n) <= 4n - 5` for every `n >= 4` with `n - 1` nonsquare. Codegree balance forces `D = 0` and `d_i in {2n - 4, 2n - 3}`; neighborhood handshaking eliminates `2n - 3` for both parities of `n` (red neighborhood when `n` is odd, blue when `n` is even), pinning `G` to `srg(4n - 5, 2n - 4, n - 4, n - 2)`. The centered integer matrix `M = p(A + I) - (2n - 3)J` (`p = 4n - 5`) satisfies `M^3 = (n - 1) p^2 M` and `tr(M) = 2(n - 1)p != 0`; summing its real eigenvalues in `{0, +-p * sqrt(n - 1)}` forces `sqrt(n - 1)` rational, contradicting `n - 1` nonsquare. For `n <= 11` it gives `(8, 11) <= 39` (`n - 1 = 10`, `upper_8_11`, certificate `book-ramsey-8-11-upper-39`), `(5, 8) <= 27` (`n - 1 = 7`, `upper_5_8`) and `(6, 9) <= 31` (`n - 1 = 8`, `upper_6_9`), and re-proves `(3, 6) <= 19` (`lidicky-pfender-2017`, flag algebras), `(4, 7) <= 23` (`lidicky-mckinley-pfender-van-overberghe-2024`, flag algebras), and boundary `(1, 4) <= 11` (`rousseau-sheehan-1978`, Theorem 1).

The cell-specific proofs for `(4, 8)`, `(5, 8)`, `(6, 9)` and `(6, 10)` are in `formal/LeapsInBounds/Proofs/BookNearDiagonal/`.

### Where the method stops and why

- **Odd `n` at gap 4, `(7, 11)` at `p = 37`:** The exact parametric histogram and clean-split classifier of `BookRamsey59.lean` reproduces `(5, 9)` (`129` parity-valid histograms, `10` relaxed survivors across 6 histograms) and gives `272` histograms and `32` survivors across 11 histograms (all supported on degrees `{16, 17, 18}`) for `(7, 11)`. Beyond new or widened branches (`[4, 32, 1]`, `[0, 30, 7]`, `[1, 30, 6]`, `[3, 34, 0]` with `|T| = 4`, `[5, 32, 0]`), the Case IV analogue (`[1, 36, 0]`, one clean vertex of degree `16` whose neighborhood induces a `6`-regular graph `H` on `16` vertices with `2`-regular deficit `E` and alternating vector `v`) hits a genuine obstruction. For general `(m, m + 4)` at `p = 4m + 9`, the induced relation is `H^2 v + 3 H v - (m + 3) v = 0`, with discriminant `4m + 21` and `(d_H + r_1)(d_H + r_2) = m^2 - 6m + 1`. At `m = 5`, `4m + 21 = 41` is nonsquare and `m^2 - 6m + 1 = -4 < 0`, so `H + 4I >= 0` kills one root and irrationality kills the other; at `m = 7`, `k^2 + 3k - 10 = (k + 5)(k - 2)` has square discriminant `49`, both roots `-5` and `2` are integers inside `[-6, 6]`, and `(d_H + r_1)(d_H + r_2) = +8 > 0`, so neither `H + 6I >= 0` nor eigenvalue irrationality rules out Case IV.
- **Gap 6 with even `n`, `(4, 10)` at `p = 29`:** Parity cuts `B_raw = 87` to `B_eff = 28`, but both `m - 1 = 3` and `n - 1 = 9` are odd, forcing every `d = 13` vertex dirty (`min_row_def = 2`). The classifier leaves `474` histograms and `205` survivors across 70 histograms, of which 69 survive with zero clean vertices, leaving no clean core for clean-commutator arguments.
- **Gap 5 and beyond, and `(4, 7)` at `p = 22`:** Gap 5 has `B_eff / p = 2.0` (`455` to `866+` histogram survivors, no guaranteed clean vertices) and gaps 6 to 8 plus `(4, 7)` at `p = 22` have `B_eff / p >= 2.88` (`6.0` for `(4, 7)`). Lowering those upper bounds will likely require flag algebras/SDP or SAT.

### Prior art for the two families

Neither general family was found stated in the literature inspected, and no published theorem was found whose hypotheses and conclusion give either by substitution; monotonicity over the then-recorded bounds gives only `26, 34, 28, 32, 40` for `(4, 8)`, `(6, 10)`, `(5, 8)`, `(6, 9)`, `(8, 11)`, against `25, 33, 27, 31, 39` here. Parsons's refinement (as reproduced in `nikiforov-rousseau-2004`) equals `2(m + n) + 2` throughout this regime, and the classical square-parameter family `R(B_{k^2-2}, B_{k^2+1}) = 4k^2` (for qualifying `k = 3^a 2^{a+b-1}`) lies on the excluded `n - 1 = k^2` locus. Full scans of `rousseau-sheehan-1978`, `faudree-rousseau-sheehan-1982` and Faudree-Rousseau-Sheehan's *More from the Good Book* (Congressus Numerantium XXI, 1978) were not obtained, so independent rediscovery of the codegree-rigidity-to-spectrum method is plausible.

## Upper bounds: weighted triangle counting

These are symbolic proofs, with no large kernel computation, and each adapts the one before.

- **`R(B_5, B_11) <= 33`** (`formal/LeapsInBounds/Proofs/BookRamsey511.lean`). In a hypothetical 33-vertex coloring, bound the variation of the red degrees (at most `21`) and count weighted red triangles; the saturated regular cases are excluded by trace arguments modulo `37` (red degree `14`) and modulo `23` (red degree `16`). It matches the 32-vertex lower-bound witness.
- **`R(B_4, B_9) <= 27`** (`BookRamsey49.lean`, certificate `book-ramsey-4-9-upper-27`). On 27 vertices, avoiding a red four-page book and a blue nine-page book limits the total shortage of red degrees below 12. For a red edge with both ends of degree at least 12, every common red neighbor has degree at most 10, so each red triangle contains at least two units of shortage. Summing over its vertices gives at most 111 red triangles, while the global count requires at least 153.
- **`R(B_3, B_9) <= 25`** (`BookRamsey39.lean`, certificate `book-ramsey-3-9-upper-25`). It uses the counting lemmas of `BookRamsey49.lean` and ends in a divisibility obstruction. In a coloring on 25 vertices avoiding both books, let `Q = sum_v (d_R(v) - 11)^2` and let `S` count ordered red triangles. Counting gives `Q <= 25` and `475 + Q <= S <= 20Q`. Thus `475 <= 19Q`, so `Q = 25` and `S = 500`. But cyclic rotation partitions the ordered red triangles into triples, so 3 divides `S`, a contradiction.
