# Golomb rulers

## Polymatroid LP-dual lower bounds

Exact integer LP-dual lower-bound certificates for `n = 7..29`, in `formal/LeapsInBounds/Proofs/GolombDual/`, plus a test of the exact ceiling of the same LP relaxation at `n = 28, 29, 30`.

### LP relaxation, pair-set family, and exact rounding

Write a sorted `n`-mark Golomb ruler as `0 = a_0 < a_1 < ... < a_{n-1}` with positive consecutive gaps `g_k = a_{k+1} - a_k >= 1` (`0 <= k <= n - 2`), so ruler length is `L = sum_k g_k`. For any nonempty subset `P` of increasing index pairs `{(i, j) : 0 <= i < j < n}`, the differences `{a_j - a_i : (i, j) in P}` are `|P|` distinct positive integers, giving the valid linear inequality

    sum_{(i, j) in P} (a_j - a_i) = sum_{k=0}^{n-2} c_P(k) * g_k >= |P|(|P| + 1) / 2,

where `c_P(k)` counts pairs `(i, j) in P` straddling gap `k` (`i <= k < j`). This is the inequality already formalized in `LeapsInBounds.Proofs.GolombWindowFive.pair_sum_lower`. Minimizing `sum_k g_k` over `g_k >= 1` subject to all `2^{C(n, 2)} - 1` subset inequalities defines a polymatroid LP relaxation. By convexity and reversal symmetry (`g_k <-> g_{n-2-k}`), the continuous optimum is attained at a symmetric gap vector, halving the variable count to `ceil((n - 1) / 2)`.

- **Exact cutting-plane separation:** Given a candidate gap vector `g`, sort all `C(n, 2)` pairwise differences `a_j - a_i` in nondecreasing order and scan prefix sums `pref(m) < m(m + 1) / 2`. Any violated prefix yields a separating subset `P` that is downward-closed in `j` for each fixed `i` (since `a_j - a_i` increases with `j`), i.e., a union of contiguous row intervals `{(i, j) : i < j <= hi}`. A pure-Python primal simplex solver (dual formulation with Bland's anti-cycling rule) was seeded with single-gap sets `{(i, i + 1)}` and bandwidth windows `{(i, j) : 1 <= j - i <= w}` (`w = 1..n - 1`), then iterated cutting-plane separation (adding both the most-violated and first-violated prefix cuts per round, up to 250 rounds) until no violation exceeded `10^-6`.
- **Exact integer dual extraction:** Active dual sets (`y_i > 10^-9`) are symmetrized with their reversals `(i, j) -> (n - 1 - j, n - 1 - i)` and deduplicated. Floating-point weights are scaled across small integer multipliers (`1..200`, `220..1000` by `20`, up to `10^6`), rounded, divided by their GCD, and checked in exact Python integer arithmetic: let `M = max_k sum_r w_r c_{P_r}(k)` be the maximum weighted coverage of any gap and `dualRhs = sum_r w_r * (|P_r|(|P_r| + 1) / 2)`. Whenever `M * (L - 1) < dualRhs`, every `n`-mark ruler satisfies `M * L >= dualRhs > M * (L - 1)`, proving `G(n) >= L` unconditionally. For `n = 29`, small-denominator scanning compressed `M` from `499,999` to `496` (`dualRhs = 289,675`, `10` sets, max weight `152`).
- **Lean certificate bridge:** Because every active cut set is downward-closed in `j` per row `i`, each set is stored as a `List (Nat x Nat)` of `(i, hi)` row intervals (at most `n - 1` entries per set; for `n = 29`, `856` explicit pairs compress into `208` row intervals). `formal/LeapsInBounds/Proofs/GolombDual/Checker.lean` implements a tail-recursive Boolean checker `checkDual n L M sets` verifying valid strictly increasing row bounds, gap coverage `<= M` for every gap `k < n - 1`, and `M * (L - 1) < dualRhs`. `formal/LeapsInBounds/Proofs/GolombDual/Bridge.lean` proves `lowerBound_of_checkDual` once for all `n` directly from `GolombWindowFive.pair_sum_lower`, so each proof in `LowerSmall.lean` (`n = 7..20`), `LowerMid.lean` (`n = 21..28`), and `Lower29.lean` (`n = 29`) reduces to `lowerBound_of_checkDual ... (by decide)` without `maxRecDepth` or `maxHeartbeats` overrides.

### Results (`n = 7..29`)

The LP-dual generator was run on every size `n = 7..29` (pure-Python cutting-plane simplex on CPU; cold Lean build of the grouped proof modules under 9 s on 2 CPU threads). The table gives the lower bound reached and the size of the certificate. For comparison, the literature values are 25, 34, 44, 55, 72, 85, 106, 127, 151, 177, 199, 216, 246, 283, 333, 356, 372, 425, 480, 492, 553, 585 for `n = 7..28` and 586 for `n = 29`; the LP relaxation falls short of all of them.

| `n` | LB reached | Sets | Rows (`Pairs`) | `M` | `dualRhs` | `dualRhs / M` |
| --- | --- | --- | --- | --- | --- | --- |
| 7 | 24 | 2 | 8 (15) | 4 | 94 | 23.5000 |
| 8 | 32 | 4 | 23 (46) | 12 | 381 | 31.7500 |
| 9 | 43 | 3 | 18 (35) | 8 | 337 | 42.1250 |
| 10 | 54 | 5 | 38 (90) | 24 | 1285 | 53.5417 |
| 11 | 67 | 5 | 40 (96) | 30 | 1992 | 66.4000 |
| 12 | 82 | 6 | 55 (136) | 48 | 3896 | 81.1667 |
| 13 | 98 | 4 | 38 (100) | 18 | 1752 | 97.3333 |
| 14 | 116 | 5 | 45 (115) | 29 | 3336 | 115.0345 |
| 15 | 136 | 5 | 48 (124) | 58 | 7833 | 135.0517 |
| 16 | 157 | 6 | 66 (188) | 59 | 9206 | 156.0339 |
| 17 | 180 | 8 | 102 (295) | 141 | 25240 | 179.0071 |
| 18 | 204 | 7 | 91 (289) | 45 | 9136 | 203.0222 |
| 19 | 230 | 7 | 96 (321) | 75 | 17208 | 229.4400 |
| 20 | 258 | 7 | 101 (326) | 46 | 11839 | 257.3696 |
| 21 | 287 | 9 | 146 (495) | 148 | 42399 | 286.4797 |
| 22 | 319 | 9 | 151 (545) | 2389 | 759788 | 318.0360 |
| 23 | 351 | 9 | 144 (547) | 116 | 40643 | 350.3707 |
| 24 | 386 | 9 | 150 (535) | 253 | 97467 | 385.2451 |
| 25 | 422 | 8 | 132 (467) | 166 | 69968 | 421.4940 |
| 26 | 460 | 11 | 212 (915) | 366 | 167996 | 459.0055 |
| 27 | 500 | 11 | 220 (910) | 262 | 130741 | 499.0115 |
| 28 | 542 | 11 | 228 (1017) | 1348 | 729335 | 541.0497 |
| 29 | 585 | 10 | 208 (856) | 496 | 289675 | 584.0222 |

At `n = 29` the bound `G(29) >= 585` does not depend on `distributed-net-ogr-28` (`G(28) = 585`, which gives `G(29) >= 586` in `carter-obryant-tao-2026`). Conditionally on `G(28) = 585` (not formalized in Lean), the two-line inequality `2(a_{28} - a_0) = (a_{27} - a_0) + (a_{28} - a_1) + (a_1 - a_0) + (a_{28} - a_{27}) >= 585 + 585 + 3 = 1173` gives `G(29) >= 587` (`1173 / 2 = 586.5`, primal-dual tight in the LP with `G(28)` added).

### Evidence that the relaxation saturates at 30 marks (and at 28 and 29)

For `n = 28, 29, 30`, we computed exact rational (`Fraction`) **primal** feasible gap vectors in addition to exact duals: the floating-point simplex gap vector was rounded to rationals and scaled by the smallest exact rational factor `alpha >= 1` required so that every one of the `2^{C(n, 2)}` subset inequalities (checked exhaustively by sorting all `C(n, 2)` exact rational pairwise differences and checking every prefix sum) and every included sub-ruler inequality `a_{i+s-1} - a_i >= G(s)` held with zero violation. This gives exact Python-verified upper bounds on the continuous LP optimum (computational evidence, not formalized in Lean):

- **`n = 28`:** Pure `pair_sum_lower` (and `+G(2..6)`) LP optimum lies in `[541406723 / 1000031, 54139153 / 100000] = [541.389940, 541.391530] < 542`, so `542` is the integer ceiling of the pure relaxation.
- **`n = 29`:** Pure `pair_sum_lower` (and `+G(2..6)`) LP optimum lies in `[292336887 / 499999, 146168881 / 250000] = [584.674943, 584.675524] < 585`, so `585` is the integer ceiling of the pure relaxation.
- **`n = 30`:** Across **all three** LP variants tested -- pure `pair_sum_lower`, `+Lean G(2..6)`, and `+all literature OGR(2..28)` sub-ruler bounds (`G(28) = 585`) -- exact rational dual and primal feasible points sandwich the continuous LP optimum inside:
  - dual lower bound: `629748967 / 1000019 = 629.737002`,
  - primal upper bounds: `969797707340 / 1539999999 = 629.738771` (pure), `450578089935 / 715499998 = 629.738772` (`+G(2..6)`), and `2355852734829 / 3740999992 = 629.738770` (`+OGR(2..28)`), all strictly below `630`.

Thus the Lean bound `G(30) >= 630` (`GolombWeighted30.lean`) attains the exact integer ceiling `ceil(OPT) = 630` of this polymatroid LP relaxation, and even adding all optimal contiguous sub-ruler lower bounds up to `G(28) = 585` leaves the continuous optimum below `630`.

### What was not tried

- **Stronger LP/MILP relaxations from the literature:** The stronger formulations of Hansen, Jaumard and Meyer and of Meyer and Jaumard (2006) -- using binary difference-indicator variables, conflict/clique cuts, modular/parity cuts, or non-contiguous subset bounds -- were not tested. (Contiguous `29`-mark sub-ruler constraints were also not added to the `n = 30` probe.)
- **Discrete search for lower bounds:** Integer linear programming (branch-and-cut), SAT/CP encodings, or exhaustive tree search needed to close the integrality gap between the polymatroid LP ceiling (`542` vs `585` at `n = 28`, `585` vs `>= 586` at `n = 29`, `630` at `n = 30`) and true optimal ruler lengths.
- **Upper-bound ruler searches and `n > 30`:** No search for short rulers was run, and the LP was not run beyond `n = 30`.
