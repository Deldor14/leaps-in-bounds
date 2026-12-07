# Van der Waerden numbers

Constants are `van-der-waerden-{r}-{k}`: `r` colors, progressions of length `k`.

## Rabung colorings and zips

For a prime `p` with `r | p - 1` and a primitive root `g`, color each `x` that isn't a multiple of `p` by `(log_g(x mod p) + s(x mod m)) mod r`, a coloring with period `m p`, for a zip factor `m` coprime to `p` and offsets `s: Z_m -> Z_r` (`m = 1` is Rabung's construction). Take the integers `0` to `(k - 1) m p`, color the multiples of `p` by backtracking, then extend greedily at both ends. Checking a candidate `(p, m, s)` against the whole string, with the multiples of `p` left uncolored, takes seconds up to `10^5` integers.

For `m = 1`, a quick filter: the coloring works for all progressions with difference not divisible by `p` exactly when no `k` cyclically consecutive residues have their nonzero members all the same color. The multiples of `p` can then get any color (for example `0, 1, 2, ...`), since the filter already breaks every progression with difference not divisible by `p`, so the value is `(k - 1) p + 2`.

The bounds of `rabung-lotts-2012` all come out of this with `value - 2 = (k - 1) m p`, so factoring `value - 2` gives `p` and `m`. Reproduced exactly, with the offsets found by trying all `r^(m-1)` of them:

| Bound | `p` | `g` | `m` | `s(0..m-1)` |
| --- | --- | --- | --- | --- |
| W(3,5) >= 2174 | 181 | 2 | 3 | 0 1 2 |
| W(3,6) >= 11192 | 373 | 2 | 6 | 0 0 1 1 2 2 |
| W(3,7) >= 48812 | 1627 | 3 | 5 | 0 0 0 0 1 |
| W(3,9) >= 932746 | 116593 | 10 | 1 | 0 |
| W(3,10) >= 4173725 | 463747 | 3 | 1 | 0 |

The first matching `s` worked each time, and the multiples of `p` always had a valid coloring. `W(3,11) >= 18603732` is `m = 1` with `p = 1860373` too. Its witness would compress to roughly 500 kB with xz (judging by 124 kB for `W(3,10)`), at the size limit, and the checker in `scripts/certificates/families/van_der_waerden.py` would take hours on it.

No plain Rabung prime (`m = 1`) gets close for 3 colors: the best for `W(3,5)` is `p = 241` (964 integers), and for `W(3,7)` it's `p = 7309` (43854).

Largest primes passing the Rabung filter (`m = 1`) for small cases: W(2,5) 37, W(2,6) 139, W(2,7) 617, W(2,8) 1069, W(3,5) 241, W(4,6) 18061, W(5,5) 6011, W(6,5) 14173, W(5,6) 49391, W(6,6) 90067. None for W(5,3) below 200.

The window filter fails more often as `p` grows: the expected number of bad windows is about `p r^(1 - k)`, so a prime passes with probability about `exp(-p r^(1 - k))`. At a budget of `r n^2 = 3.6 * 10^13` this is hopeless for W(4,8) (about 26 bad windows expected), W(5,7) (29) and W(6,7) (9), which need truncated products instead (below).

Zipped Rabung colorings for 9 colors, every prime `p = 1 mod 9`, zip factor `m <= 6` and offsets `s` with `m p <= 420`: no candidate passed with the multiples of `p` uncolored, so this construction doesn't get near W(9,3) > 763.

Monroe's code (https://github.com/hmonroe/vdw) only searches Rabung primes, with and without zipping; its `output.txt` holds the best prime per (colors, length), e.g. 18266 = 2 x 9133 (zipped) for W(4,6). It doesn't compute the Xu and Blankenship products.

## Product constructions

- `blankenship-c-t-2018`: for a prime `p <= k`, `W(r,k) > p (W(r - ceil(r/p), k) - 1)`. Integer `p q + j` gets the color of `q` in the smaller coloring, relabeled into a set of colors for residue `j`, so that no color is used for all residues. `W(6,3) >= 226` is this with `p = 3` from `W(4,3) >= 76`. `W(5,6) >= 786741` is `p = 5` from `W(4,6) >= 157349`.
- Palette product: for 10 colors from 6, the colors are the 10 three-element subsets of `Z_5`, and `5 q + j` gets a subset containing `j`, chosen injectively from the color of `q` (each residue is in 6 subsets). A 4-term progression with difference prime to 5 has 4 distinct residues, so it can't fit in a 3-element subset. W(10,4) >= 5 (W(6,4) - 1) + 1 = 48891, then +9 by greedy extension. It's an instance of `kim-2026` Theorem 2.1. W(8,4) >= 11868 is Xu with `p = 349` (quartic residues) on the W(2,4) witness, and W(9,4) >= 29494 is Blankenship with `p = 3` on the W(6,4) witness, both plus greedy extension.
- Xu's recursion, `W(st,k) >= p (W(t,k) - 1) + 1` (`xu-2013`, Theorem 4; Monroe restates it with `>`): color `x` by the pair (Rabung `s`-coloring of `x mod p`, `t`-coloring of `floor(x / p)`). `W(4,7) >= 2284752` is `p = 617` with `W(2,7) >= 3704`.
- Composite moduli in Xu's recursion: `irsi-tables-2026` gives W(4,6) and W(6,6) as Xu's product with Heule's composite cyclic moduli in place of Xu's prime (`226 x 1131` and `2238 x 1131`, with a W(2,6) > 1131 coloring), and W(5,6) as `blankenship-c-t-2018` with `p = 5` on the W(4,6) coloring (`5 x 255606`). So composite moduli work when the block coloring of `Z_m` has the right property, which the `p = 139` products below don't use.
- Kim's blocks (`kim-2026`, Table 1): W(3,9), W(3,10), W(3,11) are each `q n` with a cubic-residue block of prime modulus `q` (97, 97, 1087) and a two-color base of length `n` (41,265 zipped with `p = 2579`; 103,474 Legendre with `p = 11497`; 193,941 zipped with `p = 9697`). Kim's archive (vdw-polychromatic-blocks-v1.zip, 280 kB) has the base colorings as `certificates/*.bin` and a generator `src/gen3.py`. W(3,9) can also be rebuilt from the paper's description alone.

### One more than the theorem

W(6,6) >= 1555551 is Xu with `p = 139` on the whole W(3,6) witness plus one integer: the next multiple of `p` can take a color whose `a` component (1) no other multiple of `p` has, one more than Xu's theorem gives (`139 (W(3,6) - 1) + 1 = 1555550`). The same holds for W(4,7) >= 2284753 (`617 * 3703 + 2`), one more than `xu-2013`'s 2284752. It may work for other Xu products too, but that's only checked for these two. Greedy extension found nothing more for either.

### Truncated products

Using the first part of a base witness keeps the check cheap. In a truncated product the greedy extension at the cut end can go on for a whole block or more, since the base coloring continues; it isn't worth it when the size is capped by a checker budget anyway.

- W(5,6) >= 509901: `blankenship-c-t-2018` with `p = 5` on the first 101980 integers of the W(4,6) witness (the whole witness gives 786051 but takes about 3 minutes to check). W(6,6) >= 465373: Xu with `p = 139` on the first 3348 integers of the W(3,6) witness.
- W(4,8): Xu with `p = 1069` (base 6) on the first 2806 integers of the W(2,8) witness. W(5,7): Blankenship with `p = 5` on the first 536656 integers of the W(4,7) witness. W(6,7): Xu with `p = 617` (base 3) on the first 3969 integers of the W(3,7) witness. These are 5 to 11 kB as `.txt.xz`.
- Full products: W(5,6) >= 786079 is Blankenship with `p = 5` on the whole W(4,6) >= 157211 witness (786050 integers), then greedy extension by 25 integers at the end and 3 at the start.

## Checker budget

The checker in `scripts/certificates/families/van_der_waerden.py` does `k - 1` shifts and ANDs of an `n`-bit integer for each color and each difference, so its time grows like `r n^2` and doesn't depend on `k`. Witnesses of the sizes here compress to 20 to 30 kB with xz, so time, not the 500 kB size limit, is what binds.

- **Minute budget:** about 80 s of CPU for `r n^2 = 1.3 * 10^12` (`n` about 658k for 3 colors, 570k for 4, 510k for 5, 465k for 6). Plain Rabung (`m = 1`) bounds at this size use the largest prime `p = 1 mod r` below `budget / (k - 1)` that passes the window filter (a few seconds each to find): W(3,11) p = 65809, W(4,8) 81401, W(4,9) 71257, W(4,10) 63337, W(4,11) 56993, W(5,7) 84751, W(5,8) 72661, W(5,9) 63691, W(5,10) 56611, W(5,11) 50971, W(6,7) 77569, W(6,8) 66463, W(6,9) 58171, W(6,10) 51691, W(6,11) 46507.
- **Hour budget (generators):** with generator witnesses (a Python program that prints the coloring), a check can take up to about an hour. On an otherwise lightly loaded machine the checker does about `r n^2 = 3 * 10^10` per second (130 s for `n = 991880`, `r = 4`), steady from `n = 300k` to `1M`; under heavy load from other jobs it was 2 to 3 times slower. A size of `r n^2 = 3.6 * 10^13` is about 20 minutes unloaded: `n` about 3.46M for 3 colors, 3.0M for 4, 2.68M for 5, 2.45M for 6. Plain Rabung generators (one template with `R, K, P, G` filled in; under a second to run, versus 100 to 200 kB as `.txt.xz`) color `0` to `(k - 1) p` with the multiples of `p` colored `0, 1, 2, ...`. Largest passing primes below this budget, with primitive root, each found within a few seconds: W(3,11) 345739 (7), W(4,9) 374909 (2), W(4,10) 333233 (3), W(4,11) 299993 (5), W(5,8) 383321 (3), W(5,9) 335341 (6), W(5,10) 298031 (13), W(5,11) 268291 (2), W(6,8) 349849 (7), W(6,9) 306169 (13), W(6,10) 272131 (2), W(6,11) 244939 (2).
- **Measured check times** (wall clock, `verify_certificates.py --jobs 3`): on a machine with load average 100 to 150 from other jobs, 64 to 91 minutes for the first six at the hour budget (CPU time roughly double the unloaded estimate, from contention), 40 to 43 for the next three, and 19 to 22 minutes for the last six once the load dropped, close to the unloaded estimate of 20. W(5,6) 5 minutes, W(6,6) 30 minutes and W(4,7) 49 minutes, all under heavy load. So on a busy machine the budget is about an hour; don't go larger with this checker.
- **Pitfall:** running several `verify_certificates.py` processes at once loses manifest entries: each reads `certificates/verified.yml` when it starts and writes the whole file when it ends, so the last to finish drops entries the others recorded in between. Run one at a time, with `--jobs`.
- **A faster checker would unlock more:** W(3,11) >= 18603732 (Rabung, `p = 1860373`) and product bounds in the tens of millions need `r n^2` around `10^15`, beyond an hour of this checker (W(3,11) at the record would be about 9 hours). The checker's work is inherent to checking an arbitrary coloring (about `n^2 / (k - 1)` progressions, done 64 at a time per color), so big gains would need a witness format that describes the construction, such as Rabung `(p, g)` checked by the window filter in time linear in `p`, or a product checked from its base coloring.
- Kim's W(3,9) > 4,002,705 is `3 n^2` about `4.8 * 10^13`, a little over the hour budget (about 27 minutes unloaded); Kim's W(3,10) and up are beyond it. IRSI's W(4,6) > 255,606 (`r n^2` about `2.6 * 10^11`, seconds; the check took 9 s), W(5,6) > 1,278,030 (about `8 * 10^12`, a few minutes) and W(6,6) > 2,531,178 (about `3.8 * 10^13`, 20 to 60 minutes) fit.

## Bounds below the records

- W(4,6) >= 157211: Xu's recursion with `p = 139` and the W(2,6) witness, `139 * 1131` integers, plus 1 by greedy extension at the end. The record 157349 is `139 * 1132 + 1`: Monroe's Table 2 gives it as `1,132 x 139`, using W(2,6) = 1132 where Xu's theorem uses W(2,6) - 1, so it looks like an arithmetic slip rather than a construction (Monroe's v6 gave 157210 instead, and the W(4,6) method is blank in v7). W(5,6) >= 786741 is `5 * 157348 + 1`, from it. Plain Rabung with `p = 31469` fails for W(4,6).
- W(5,5) >= 88526: `blankenship-c-t-2018` with `p = 5` from W(4,5) >= 17706 (greedy extension added nothing). W(6,5) >= 88534 is the same coloring extended greedily with a sixth color. The records 98742 and 98755 (`komkov-2016`) fit neither `value - 2 = (k - 1) m p` with `r | p - 1` nor the product constructions above, and no construction is known; Komkov prints the colorings in full (see below).
- W(5,3): tabu search over the interval found a 5-coloring of 120 integers in a few hundred thousand moves, but none of 125 integers in 15 minutes or 130 in 2 minutes (stalling at a few dozen conflicts). Blankenship with `p = 3` gives only 79. The record 171 is reproduced through cyclic colorings (next section).

## Cyclic colorings for 3-term progressions

- **Tabu search, W(5,3) >= 171 (the record):** min-conflicts with incremental conflict counts, in C, over colorings of `Z_85`, requiring no monochromatic 3-term progression mod 85, finds one from a random start within a few million moves. Repeating it for 2 periods gives 170 integers, since 85 is odd. So the cyclic restriction is what makes it easy. Found by an AI agent (Claude).
- Cyclic lengths behave irregularly with the same search: 5 colors work on `Z_85` but not on `Z_83`, `Z_87`, `Z_89` or `Z_91` (4 to 8 restarts of 3 to 5 million moves each, stalling at 21 or more conflicts), nor on `Z_86` with antipodal points also required to differ. 6 colors work on `Z_111` (222 integers, below the record) but not on `Z_95`, `Z_101`, `Z_105`, `Z_107`, `Z_109` or `Z_113` (4 to 18 conflicts left). 7 colors didn't work on any of 9 lengths tried between `Z_171` and `Z_195` (16 or more conflicts left).
- None of 12 colorings of `Z_85` found this way extends beyond 170 integers at either end, in any rotation or reflection.
- **Min-conflicts tabu at larger moduli** (C, incremental counts of monochromatic 3-APs through each point, best non-tabu move over all conflicting points): solves 5 colors on `Z_85` in 0.05 s, but in 100 s per run it left 60 conflicts on `Z_381` and 122 on `Z_383` with 9 colors, 29 on `Z_173` with 7 colors and 36 on `Z_267` with 8 colors (one seed each). A WalkSAT-style variant (random conflicting AP, best move among its three points, 5 or 15 % random moves) was worse on `Z_173` (48 and 55 conflicts after 60 s). The `Z_381` run was at the right modulus for Heule's W(9,3) > 763 coloring (below) and just didn't find it.
- **SAT** (CaDiCaL 1.9.5 through PySAT, direct encoding, first integer's color fixed) on the cyclic problem is weaker than the tabu search: it didn't find the `Z_85` coloring in 2 minutes, and decided nothing in 15 minutes each for 5 colors on `Z_86`, `Z_87`, `Z_89`, `Z_91` or 6 colors on `Z_113`, `Z_115`. It settles small cases at once: 4 colors on `Z_37` is SAT and on `Z_38` UNSAT (11 s). On the interval it didn't find a 4-coloring of 75 integers in 4 minutes. With the reflection `c(x) = c(-x)` imposed, 5 colors on `Z_85` is UNSAT in 1 s (for odd `m` the reflection forces `c(0)` to differ from every other color, since `{-d, 0, d}` is a progression), so that symmetry is the wrong one for odd moduli; without it, CaDiCaL didn't finish in 240 s.
- **W(6,3):** the `blankenship-c-t-2018` construction with `p = 3` on 4-colorings of 75 integers can't be extended by one integer at either end for any of 276 base colorings (doubled cyclic colorings of `Z_37` plus one integer): the new integer can only take a color shared by two residue classes, and all 1.2 million pairs of base colorings and color classes block it.

## Explicit colorings in the literature

- **Heule's W(9,3) > 763 is printed in the paper:** `heule-2017` Figure 15 (p. 414) lists the first cycle of the "Spiky Rose" coloring, each of 0, ..., 381 in one of nine classes. Repeating it with period 381 (`sigma_m^+`, Table 8) colors 0, ..., 762 with no monochromatic 3-AP. (The caption's "W(9,3,783)" is a typo; the cycle gives 763.) It doesn't extend by one integer at either end. It is a cyclic coloring of `Z_381` with no monochromatic 3-AP mod 381 (0 may take either the color of 0 or of 381 in the figure).
- **Komkov's W(5,5) > 98741 is printed in full:** the appendix of `komkov-2016` (viXra:1611.0385v1) has the whole 98,741-digit coloring (1,028 lines of 96 digits and one of 53, with page numbers between them in the PDF's text layer). Taken as printed, it passes the checker in 2 s. The same appendix prints W(6,5) > 98754 and W(5,6) > 540027.
- **IRSI's bundle** (`irsi-certificates-2026-09-25.zip`, 48 kB, with its own stdlib checkers; files `W_4_6_gt_255606.txt.gz`, `W_5_6_gt_1278030.txt.gz`, `W_6_6_gt_2531178.txt.gz`) holds these colorings, with letters `a, b, ...` to rewrite as `0, 1, ...`. They compress to 1 to 3 kB with `xz -9e`.
- Heule's GitHub repository (marijnheule/vdWaerden) has the W(10,3) > 889 and W(8,3) > 511 certificates, but no W(7,3) or W(9,3) one; Komkov's certificates are in his papers; IRSI, Baur and Mouhib publish theirs.
- Pouly's Rabung atlas (github.com/Vulkin-prog/rabung-atlas32, `data/derived/ATLAS_CATALOGUE_K3_K64.csv`) has rows for lengths 3 to 11 but all are at or below the records (they're plain Rabung lengths).

## Pitfalls in published values

- Rabung 1979's W(2,11) > 196811 was misreported (Rabung and Lotts 2012).
- Landman and Robertson's book has W(3,5) > 1209 (1st ed. Table 2.2 writes >= 1210), which matches nothing in Rabung (W(3,5) > 965) and which Herwig et al. and SAT@Delft call untraceable; treated as an error. The 1st edition (2004) mostly writes Rabung's `W > n` as `W >= n`.
- Early bounds for 8 to 10 colors (Monroe arXiv:1603.03301 v1 to v3, Table 1: W(8,3) > 83, W(7,4) > 5800) are below what monotonicity (`W(r+1,k) > W(r,k)`) already gives from fewer colors.
- Blankenship et al.'s Figure 1 has a 7- to 9-color table in every arXiv version; some of its entries are taken as errors (see the source's notes).
