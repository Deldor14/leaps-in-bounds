# Cap sets

## Sources of large caps

- Yves Edel's page, http://www.yvesedel.de/Matritzen/CAPs/CAPMatIndex.html, has explicit large caps in PG(n,3) for n up to 12, as check matrices whose columns are the points. A projective cap of size s with a hyperplane meeting it in h points gives an affine cap of size s - h. The page's last row of each matrix is a word of maximum weight, so the points with a nonzero last coordinate are already the largest affine part. For n = 7, the affine part of Edel's 248-cap in PG(7,3) (`edel-bierbrauer-2001`) is a record cap.
- FunSearch's 512-cap for n = 8 (`romera-paredes-et-al-2023`): https://github.com/google-deepmind/funsearch/blob/main/cap_set/n8_size512.txt.
- `karapetyan-karapetyan-2026` summarizes the known values and bounds for AG(n,3) and gives lower bounds for some larger n (r(11) >= 5504, r(15) >= 124928).
- Product constructions give caps for larger n (for example 112 x 9 = 1008 for n = 9), but the best known ones come from Edel's constructions and haven't been traced.

## Searches

- Plain depth-first search finds optimal caps for n <= 4 instantly. Caps for n = 5 and 6 come as hyperplane sections of the n = 7 cap: the largest section of the 236-cap has 112 points, and the largest section of that has 45. The largest section of the 45-cap has only 18 points, so the 20-cap for n = 4 came from search.
- FunSearch reports finding the 512-cap in only 4 of 140 runs, and X-evolve (arXiv:2508.07932) matches it but doesn't beat it. Any new search for n = 8 should start from the 512-cap, not from scratch.

## Upper-bound methods

- `versluis-2017` (a bachelor's thesis) gives r(7) <= 291, r(8) <= 771, r(9) <= 2070 and r(10) <= 5619 by computer-assisted recursive counting. `thackeray-2022` (a preprint) proves that no 289-cap exists in AG(7,3), so r(7) <= 288. Neither has been checked against an independent source.
- `hashimoto-2026-cap-set` (a preprint) introduces a codimension-2 12-line affine-plane flag hierarchy over `GL_2(F_3)`. Its Lean 4 proofs (`LeapsInBounds.Proofs.CapSetFlag`, checked by the kernel) give r(5) <= 45 by `S_3 x S_3` symmetry normalization and a check of all 36,339 valid `3x3` grids, and one-step bounds r(6) <= 114, r(7) <= 296 and r(8) <= 783. The preprint also claims r(7) <= 286 (over 1,458,139,146 grids) and from it r(8) <= 759, r(9) <= 2041 and r(10) <= 5548, from exact 128-bit integer Farkas certificates (`doi:10.5281/zenodo.24850402`) found with an interior-point LP solver; these haven't been checked here or against an independent source.
