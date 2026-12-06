# Cages

## Initial upper bounds (November 2026)

An AI agent (Claude) added first verified upper bounds for many `cage-{k}-{g}`. It wrote the generators in Python plus a small C program, and didn't keep them in the repository. Everything below can be rebuilt from the descriptions in the certificates' `notes`.

### Algebraic constructions (fast, and they match the literature where marked)

- **Girth 5, amalgams:** points `(x,y)` with `x` in `0..k-3`, lines `[m,b]` with `m` in `0..k-3`, and `y, b` in `Z_q` for the smallest prime `q >= max(k-2, 5)`. Join `(x,y) ~ [m,b]` when `y = mx + b`, plus the inner cycles `(x,y) ~ (x,y±1)` and `[m,b] ~ [m,b±2]`. This gives a `k`-regular graph of girth 5 on `2(k-2)q` vertices, since a 4-cycle would need `±1 = ±2`. It matches n(5,5) = 30 and n(6,5) = 40, and is 5 to 50% above the records for k = 8..20. The inner graphs are Cayley graphs on an abelian group, so each block can only carry a cycle (degree 2). Getting closer to the records needs the field-based inner graphs of the elliptic-semiplane papers (Funk; Abajo, Araujo-Pardo, Balbuena and others).
- **(4,5): the Robertson graph**, from the 19-cycle with chords `i ~ i + c_i`. The chord list I first remembered was wrong (it gave girth 4). The working one is in the certificate.
- **Girth 6, k-1 not a prime power:** the biaffine plane over GF(q) restricted to `k` slopes and `k` x-values, giving `2kq` vertices for the smallest prime power `q >= k`. This lands 2 to 18 above the literature. The `2(kq-2)`-type constructions and O'Keefe-Wong's 90 for k = 7 were not tried.
- **Girth 8:**
  - `k = q+1` with q a prime power: the incidence graph of W(q). Its lines are the totally isotropic lines of PG(3,q) for `x0y1 - x1y0 + x2y3 - x3y2`.
  - `k = q`: delete from W(q) the points collinear with a point P and the lines meeting a line L through P. This leaves a q-regular graph of girth 8 on `2q^3` vertices.
  - k = 15: also remove a perfect matching. This verified but was then dropped as too slow (see below).
- **Girth 12, k = q+1:** the incidence graph of the split Cayley hexagon H(q). Points are on `X0X4 + X1X5 + X2X6 = X3^2`, and lines are the lines on it with `p12=p34, p54=p32, p20=p35, p65=p30, p01=p36, p46=p31`. The last equation is often misremembered as `p46=p03`, which gives the wrong number of lines. These give 126, 728 and 2730, matching the literature.
- **Girth 12, later (December 2026):** H(5), H(7), H(8) and H(9) were certified separately for k = 6, 8, 9 and 10. Those graphs were built from the split octonions, and H(9) has a generator that builds it from the quadric in PG(6,9). Each one meets the Moore bound, so these four cages are exact. (7,12) ≤ 31556 is the 7-regular induced subgraph of the H(7) incidence graph from the 1-good structure of Bamberg, Bishnoi and Royle. The (10,12) generator over GF(11) and GF(13) later gave (12,12) ≤ 354312 and (14,12) ≤ 804468, matching the Moore bound (see the 2026-12-05 section at the end). Bamberg, Bishnoi and Royle's (11,12) ≤ 314116 is still uncertified.

### Cyclic voltage lifts (everything else)

For girth 7, 9, 10, 11 and 13 to 16, the graphs are lifts of a small base graph over `Z_m`:
- K_{k+1} for g <= 10;
- Petersen, Heawood or the incidence graph of PG(2,3) for larger g;
- the Robertson graph or the (5,5) amalgam for odd g >= 11.

The search is min-conflicts: fix the voltages on a spanning tree to 0, and for each other edge in random order count, for every voltage, the closed non-backtracking walks shorter than g through that edge that it would make zero. Pick a least-conflict voltage, with 5% random moves. A full sweep with no conflicts means girth >= g, and an exact lift BFS then confirms girth == g. Each m was given 30 to 200 s of CPU, stepping m down by about 7% until it failed.

An abelian lift has a zero-voltage closed walk of length `2(a+b+c)` for every theta subgraph with paths of lengths a, b, c. So lifts of K_{k+1} have girth at most 10, and a base with larger girth is needed for larger g.

Results:

| Girth | Base | Values (vs literature) |
| --- | --- | --- |
| 7 | K_{k+1} | (4,7) = 120 (67), (5,7) = 180 (152), (6,7) = 490 (294), (7,7) = 1096, (8,7) = 2142, (9,7) = 4030, (10,7) = 7051, (11,7) = 10704, (12,7) = 17173, (13,7) = 26040 |
| 9 | K_{k+1} | (3,9) = 60 (58), (4,9) = 325 (270), (5,9) = 1434 |
| 10 | K_{k+1} | (3,10) = 72 (70), (4,10) = 450 (320), (5,10) = 2484 (1296), (6,10) = 11200 |
| 11 | Petersen | (3,11) = 220 (112) |
| 11 | Robertson | (4,11) = 2793 |
| 13, 15 | Petersen | (3,13) = 490 (272), (3,15) = 920 (620) |
| 14, 16 | Heawood | (3,14) = 616 (384), (3,16) = 1540 (936) |

Failures:

- (4,13) on the Robertson graph, up to n = 12863.
- (4,14) on PG(2,3) and W(3), up to n = 9680.
- (5,11) on the (5,5) amalgam, up to n = 13530.

The m needed grows roughly like `W^0.64`, where W is the number of closed non-backtracking walks shorter than g per base vertex. For K_{k+1} and g = 7, W is about `k^5`. So lifts get far from the Moore bound as k grows: about 2.3x the Moore bound for (4,7) and 7.7x for (10,7). Cubic cases come out 1.03x to 2x the records.

### What failed or was skipped, and why

- **The size of graph the checker can handle.** The checker's girth test runs a BFS from every vertex, to depth about g/2, on Python big integers. Its cost is roughly `n * (1 + k + ... + k(k-1)^(floor((g-2)/2)-1)) * n/64`. Measured CPU times:
  - W(13) minus a flag (13,8), n = 4394: 32 s.
  - W(13) (14,8), n = 4760: 47 s.
  - (13,7) lift, n = 26040: 59 s.
  - (6,10) lift, n = 11200: 78 s, kept but the slowest.

  Girth 7 is cheap per vertex because the BFS depth is only 2. A lift of K_15 for (14,7) would need about 36000 vertices, and an estimated 150 s or more.
  - H(5) (6,12), n = 7812: 190 s, so it was dropped.
  - (15..20, 8) from W(16), W(17) and W(19), n = 8192 to 14480: well over 2 minutes, so dropped.

  A faster checker, such as one using numpy or a compiled BFS, would make these certifiable at once.
- **Lifts that need too many vertices:** g = 7 for k >= 14, g = 9 for k >= 8, g = 10 for k >= 7, g = 11 for k >= 5, g = 13 to 16 for k >= 4 ((4,15) and (4,16) were not tried). Abelian lifts of small bases need well beyond the checkable size there. Better ideas:
  - non-abelian voltage groups;
  - Cayley graphs of PSL(2,q);
  - lifts of a good (k,g-1) or (k,g-2) graph instead of K_{k+1};
  - known algebraic families, such as excisions from generalized polygons for (k,10) and (k,11), or Lazebnik-Ustimenko-Woldar graphs for large even g.
- **Matching the literature for small cases** (for example (4,7) = 67, (3,13) = 272, (3,14) = 384, (4,9) = 270, (4,10) = 320) needs the published constructions. These are mostly Exoo's voltage graphs over non-cyclic groups, or tailored base graphs.

## Exoo's published cages imported (2026-11-14)

An AI agent (Claude) converted the adjacency lists on Geoffrey Exoo's cage page (https://isu.indstate.edu/ge/CAGES/) to sparse6: (3,14) 384, (3,16) 960, (4,7) 67, (4,9) 275, (4,10) 384, (5,10) 1458, (7,7) 640, (7,8) 672, (10,5) 126, (12,5) 203, (13,5) 240. Each checked in under 10 s. The newer records from exoo-et-al-2026 (such as (3,16) 936, (4,9) 270, (4,10) 320) and House of Graphs weren't tried.

Update (2026-12-01): an AI agent (Claude) imported seven of those newer records from the authors' repository, https://github.com/AGT-Kulak/smallRegGirthGraphs (commit 8031c913c757; the repository is licensed GPL-3.0): (3,16) 936, (4,10) 320, (5,9) 1116, (8,7) 774, (10,7) 1608, (12,7) 2890 and (14,7) 4716. Its files are graph6. Each of the four girth-7 files holds many graphs (100 in the (14,7) file), and the first was taken. Each graph was converted to sparse6 with the same vertex numbering and checked for regularity and girth, in at most 3 s. Not imported: (4,9) 270, for which no file was found among the repository's cage and record graphs (its two zip archives of other graph classes weren't opened); the (6,11) 7783 graphs; and a (5,9) graph on 1056 vertices (checked: 5-regular, girth 9), which is below the 1116 in the history and needs a row there first (added later the same day, from arXiv v3; see below). The House of Graphs cages page couldn't be read by a program (it is rendered by JavaScript).

## Literature review (2026-11-23)

An AI agent (Claude) checked the history against the Exoo-Jajcay survey (still the 2013-07-26 revision of DS16), Exoo et al. 2026 (arXiv v2, Table 2), Biggs 1998 (Historical Notes), De la Cruz-Pizaña 2026 (Table 1, lower bounds) and Abajo et al. 2019 (Table 1, girth 5), and searched arXiv and the journals for results after 2013.

- Every row now has a source. Rows that only cited the survey were credited to the originals the survey, Biggs or De la Cruz-Pizaña name. Many of these originals are paywalled and weren't read (their `notes` say so).
- The survey's Table 6 gives n(7,8) <= 672 (Exoo's web page), but Gács-Héger 2008, Theorem 5.2, gives 2(k^3 - 2k) = 658 for k = 7. The 672 row was dropped as not an improvement.
- Eroh-Schwenk 1999 exclude excess 2 at girth 5 for 5 <= k <= 11, so n(8,5) >= 68, n(10,5) >= 104 and n(11,5) >= 126, above the survey's Table 4. Kovács's hypothesis is stated differently by the survey and by De la Cruz-Pizaña; under the latter, n(15,5) >= 230 isn't covered.
- Exoo's cage page has early records not in the survey: the 1998 note on girth 5 (84, 126, 160, 220, 240, 312 for k = 8, 10..14; (4,7) 72) and graphs for (4,9) 318 and (5,7) 198 (girths checked by BFS here). Its 1999-2003 snapshots also list (8,5) 90, (9,5) 110, (11,5) 186, (14,5) 355, (15,5) 408, (16,5) 480, (17,5) 576, (18,5) 655 and (20,5) 889, which weren't added: some are worse than his own note, and the records they would replace (O'Keefe-Wong 1984) couldn't be read.
- Not added, for checking first: record graphs posted without a paper. House of Graphs (cages page, retrieved 2026-11) lists personal communications from Jooken ((7,7) 588, (7,8) 630, (11,7) 2464, (11,8) 2574, (13,7) 4134, (13,8) 4290, (19,7) 13224, (19,8) 13566), Canli ((8,7) 768, (10,7) 1570, (12,7) 2856, (14,7) 4662, (18,7) 10260, (20,7) 14300) and Poláček ((3,16) 702). Taghiyev's AI-assisted Zenodo deposits (doi:10.5281/zenodo.24060987, zenodo.24121626, zenodo.24114698) were imported on 2026-12-01 (see below), with certificates or attestations for all but the largest. All of these come with graphs, so they could be checked as certificates.
- Derived but not stated anywhere, so not added: n(11,6) >= 226 (Biggs-Ito 1980 with Adriaensen-Bamberg-Williford, arXiv:2611.17855, Cor. 2.9), and n(15,6) >= 426 (Bruck-Ryser with Biggs-Ito's k not 5, 7 mod 8 and parity).

### Second pass (2026-11-23), with the primaries

- Kovács 1981 excludes k = l^2 + l + 3 as well as l^2 + l - 1, so it doesn't cover k = 9 or 15. The survey's n(15,5) >= 230 has no source and was removed; n(15,5) >= 228 (Brown 1967) stands. (9,5) >= 86 is Eroh-Schwenk's.
- Brown 1967 (CJM), (4.1), already gives n(k,5) <= 2q(k-2) for a prime power q >= max(5, k-2), which is O'Keefe-Wong 1984's Theorem 1. So the girth-5 upper bounds 84, 98, 128, 162, 220, 242, 312, 338, 448, 480, 512, 578 and 684 (k = 8..20) are Brown's, and Exoo's 1998 84, 220 and 312 aren't improvements.
- Biggs-Ito 1980, Theorem A, excludes excess 3 when k >= 5, so the girth 10, 14 and 16 lower bounds are M + 4 for k >= 5 (M + 3 for k = 4). For k = 3, parity gives n(3,14) >= 258 and n(3,16) >= 514 from the same paper, as De la Cruz-Pizaña's Table 2 shows. These replace the McKay-Myrvold-Nadon credit for 258 and Biggs's 512.
- Garbe 2015: no excess 2 at girth 9 for odd k, and at girth 13 for k = 5, 7, 15, 19, giving M + 4 with parity.
- Araujo-Pardo-Balbuena-Héger 2010, Theorem 4, gives 1958400 for (15,12), not the survey's 1957376, which is now credited to the survey alone.
- Royle's "Cages of higher valency" page (archived 1999-2008) dates several records earlier than the sources first used: (4,7) 76, 70, 67; (5,7) 272, 160, 152; (6,7) 504, 294; (7,7) 1332; (4,9) 504, 275; (8,5) 80 (Royle 2001); (12,5) 203; (4,10) 384. Its girth-5 entries before 2001 for k >= 8 are worse than Brown 1967. Snapshots after 2008-09 weren't retrievable (404 or refused).
- Exoo 1996 (EJC 3, #R30) gave cubic graphs of girths 14, 15, 16 on 492, 1120 and 1400 vertices, which it calls smallest known, but Hoare's 406, S(31)'s 620 and Biggs's 990 were smaller, so they aren't in the history.
- The scanned copy of Bannai-Ito 1973 (J. Fac. Sci. Univ. Tokyo) in the inbox couldn't be decoded here; it isn't credited with any row (Damerell 1973 is).

### Third pass (2026-11-23)

- Brown 1967 (J. London Math. Soc.), Theorem (5.3), read: f(k,6) <= 2qk for a prime power q >= k. Those rows now cite it directly.
- Baker 1978, read: an elliptic semiplane with 45 points and 45 lines, 7 on each. Its incidence graph is a (7,6)-graph on 90 vertices, so n(7,6) <= 90 is now credited to Baker (via the survey, which makes the identification). O'Keefe and Wong 1981 keep the lower bound.

## Witnesses for nine bounds already in the history (2026-12-01)

An AI agent (Claude) built or imported witnesses for nine upper bounds from the literature that had only weaker certificates, or none. The programs are short and aren't in the repository; each certificate's `notes` has enough to rebuild its graph, or says where it came from.

- **(3,10) 70:** from the LCF notation `[-29, -19, -13, 13, 21, -27, 27, 33, -13, 13, 19, -21, -33, 29]^5`, usually given for the Harries graph. It was written from memory, not from a source, so the name isn't checked, but the graph is. A second 70-entry LCF list, remembered as the Balaban 10-cage's, also gives a cubic graph of girth 10.
- **(3,11) 112:** excision from the Tutte 12-cage, using the `cage-3-12-upper-126` witness: delete an edge with the four other neighbours of its ends, and suppress the 8 vertices left with degree 2. Deleting a subtree with t vertices leaves t + 2 vertices of degree 2, so t = 6 is the size that leaves 112 vertices. Of the four trees on 6 vertices with maximum degree 3, only this one works: no subtree that is a path, or a path of 5 vertices with one more leaf, keeps girth 11 (all 6-vertex subtrees were tried).
- **(7,6) 90:** a bipartite graph with Z_15 acting on three orbits of points and three of lines, from a 3 x 3 table of subsets of Z_15 with sizes 1, 3, 3 in every row and column, found by backtracking in 3 s. The same search with one orbit, for Z_45 and for Z_3 x Z_15 (a relative difference set), found nothing. It's a different construction from Baker's semiplane, and wasn't compared with it.
- **(17,8) 8738, (18,8) 10440, (20,8) 14480:** W(16), W(17) and W(19), built as described above for W(q). The checker's girth test is faster than the estimate above: a copy of it took 81 s, 125 s and 274 s on a laptop. The last is the slowest certificate in this family by a wide margin.
- **(3,9) 58, (3,13) 272, (3,15) 620:** imported from the SuiteSparse Matrix Collection, whose sequence AG-Monien/cage has 45 cage graphs as Matrix Market files (https://cise.ufl.edu/research/sparse/MM/AG-Monien/cage.tar.gz): `cage_3_9.1` (the first of its 18 graphs on 58 vertices), `cage_3_13` and `cage_3_15`. All 45 were checked for degree and girth. The others are already certified here or worse than the certificates here (its `cage_3_14` has 406 vertices, `cage_4_7` 76, `cage_8_5` 94 and `cage_9_5` 118), and its `cage_9_6` and `cage_10_6` have girth 4, not 6, so they aren't what their names say. Exoo's cage page has nothing for girth up to 16 beyond what was imported on 2026-11-14.

Not done: H(5) for (6,12) 7812 and the larger generalized hexagons and quadrangles ((8,12) 39216 would be far slower to check, by a rough estimate); the 2(k^3 - 2k) graphs of Gács-Héger for (7,8), (11,8), (13,8) and (19,8), whose paper wasn't read.

## D(5,7) and a faster girth check (2026-12-01)

- **(7,10) 33614:** the Lazebnik-Ustimenko graph D(5,7), given as a generator, certifies the bound from Lazebnik, Ustimenko and Woldar 1997 (Theorem A with q = 7).
- The girth check now runs a numpy bit-parallel search over edge arrays. The large certificates that took 12 to 172 s now take 0.1 to 2.1 s, and a 118,098-vertex D(5,9) checks in about 45 s at about 300 MB. So D(5,q) for (8,10) 104976 and (9,10) 118098 are now within reach, and the "Not done" cases above may be too.

## Taghiyev's Zenodo graphs imported (2026-12-01)

An AI agent (Claude) imported eleven graphs from three Zenodo deposits by S. Taghiyev (CC BY 4.0), which the 2026-11-23 review had left for checking first: (15,7) 7136, (16,7) 7920, (18,7) 10384, (20,7) 14418, (6,9) 3422, (7,9) 9324, (6,10) 6250, (5,11) 2656, (6,11) 7780, (4,13) 6757 and (4,14) 9792. The files are sparse6 already; each was read by two decoders, checked for order, regularity and girth, and written out again with the same vertex numbering. Reading a graph and testing its girth (a BFS from every vertex on bitsets) took at most 24 s on a laptop, the slowest being (4,14).

- The history has fourteen new rows: the eleven above, and three steps that Taghiyev's later deposits replaced within two days, (15,7) 7488 and (16,7) 8039 of 2026-11-08 and (7,9) 12246 of 2026-11-09. Those three graphs were checked the same way but have no certificates.
- The girth-9 deposit has two versions. Its rows are dated by the first (2026-11-09), since Zenodo lists the same sizes and MD5 checksums for the k = 6 and k = 7 files in both versions; only the second version's files were downloaded.
- (18,7) 10384 and (20,7) 14418 are three below Abreu et al.'s 2q^3 + 2q^2 - q for q = 17 and 19. Canli's (18,7) 10260 and (20,7) 14300 on House of Graphs (above) would be smaller still; they weren't checked and aren't in the history.
- Not imported: (16,8) 8064, which is above Bamberg, Bishnoi and Royle's 8032; (8,11) 39177, (9,11) 74368 and (10,11) 132811, and the girth-9 graphs for k = 8..20, which weren't downloaded: each has 38871 or more vertices, and the largest file is 189 MB.

## The rest of Taghiyev's graphs, and (5,9) 1056 (2026-12-01)

An AI agent (Claude) added the values that the import above left out, and certified those whose graphs fit the size limit. Each graph was read by its own decoder, checked for order, regularity and girth (a bit-parallel BFS from every vertex, in numpy) and, for the certificates, checked again with this family's checker.

- **(5,9) 1056:** version 3 of Exoo et al. (arXiv:2511.07247v3, 2026-11-27) improves its 1116 to 1056, so it has its own source, `exoo-et-al-2026-v3`; the journal version still gives 1116. The graph is n1056_k5_g9.g6 in the authors' repository (commit 8031c913c757, of 2026-11-26), converted to sparse6 with the same numbering. Checked in under 0.1 s.
- **Certified:** (8,9) 38871 (girth check about 3 s), (8,11) 39177 (4 s) and (9,11) 74368 (17 s), with the same vertex numbering as on Zenodo; xz -9e brings them to 268, 285 and 385 kB.
- **Attested:** the girth-9 deposit's graphs for k = 9..15, and (10,11) 132811, are over the size limit even with xz ((9,9) 65536 is 600 kB), so they're attested by link to Zenodo, with the file's SHA-256. This family's checker passed each downloaded file on a laptop: (9,9) in 10 s, (10,9) 104976 in 31 s, (11,9) 118098 in 42 s, (10,11) in 50 s, (12,9) 292820 in 5.5 min, (13,9) 322102 in 6 min, (14,9) 685464 in 28 min and (15,9) 742586 in 38 min. The deposit's second version, of 2026-11-10, is now its own source, `taghiyev-2026-11-10-girth-9`; the first version's (10,9) 132129 was also checked (53 s) and is in the history.
- **In the history only:** both versions' values for k = 16..20, files of 58 to 189 MB with 2 to 4.7 million vertices, which weren't downloaded: at the rate above, each would take hours to check. They're in `certificates/blocked.yml`. Most are described as built from the split Cayley hexagon H(q), so a generator for that construction could certify them. All of the girth-9 and girth-11 values improve on Lazebnik, Ustimenko and Woldar's graphs, the only earlier rows.
- (16,8) 8064 still has no row, since Bamberg, Bishnoi and Royle's 8032 is smaller. The House of Graphs personal communications (Jooken, Canli, Poláček) still aren't imported.

## House of Graphs records (2026-12-04)

PR #233 (gimdusun384-ops) certified 15 records listed on the House of Graphs cages page, and added them to the history: Poláček's (3,16) 702; Jooken's (7,8) 630, (11,8) 2574 and (13,8) 4290; Stubbe's (4,11) 712, (6,7) 288, (7,7) 546, (8,7) 755, (11,7) 2376 and (13,7) 4004; Saint's (6,9) 3420 and (6,10) 4896 (Zenodo); and Millions's (10,7) 1560, (12,7) 2823 and (14,7) 4612 (Zenodo). It also gave witnesses for nine bounds already in the history: (3,14) 372, (4,9) 270, (5,7) 152, (9,7) 1104, (10,5) 124, (11,5) 154, (11,6) 240, (13,5) 226 and (14,5) 280. The review added the steps that these records replaced within weeks, without certificates: Jooken's (7,7) 588, (11,7) 2464 and (13,7) 4134, and Canli's (8,7) 768, (10,7) 1570, (12,7) 2856 and (14,7) 4662.

- The page is rendered by JavaScript, but its text, the record table, the list of recent updates (which dates each record) and the references, is in the page's script bundle (`https://houseofgraphs.org/assets/index-*.js`, linked from the page's HTML), which can be downloaded and searched.
- The page's records for other constants were added the same day, without certificates: Stubbe's (4,13) 5720, (4,14) 9744, (15,5) 308, (15,7) 7102, (15,8) 7360, (16,7) 7648, (17,5) 434, (18,5) 466, (18,7) 10190, (19,5) 498, (19,7) 12920 and (20,5) 562; Millions's (20,7) 14232; Jooken's (19,7) 13224 and (19,8) 13566; and Canli's (18,7) 10260 and (20,7) 14300. Stubbe's (16,8) 8032 only ties Bamberg, Bishnoi and Royle, so it has no row. The 14 that are still records were certified the same day from the files the page links, at `https://houseofgraphs.org/data/cages/k<k>_g<g>_n<n>.g6` or `.s6` (the larger ones are sparse6; the graph6 ones were converted to sparse6 with the same numbering), each checked in under a second. Jooken's (19,7) 13224 and Canli's (18,7) 10260 and (20,7) 14300 are on the site too, under the same names as sparse6, but are superseded, so they have no certificates.
- Millions's deposit (doi:10.5281/zenodo.24695543) credits the construction of the girth-7 graphs to A. Canli's repositories (github.com/arhancanli), which weren't read.

## Bilateral hexagon excisions, splicing cascades, and PSL/PGL(2, p) Cayley graphs (2026-12-05)

`hashimoto-2026-cages` (`https://doi.org/10.5281/zenodo.24858352`, code and Lean 4 proofs at `https://github.com/ramuza0113-sketch/cage-problem-lean4`) addresses three of the open regimes noted above:

- **Bilateral `(1, 0) + (0, 1)` excision in `H(q)`:** in any `r`-regular bipartite incidence system, the union of a point-closed `(s, 0)`-structure and a line-closed `(0, s)`-structure is unconditionally an `s`-good structure with exact line count `|L_1| + |L_2| - |L_1 cap L_2|`. Pairing the conic-cone 4-space `S = {e = 0, f = a}` in `Q(6, q)` (`|L_1(S)| = q^4 + 3q^3 + q^2 + q + 1`) with the hyperbolic hyperplane `H_lambda : a + c + lambda f = 0` (`lambda = gamma(gamma - 1)` for `gamma` in `F_q \ {0, 1}` with `2*gamma != 1`, giving `Q^+(5, q)` of `q^3 + 2q^2 + 2q + 1` lines) achieves `|L_1(S) cap L_{H_lambda}| = (q + 1)^2` and `n(q, 12) <= 2(q^5 - 3q^3 - q^2)` for every prime power `q >= 4` (certified as a generator for `(7, 12) <= 31458`, and improving `k in {7, 11, 13, 16, 19}`). In characteristic 3 (`q = 3^e`), applying the Plucker Tits polarity to `S' = {b = 0, d = a}` gives `|L_2(S')| = 3q^3 + 3q^2 + q + 1` and `|L_1(S) cap L_2(S')| = 3q^2 + 12q + 1`, proving `n(3^e, 12) <= 2(3^{5e} - 5 * 3^{3e} + 11 * 3^e)` (first strict improvement past `k = 20` is `n(27, 12) <= 28501578`).
- **Exact-girth splicing for `g = 10` and `g = 11`:** explicit vertex-matching (`2d -> 2d - 1`, even `k`, `N - 1`), double-matching (`2d -> 2d - 1`, odd `k`, `N - 2`), and bipartite edge-bijection (`2d -> 2d - 2`, all `k >= 3`, `N - 2`) splices applied to `H(q)`, `H_1(q)`, and the proved bipartite `(15, 12)`-subgraph of order `1958400` (`araujopardo-balbuena-heger-2010`, Theorem 4) improve all 13 bounds `(8..20, 10)` and 11 bounds `(7, 11)` and `(11..20, 11)`, with generators included here for `(7, 11) <= 31456`, `(8, 10) <= 39214`, `(9, 10) <= 74896`, and `(10, 10) <= 132858`.
- **Why metacyclic Cayley searches stop at girth 14, and `PSL/PGL(2, p)` witnesses up to girth 16:** in every group with abelian derived subgroup (including `AGL(1, R)` and every metacyclic group), `[x, y]` and `[x^{-1}, y]` commute, forcing the universal length-7 collision `x y x^{-1} y^{-1} x^{-1} y x = x^{-1} y x y^{-1} x y x^{-1}` and capping girth at `<= 14` whenever two distinct non-involutive generator pairs are present. Switching to `PSL(2, p)` and bipartite coset generators in `PGL(2, p) \ PSL(2, p)` yields `(7, 10) <= 24360` (`p = 29`), `(5, 13) <= 285852` (`p = 83`), `(5, 14) <= 388944` (`p = 73`), `(4, 15) <= 51888` (`p = 47`), and `(4, 16) <= 103776` (`p = 47`), with generators included here for `(7, 10)`, `(4, 15)`, and `(4, 16)`. What failed: edge-addition on `B_2(0)` in `W(3, 8)` and `W(3, 16)` cannot reach girth 7 because generalized quadrangles have diameter 4.

## Semiplanes, girth-5 amalgams, two graphs from W(16), and H(11) and H(13) (2026-12-05)

An AI agent (Claude Fable 5.2, for himin397) built witnesses for eleven upper bounds from the literature that had weaker certificates, or none. None is a new bound. The programs aren't in the repository; each certificate's `notes` has what is needed to rebuild its graph, and each of the seven graphs of girth 5 and 6 was rebuilt from that description alone and compared with the witness.

- **(13,6) 336 and (19,6) 720:** the projective plane of order q without a point, a line not through it, the points of that line and the lines through that point. In coordinates: the points (x, y) other than (0, 0) and the lines [a, b] other than [0, 0] over GF(q), joined when ax + by = 1. A q-regular graph on 2(q^2 - 1) vertices, two fewer than Brown's 2q^2.
- **(16,6) 504 and (15,6) 462:** PG(2,16) as the cyclic plane of a perfect difference set mod 273 (found by a search over unions of orbits of the multiplier 2). Five of its elements are multiples of 13, so the residue classes mod 13 are 13 disjoint Baer subplanes, and deleting t of them leaves a (17 - t)-regular graph on 42(13 - t) vertices (built for t = 1 and 2). These two and the two above have the orders of the formulas noted for Abreu, Funk, Labbate and Napolitano (2006), whose paper wasn't read.
- **(9,5) 96 and (16,5) 336:** the 2(q^2 - 1) graph above for q = 7 and 13, with a graph G added inside each class of points on a line through the origin and a graph H inside each class of parallel lines. Each class is a copy of Z_(q-1), by the powers of a primitive root, and a 4-cycle through two points of a class and two lines of a class needs an edge of G and an edge of H with the same difference up to sign. So any G and H of girth at least 5 with disjoint sets of differences work, Cayley graphs or not: for q = 7, the hexagon 0-1-2-3-4-5 and the hexagon 0-2-4-1-5-3 (differences 1, and 2 and 3); for q = 13, two cubic graphs with differences in {1, 2, 3} and in {4, 5, 6}, from a backtracking search over the ways to split the six differences. This is the amalgam of the first section with inner graphs that aren't Cayley graphs, which gets past the degree-2 limit noted there. The orders are those of Jørgensen (2005), whose paper wasn't read; the graphs weren't compared with his.
- **(8,5) 80:** points and lines are the elements of a group of order 40 with a normal subgroup N of order 5, joined when y = x d for d in a set D of six elements whose quotients d d'^-1 are all different and outside N, with a pentagon added in each coset of N, of step 1 for points and step 2 for lines. That needs every element of D to act on N as 1 or -1. The groups Z_5 : Z_8 (with any action, Z_40 included) and Z_5 : (Z_4 x Z_2) with the trivial action or an action of order 4 have no such D (exhaustive within this form); Z_5 : (Z_4 x Z_2) with Z_4 acting by inversion has one, and the search stopped there. It has the order of Royle's 2001 graph and wasn't compared with it.
- **(16,8) 8032:** Bamberg, Bishnoi and Royle's Theorem 4.1 with a Baer subplane of the plane P^perp of W(3,16), built from the paper as read: 353 points and 353 lines are deleted.
- **(17,7) 8480:** the form of Abreu, Araujo-Pardo, Balbuena, Labbate and Salas's Construction 1 (delete a vertex x of the incidence graph of W(3,16), its neighbours and the neighbours of all but two of them, and add perfect matchings among the neighbours of the deleted vertices), with the matchings chosen in coordinates. The matchings can't be taken as freely as Lemma 6 of the paper reads. Its proof handles the sets X_ij and X_kj with the same j through a 1-factorization of K_q, and says that for different j the distances between the sets are at least 4. But two deleted points x_ij and x_kl on different lines through x aren't collinear, so they have q common neighbours besides x, and through each of these there is a line of X_ij meeting a line of X_kl. Built with the labels in increasing order and the 1-factorization {infinity, c}, a + b = 2c (mod 15), the graph had girth 6 (one attempt). What works: with x = (1,0,0,0) and the form x0 y1 - x1 y0 + x2 y3 - x3 y2, the lines on a deleted point (a, 0, 1, m) are paired by the involution v -> (v0 + m v1, v1, v2, v3). In suitable labels by GF(16), the correspondence between the lines on two deleted points is then a translation and the matching for m is x ~ x + m, so matchings with different m share no pair. This uses q even, as the paper's theorem does. Both versions of the paper were read (arXiv v1 and the journal's).
- **(12,12) 354312 and (14,12) 804468:** the generator of `cage-10-12-upper-132860` with GF(11) and GF(13) added to its field table and the long sparse6 header, as proposed above. The generators run in 35 s and 100 s, and this family's checker took 5 minutes and 29 minutes on a laptop.

Not done:

- H(16), H(17) and H(19) for (17,12), (18,12) and (20,12), with 2.2 to 5.2 million vertices. The same generator would build them (GF(16) needs a row in its field table), but the checker's time grows about as n^2 k, so each would take hours.
- (5,10) 1296: no graph was found for Exoo's 2012 value.
- The `hashimoto-2026-cages` bounds without generators, which were left to their author.
