# Degree-diameter notes

## Random Cayley graphs of metacyclic groups

Lower bounds for small orders came from a random Cayley graph of a metacyclic group: Z_m ⋊ Z_s with product (a, b)(c, e) = (a + r^b c, b + e), where r^s ≡ 1 (mod m), and a random inverse-closed connection set of size at most d. The search was a small C program. Cayley graphs are vertex-transitive, so it needs only one BFS from the identity per candidate. For each order N it picks random (m, s, r) and random connection sets. It covered d = 4 to 20 and k = 3 to 10. Each certificate's notes give the group and connection set, so the graph can be rebuilt.

**Cap of 4000 vertices.** The checker in `scripts/certificates/families/degree_diameter.py` originally ran a bitset BFS from every vertex on Python big integers, which costs roughly n³/64 word operations. On a lightly loaded machine, n = 3000 took about 8 s of CPU time and n = 4000 about 20 s. Bigger graphs fit within the 500 kB limit (sparse6 for n = 4000 and d = 20 is about 90 kB), so time was what limited them, and 4000 vertices was used as the cap. That is far below the records (up to about 10¹¹). At n = 4000, a few thousand random tries usually found a graph at once; that worked for 97 of 112 constants, and for (6,6) and (13,4) with more tries. The checker has since been sped up (see below), so the cap no longer applies.

**Constants where the search stayed below the cap**, searching downward in N from min(4000, record) with a few thousand tries per order, plus a sparser second pass:

| (d,k) | found | record |
|---|---|---|
| (4,8) | 2943 | 3243 |
| (4,9), (5,7) | 3996 | 7884, 6000 |
| (5,6) | 1554 | 2836 |
| (7,5) | 2394 | 2810 |
| (8,5) | 3955 | 5334 |
| (10,4) | 2041 | 2556 |
| (11,4) | 2500 | 3645 |
| (12,4) | 3976 | 6156 |
| (17,3) | 1140 | 2210 |
| (18,3) | 1421 | 2210 |
| (19,3) | 1500 | 2783 |
| (20,3) | 1771 | 2796 |

At order exactly 4000, 10⁶ tries failed for (4,9), (5,7), (8,5) and (12,4). For (5,6), 60000 tries at each order from 1600 to 2400 in steps of 16 found nothing. Metacyclic groups seem weak for degree 5 and diameter 6, or the search needs a better strategy than uniformly random generators. Diameter 3 with degree 17 to 20 is also well short of the records. Cartesian products of existing witnesses (degrees add and diameters add) and undirected Kautz graphs were much worse than random Cayley graphs here.

## The `cayley-metacyclic` witness format

Explicit graphs can't reach most records: a sparse6 file for a graph of millions of vertices is far over the 500 kB limit, and the all-pairs BFS in `diameter_at_most` runs k rounds over all the edges for each batch of 512 source vertices, so its work grows with n². The records at diameters 7 to 10 are almost all Cayley graphs of metacyclic groups, so `cayley-metacyclic` gives the group and the connection set instead of the edges (see certificates/README.md). A Cayley graph is vertex-transitive, so every vertex has the same eccentricity and one search from the identity settles the diameter. The edges are never built; the numbering and the group law are in certificates/README.md.

Measured on Taghiyev's 19 graphs (doi:10.5281/zenodo.24121859), with the layer sizes checked against the `layers` field of its `graphs.json` every time:

| (d,k) | order | time | peak memory |
|---|---|---|---|
| (12,7) | 2,116,115 | 0.1 s | 0.10 GB |
| (10,8) | 4,526,349 | 0.2 s | 0.11 GB |
| (8,10) | 27,061,815 | 1.0 s | 0.16 GB |
| (10,10) | 266,149,831 | 11.8 s | 0.54 GB |
| (12,10) | 1,693,378,199 | 99.0 s | 1.94 GB |
| (16,9) | 2,345,664,957 | 144.9 s | 2.45 GB |
| (13,10) | 3,792,687,274 | 233.0 s | 4.09 GB |

Resident peak from `/usr/bin/time -l`, one process per graph, so the interpreter and numpy are in the figures: 1.08 bytes a vertex at the top of the range. They come from a laptop, so read the times as indicative and the memory as the firm number. `CAYLEY_CHUNK` sets the part that isn't the per-vertex array, and it trades against numpy call overhead rather than against the work: at `1 << 22`, (13,10) took 195.9 s and 5.13 GB and (15,9) 75.7 s against 93.2 s, while groups below 300M vertices ran the same either way. It is `1 << 19` because a witness has about an hour to be checked and the memory is what decides whether a group can be searched at all. Other times, on a laptop with 16 GB: (17,9) on 3,970,800,200 vertices 414 s with about 4 GB; (20,8) 107 s; (19,8) 65 s; 2 s or less for each of Bhakar's.

**A bitset was measured rather than assumed.** It needs three of them, for the visited set and the two frontiers, and the frontier then has to be unpacked instead of found by scanning for a level, so it saves less than the array sizes suggest:

| vertices | one byte each | three bitsets |
|---|---|---|
| 19,230,227 | 0.8 s, 180 MiB | 1.3 s, 183 MiB |
| 179,451,819 | 8.1 s, 313 MiB | 12.8 s, 240 MiB |
| 266,149,831 | 11.6 s, 521 MiB | 18.8 s, 405 MiB |
| 1,693,378,199 | 95.5 s, 1853 MiB | 136.4 s, 1068 MiB |

Bits cost 1.4 to 1.6 times the time at every size, while the memory they save grows with n: nothing, a fifth, a fifth, 42%. A micro-benchmark on uniformly random indices said bits were faster, which is wrong for this search, whose images aren't uniform. The byte is kept because it is faster throughout, because storing the level in it is what removes the frontier array, and because bit arithmetic is harder to review in a checker. At the top of the range that costs about 1.8 GB, which is the trade to revisit if the limit needs raising.

**Pitfalls and limits.**

- **The group law has two conventions in circulation.** Comellas' description pages give [x, y] × [u, v] = [(x+u) mod m, (y·a^u + v) mod n], which is the one the format fixes and the one Taghiyev's deposit uses; the random search above uses the other, (a, b)(c, e) = (a + r^b c, b + e), which twists the other coordinate. Neither source warns about the other. Reading a witness under the wrong one is usually caught: for the 16 Taghiyev witnesses tried, 15 fail r^M = 1 (mod N) if the coordinates are swapped, and (12,8), which doesn't, fails the ranges allowed for r and for the elements. Multiplying on the other side is harmless, since a connection set closed under inverses makes g ↦ g⁻¹ an isomorphism between the two Cayley graphs.
- **The format only reaches records that are Cayley graphs of a semidirect product of two cyclic groups, with published parameters.** Taghiyev's deposit gives them for all 19 of its graphs: it lists half the connection set in `gens` plus, for odd degree, a self-inverse generator in `inv`. (14,10) 8,053,596,813, (15,10) 16,027,646,852 and (16,10) 29,980,608,233 are above `MAX_CAYLEY_VERTICES`, needing 8, 16 and 30 GB at a byte per element; that is a memory limit, not a limit of the format. Two records it cannot reach at all, (12,7) 2,219,399 and (16,7) 15,234,375, are Yugeswardeenoo's; Comellas' description pages don't cover those two, but the entries of his they do cover are voltage lifts over other groups rather than Cayley graphs, one "constructed as a two-copy voltage lift over the semidirect product Z11 ⋊265 Z268". A lift would need its own format, and what these two are has not been established here.
- The implementation was reconciled against the explicit path: for metacyclic Cayley graphs small enough to list (1,550 to 4,100 vertices, 8 random instances in three groups), the edges were built explicitly, `diameter_at_most` gave the true diameter d, and the new search agreed, reporting eccentricity at most d but not at most d − 1.

**Converting other authors' parameter files.** Rajiv and Bhakar both write the group the other way round from the format. Rajiv has Z_m ⋊_t Z_q with (a1, b1)(a2, b2) = (a1 + t^b1 a2, b1 + b2) and the element (a, b) written as the integer a + m b. Bhakar has ⟨x, y | x^N = y^M = 1, y x y⁻¹ = x^r⟩ with x^i y^j numbered i + N j, so x^i y^j · x^a y^b = x^(i + r^j a) y^(j + b), which is the same rule with m = N, q = M, t = r. The format has [x, y][u, v] = [x + u, y r^u + v]. Reading (a, b) as τ^a σ^b and [x, y] as σ^x τ^y for the same two generators, the deposits have σ τ σ⁻¹ = τ^t and the format has σ⁻¹ τ σ = τ^r, so the conversion is

    M = q,  N = m,  r = t⁻¹ mod m,  (a, b) ↦ [b, a r^b mod m]

which is an isomorphism of groups, so the Cayley graph is the same. Check that this map respects the product on 2000 random pairs for each group, and that the search from the identity gives the same layer sizes before and after the conversion (done with two separate implementations).

- Rajiv's `gens` is the whole connection set (d elements, closed under inverses). Bhakar's `connection_set` is half of it, with the involution included once when the degree is odd, so the inverses have to be added: the inverse of (a, b) is (−t^(−b) a, −b).
- Bhakar's `verification.txt` next to each construction has the layer sizes from the identity (`profile`); they matched in all eight cases tried.
- Rajiv's JSON files (`witnesses/mc_*.json` in each deposit's `data-and-verification.zip`) of October and September 30 state the encoding in an `encoding` field; those of September 24 (zenodo.22928337) don't. For (19,5) from that deposit, the graph built from the parameters under the same encoding was compared with the deposit's adjacency list `graph_d19_k5_n222972.adj.xz`: all 222972 lines have the same neighbours.
- Bhakar's constructions are in `construction.json` files of f4t4nt/degree-diameter-graphs (commit 937a820).
- Records above `MAX_CAYLEY_VERTICES` in these files: Rajiv's (18,9) 6645271633, (19,9) 10829019852, (20,9) 16669570133, (17,10) 50125320600, (18,10) 90017766839 and (19,10) 120461699776. Bhakar's and Rajiv's parameter files also hold constructions below Yugeswardeenoo's records: Bhakar's (6,10) 1394189, (7,8) 264440, (7,10) 6641680, (8,7) 139679, (9,8) 1961370, (9,10) 89543818, (10,7) 624690, (11,9) 81961120, (13,7) 3691038 and (13,8) 36275160, and Rajiv's (14,8) 65017283.
- The deposits' and the repository's own verifiers weren't run.

## Explicit graphs from published files

Record graphs up to a few hundred thousand vertices can be given as sparse6 after converting the authors' adjacency lists or edge lists.

- **Sources.** Comellas' table (https://web.mat.upc.edu/francesc.comellas/delta-d/, files under desc_g/adjacencies/) for records up to about 7000 vertices; Yugeswardeenoo's Zenodo deposits (versions 23691325, 24064364, 24150407, 24284158, 24400414 and 24478282, CC BY 4.0, 20 graphs converted); Rajiv's Zenodo deposits (zenodo.22907863, 22928337, 23052995, 23057003 and 23788455, CC BY 4.0). Rajiv's `data-and-verification.zip` holds the graphs as edge lists (`graph_*.edges` or `.edges.xz`) or as adjacency lists with line i giving the neighbours of vertex i (`.adj` or `.adj.xz`). Graphs given only inside SageMath scripts were read as text (sparse6 strings), not run.
- **Checks used.** Maximum degree d, diameter at most k, and diameter not at most k - 1, on the original numbering. The checker is faster than the n³/64 estimate above: 6000 vertices took 63 s and 6804 vertices 37 s (before the numpy BFS below).
- **Table typos and lags.** Comellas' table sometimes has newer records than the literature data here. Some entries have typos: the (6,6) entry 8802 is a typo for 8082 (the incidence graph of H(5), 7812 vertices, plus 270 subdivision vertices; the deposited file Zenodo 23624117, deg6_diam6_n8082.txt, has 8082 lines); the (8,6) page shows 40537 where the table says 40637 and the deposit has `deg8_diam6_n40637.txt`; Gupta's (6,6) entry of September 8, 2026 is shown with order 2794, a typo whose real order is unknown. Cross-check entry-page orders against the author's own file names.
- **Raw adjacency format.** de Messieres' (5,3) 76 file is in the table's "raw adjacency list" format (first vertex of each row is adjacent to the rest), not the implicit one; read as implicit it looks 6-regular.
- **Zenodo versions.** The DOIs in `literature/sources.yml` are sometimes Zenodo's concept DOI; the files are under the version's own record id (for example 23624117 resolves to version 23691325, and 23936152 to 23936153), which is what `https://zenodo.org/api/records/<id>` returns in `id`. Each version of de Messieres' deposit holds only the graphs it adds: (7,4) 684 is in version 3 only (zenodo.23167440, `graph_7_4_n684.txt`), version 4 (zenodo.23176213) has the (5,7) graph alone, and version 5 the two (13,3) graphs; all versions are under the concept record 23113462. Yugeswardeenoo's November 27 deposit (doi:10.5281/zenodo.24593415) holds six graphs, and the last is (15,5), not (16,5) as the table legend says.
- **Size limit and renumbering.** A sparse6 file in the original numbering is often over the 500 kB limit even with xz, e.g. (12,5) 41699 from Rajiv (`graph_d12k5_n41699.edges.xz`, zenodo.23056128) is 501 kB. Renumbering the vertices in breadth-first order from vertex 0, taking neighbours in increasing order of their original number, shrinks it (to 461 kB for that graph; diameter exactly 5 checked in about 18 s). Each graph was checked on its original numbering and the renumbered sparse6 was decoded and compared with the original edge by edge. Sizes of the xz of sparse6 after renumbering:

| (d,k) | order | source | original numbering | renumbered |
|---|---|---|---|---|
| (6,7) | 20400 | Gupta, edge list on the diameter 7 entry page of Comellas' table | not measured | 109920 |
| (6,8) | 80190 | Yugeswardeenoo, zenodo.24593415 | 543292 | 419108 |
| (7,4) | 684 | de Messieres, zenodo.23167440 | not measured | 3376 |
| (12,5) | 42352 | Yugeswardeenoo, zenodo.24150407 | 528456 | 495108 |
| (14,4) | 9720 | Bhakar, f4t4nt/degree-diameter-graphs at 937a820 | not measured | 110080 |

  (12,5) 42352 is 496 kB with its YAML file, so it has little room to spare.
- The (6,8) adjacency list has its vertices in no visible order: no block size dividing 80190 makes the neighbours of a block of consecutive vertices land in common blocks. So if the graph is a lift, its structure would have to be recovered from the graph itself.
- Rajiv's (12,5) 38167 is below his later 41699; the (14,5) graph 61887 is a worse witness than a (13,5) graph of 88452 vertices (monotonicity in d).
- Not tried: other roots or orders for renumbering (reverse Cuthill-McKee, or ordering by orbits if the automorphism group were known); graphs above 45,000 vertices (Yugeswardeenoo) and the 20 graphs above 60,000 vertices (Rajiv, smallest (14,5) 61887) as files; Rajiv's August 2026 deposit zenodo.22073603 ((20,5) 450000) wasn't downloaded. The next smallest record with a file is (14,5) 95790 (zenodo.24593415), with up to 2.8 times the edges of (6,8). The (4,9) 7884, (9,5) 9020 and (14,4) 9720 graphs are valid in a C check, but the Python check of 7884 was still running after 2 minutes when stopped for time.

## False twins and the `hamming-lines` format

Adding a false twin of a vertex (a new vertex joined to the same neighbors) keeps the diameter if it's at least 2, and raises by one the degree of each neighbor. So a graph of degree d and diameter k, with a set of S vertices whose neighborhoods are disjoint, gives N(d+1,k) >= n + S. Sami Hani Badaoui and Sarah Ellen Mary Vaughan used this on Dharunish Yugeswardeenoo's (16,5) graph on 159744 vertices, with S = 7936, for N(17,5) >= 167680. The same trick may lift other records by one degree; it only needs a large set of vertices pairwise at distance at least 3 in the record graph.

That graph is too big for sparse6 under the size limit, but it's made of 624 copies of the Hamming graph H(4,4) whose lines are matched in pairs, each pair joined as K_{4,4}, so the `hamming-lines` format stores only the matching and the clone sources (377 kB). See certificates/README.md. The degree-diameter checker runs a numpy BFS from 512 vertices at a time, as bits of eight 64-bit words per vertex, instead of a Python big-integer BFS per vertex: the 167680-vertex graph takes about 2.5 minutes.

## Finding sources

- Comellas' per-diameter entry pages (nine, dated separately) hold "Former result" chains showing records beaten within a day, which the main table's one value per cell hides; the table legend is dated. Entry pages for orders above about 20,000 lag the table (updated monthly) and have no per-entry history for diameters 7 to 10; intermediate steps there come only from dated deposits (Rajiv's Zenodo papers, Yugeswardeenoo's and Taghiyev's Zenodo records, Bhakar's commit dates).
- Authors' own repositories can be ahead of the table: Mizuno's repository (rmizuno42/ddp) marks results with `exceeds_table` and dates each graph in `results.json`; his (11,2) 108 was not in the table when found (108 vertices, 594 edges, 11-regular, diameter exactly 2, `results/degree11-diameter2/certificate/graph.edges`).
- Comellas' table covers only degrees 3 to 16. For degrees 17 to 20, the sources are Loz-Pineda-Villavicencio (tables 1-9 matched every d = 17-20 value used, including N(20,9) >= 12,951,451,931 in Table 8, which equals Loz-Širáň's old (16,10) number but is not a Wiki transcription error), PolarStar (Lakhotia et al., arXiv:2302.07217, 2023: 1830, 2128, 2394 at diameter 3 for degrees 18 to 20), Isham-Lakhotia-Monroe-Petrini (arXiv:2608.27253: 2340, 2470, 2600) and Rajiv's papers.
- combinatoricswiki.org serves a certificate for the wrong host (`*.grahameerskine.co.uk`), so its degree-diameter page can't be fetched; the newest Wayback snapshot is 2026-11-15.
- Zenodo's full-text search is close to useless for finding deposits: author surnames return unrelated work except for Yugeswardeenoo, whose name is rare. The reliable route is the table legend plus each author's own DOI series.
- Kerem Ozdemir's Zenodo record 23685374 (diameter-2 Cayley graphs for degrees 18 to 20 and more) improves only the Cayley table, not the general one.
- Defect-1 nonexistence for regular graphs (Bannai-Ito 1981) is stated only in a closing remark, without a full proof; Jørgensen 1992, Conde-Gimbert 2009 and Miller-Pineda-Villavicencio 2009 confirm the upper bounds credited to them. The (17,2) graph of order 274 in Loz-Pineda-Villavicencio is the EFH-Brown graph of Erdős-Fajtlowicz-Hoffman 1980.
- An improved Moore bound for girths seven and eleven (arXiv:2611.26037) is about girth, so it belongs to the cage family.

## Ideas

- A witness format for voltage lifts would reach records that `cayley-metacyclic` can't. Comellas' description pages present Yugeswardeenoo's entries as lifts over groups rather than Cayley graphs, and a lift of a base graph B over a group G has one orbit per vertex of B, so the diameter follows from |V(B)| searches instead of n, the same saving this format gets with |V(B)| = 1.
- For the small-k constants (k = 3 and 4 with d ≥ 10) and (5,6), (7,5), where the records are within reach of explicit graphs, better constructions matter. Options: other group families (semidirect products with non-cyclic kernels, as in Loz's and the Exoo tables), hill-climbing on the connection set instead of independent random tries, and known algebraic constructions for diameter 3, such as voltage graphs over Brown polarity graphs.
- Rajiv's and Bhakar's metacyclic graphs fit `cayley-metacyclic` directly; a lift format could be tried on the two records the format can't reach, (12,7) and (16,7).
- Adding false twins to other record graphs, as above.
