# Binary codes

## Classical constructions

Each of these reaches the record size.

- Shortened extended Hamming codes (d = 4, n = 6-8, 13-16, 25-28), the extended Golay code and its shortenings (d = 8, n = 18-25), the first-order Reed-Muller code RM(1, 4) and its shortenings (d = 8, n = 12-16).
- Hadamard codes from Paley matrices of orders 12, 20, 24 and 28 (the last from the second Paley construction with q = 13) and their shortenings (A(4m, 2m) = 8m, A(4m - 1, 2m) = 4m, A(4m - 2, 2m) = 2m).
- The Nordstrom-Robinson code, built as the Gray image of the octacode, and its shortenings (d = 6, n = 13-16).
- A(25, 12) >= 52 from the Paley conference matrix of order 26 (over GF(25)): the rows of (J + Q)/2 and (J - Q)/2 with zero diagonals, and the all-zero and all-one words.
- Linear codes from Grassl's tables (codetables.de): Wagner's [23, 14, 5] code, extended and shortened, for A(24, 6) and A(23, 6), and a quasi-cyclic [27, 10, 9] code, extended, for A(28, 10) and A(27, 10).
- Construction X: A(20, 6) >= 2048 and A(19, 6) >= 1024. The Nordstrom-Robinson code N spans a linear [16, 11, 4] code H, and H is the disjoint union of eight translates of N (an exact-cover search finds them at once). Each word of the i-th translate gets the i-th word of the even-weight code of length 4 as a tail: words of different translates are at distance at least 4 in H and at least 2 in the tails. A(19, 6) is the shortening. Sloane, Reddy and Chen's paper wasn't consulted, so the code may differ from theirs.

## Published constructions

Extended by a parity bit where the source has odd d.

- Milshtein's unions of cosets (zenodo 21633500) for A(17, 4) to A(20, 4), and his listed words and their complements for A(17, 6) (milshtein-2019).
- Östergård's union of cosets for A(22, 10) (ostergard-2003).
- Ota, Osa and Harada's listed codewords (arXiv:2610.11609) for A(23, 10), A(25, 10) and A(26, 12).
- Laaksonen and Östergård's orbit codes (arXiv:1604.06022 v1 and v3) for A(21, 4), A(22, 4), A(24, 4) and A(24, 10), and A(23, 4) as A(24, 4) shortened, given by orbits of the subgroup fixing the first coordinate (order 1024, 160 orbits). Pitfall: the second generator for A(24, 4) as printed in v3 lacks the 2-cycle (23 37), which its pairing of coordinates with their complements forces; with it restored the code checks.

## Search methods that worked

- Small codes (at most 8 words, d >= 6): simulated annealing on random words, flipping bits to reduce the total shortfall of pairwise distances below d. Each took under 3 seconds.
- A(9, 4) = 20, A(10, 4) = 40, A(11, 4) = 72 and A(12, 4) = 144: tabu search for a clique among the words of even weight (2^(n-1) vertices, joined at distance at least 4). Each took seconds to a minute.
- Linear [18, 9, 6], [22, 12, 6] and [27, 7, 12] codes: simulated annealing on the redundancy part A of a systematic generator matrix [I | A], minimizing the sum of squared shortfalls of the codewords of weight less than d (all 2^k codewords enumerated with numpy at each step). The same search, 60,000-500,000 steps per seed, didn't find [23, 13, 6], [24, 14, 6], [27, 13, 8], [28, 14, 8], [27, 9, 10] or [28, 10, 10] within a few minutes each, though all exist.
- A double circulant [28, 14, 8] code [I | circ(a)], by exhaustive search over the first row a (the first hit, a = 00000111010111), and its shortening, a [27, 13, 8] code, for A(28, 8) and A(27, 8).
- A(17, 8) >= 36 from a code closed under cyclic shifts of the 17 coordinates: the all-zero and all-one words and two orbits of 17 words of weight 9. The search lists the orbits of the cyclic shift (7712), keeps those whose words are pairwise at distance at least 8 (742), and looks for compatible orbits. It takes seconds.
- A(26, 10) >= 384 from six cosets of a linear [25, 6, 11] code, extended by a parity bit. The linear code comes from simulated annealing on a systematic generator matrix. For the cosets, the syndromes of all vectors of weight at most 8 are marked in a table of 2^19 entries (eight rounds of adding one column of the parity-check matrix). A coset is at distance at least 9 from the code exactly when its syndrome is unmarked, and two cosets are at distance at least 9 from each other exactly when the sum of their syndromes is unmarked. An exhaustive search among the 1326 unmarked syndromes finds five whose pairwise sums are unmarked too, in under a second.
- A(21, 10) >= 42 from a code of length 20 and distance 9, extended by a parity bit. The code is invariant under a permutation of order 5 (four 5-cycles): eight orbits of five words and two fixed words. Simulated annealing on the eight orbit representatives and two more words (cost: the total shortfall of pairwise distances below 9) reached zero in one of six runs of 20 million steps, after 1.7 million steps.

## Searches that fell short

- Plain simulated annealing on random words for A(17, 8) >= 36, A(21, 10) >= 42, A(22, 10) >= 64 and A(25, 12) >= 52: 18 seeds of 2 million steps each found nothing. Plain annealing doesn't scale to these; prescribing an automorphism group, as in the literature, is the usual way.
- Unions of cosets of a linear code for A(25, 6) >= 20480 and A(26, 6) >= 40960: random subcodes C of dimension 9-11 of the Golay code padded with zero coordinates, then tabu search for a clique of 20480 / 2^k (or 40960 / 2^k) syndromes, pairwise differing by a syndrome of coset weight at least 6. Five subcodes and three seeds each, 60,000 steps per seed, found nothing; the cosets of the full Golay code are all too shallow (its covering radius is 4). Better choices of C, such as those of Laaksonen and Östergård, would be the next thing to try.
- Codes closed under a cyclic permutation for A(21, 10) >= 42: the orbits whose words are pairwise at distance at least 10, then an exhaustive search for compatible orbits with 42 words in all. None exists for a 21-cycle (2816 such orbits), for a 20-cycle with one fixed coordinate (316 orbits), or for a 19-cycle with two fixed coordinates (24 orbits, at most 40 words). Three 7-cycles leave 125448 orbits, which weren't searched exhaustively; annealing on six orbit representatives (six runs of 20 million steps) didn't reach a code. Among codes invariant under the non-abelian group of order 21, the largest has 31 words when the group acts regularly on the 21 coordinates and 28 words when its elements of order 3 fix three coordinates (both searches exhaustive). With three 7-cycles and complementation no two orbits are compatible. Annealing with other prescribed permutations of the length-20 code (six 3-cycles, or none at all for 36 words) didn't reach zero either; four 5-cycles did.
- Beyond the published values for A(21, 10): the same annealing with four 5-cycles and 43 words (eight orbits and three more words) didn't reach zero in 12 runs of 60 million steps.
- Beyond the published values for A(26, 10): no seven pairwise compatible cosets exist for any of 12 linear [25, 6, 11] codes from annealing (exhaustive for each; the codes show only two counts of unmarked syndromes, 1326 and 1612, so few inequivalent codes were sampled), nor for 18 linear [25, 6] codes annealed only to minimum weight at least 9; 12 linear [25, 7] codes of minimum weight at least 10 have no four compatible cosets; and for six [25, 5, 12] codes a search for 13 cosets, cut off after four minutes each, found nothing.

## Upper bounds

Most upper bounds come from linear or semidefinite programming (Delsarte; Schrijver; Gijswijt, Mittelmann and Schrijver), whose dual solutions would have to be made exact and checked in Lean. Some exact small values follow from simpler counting (the Plotkin and Johnson bounds), which could be a place to start.
