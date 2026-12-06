# Erdős unit distance problem

## Certificates here

Lower bounds for every n from 2 to 30 are certified by exact points in the Moser lattice, the integer combinations of 1, ω₁, ω₃ and ω₁ω₃ with ω₁ = e^{iπ/3} and ω₃ = (5 + i√11)/6, so coordinates lie in Q(√3, √11). The lattice has 18 unit vectors (Engel et al. 2024), so a point (a, b, c, d) is adjacent to (a, b, c, d) + u for those 18 u. Found on 2026-12-02 by Claude Opus 5.5:

- n ≤ 26 and 28: a beam search from a single point, adding one lattice point at a time (keeping 400 graphs per size, after canonizing under the lattice's 12 rotations and reflections and translation) with two rounds of backward passes that delete a point. It matches every record for n ≤ 28 except n = 27 (it reaches 80, like plain beam search in Engel et al.), 29 (88) and 30 (92).
- n = 27 to 30: the Minkowski sum of three unit triangles of the lattice, found by trying all triples of its 18 triangles at the origin, gives H(3, 3) with 81 edges; adding three more points exhaustively gives 85, 89 and 93.

Upper bounds for n from 4 to 9 are certified by Lean proofs: u(4) ≤ 5 and u(5) ≤ 7 (`UnitDistanceFour`, `UnitDistanceFive`), and u(6) ≤ 9, u(7) ≤ 12, u(8) ≤ 14 and u(9) ≤ 18 (`UnitDistanceSix` to `UnitDistanceNine`, by deletion counting, with u(8) excluding the forbidden graph F(6,9,1) by a midpoint argument).

## Not yet certified

Upper bounds for n ≥ 10 need Lean proofs. Alexeev, Mixon and Parshall's are computer-assisted (enumerating graphs free of 74 forbidden subgraphs, then a custom embedding solver), and Ágoston and Pálvölgyi's for 22 ≤ n ≤ 30 come from a crossing-number inequality (the proposition in their Section 6), which could be more tractable to formalize, though it rests on a multigraph crossing lemma.

## Searches

None beyond reproducing the records. Engel et al. searched the Moser lattice up to n = 100 with no improvement for n ≤ 30; one of Alexeev, Mixon and Parshall's densest 17-vertex graphs isn't in the Moser ring, so searches beyond the lattice (other lattices with many unit vectors, Ruhland arXiv:2410.16172, Radchenko 2021) could be worth trying for 22 ≤ n ≤ 30, where gaps remain (60-61 for n = 22 up to 93-110 for n = 30).
