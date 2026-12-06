# Equiangular lines

## Certificates here

Lower bounds for d = 5 to 42 are certified by Seidel-matrix witnesses (graph6 plus `lambda`), built on 2026-11-29 from published constructions and checked with the family's checker:

- d = 5, 6, 7 to 14: Petersen graph, Clebsch graph, and the 28 lines of E7 (vectors with two entries -3 and six entries 1), all with lambda = 3.
- d = 15: complement of the Latin square graph of the cyclic Latin square of order 6, srg(36, 20, 10, 12); d = 16: collinearity graph of W(3), srg(40, 12, 2, 4). Both lambda = 5.
- d = 17: Netto triple system on Z_19 (greaves-et-al-2014, Example 5.18).
- d = 18: the matrix F_1 of greaves-et-al-2021 (Figure 1), read from the arXiv TeX source. Their Figures 2 to 4 give three more 57-line systems.
- d = 19 to 23: all from the Witt design, with the octads generated as the lexicode of 8-subsets of {1,...,24} (as in lin-yu-2018). With f(E) = 4 e_E - 4 e_1 - e_Sigma for octads E containing 1: the 276 lines in R^23 are the 253 vectors f(E) plus e_Sigma - 4 e_1 - 8 e_i (i = 2..24); 176 of them are orthogonal to e_1 - e_2 (rank 22), and 126 of those are also orthogonal to the octad e_{2,3,4,5,9,16,19,22} (rank 21). The 90 and 72 lines are Lin and Yu's selections (orthogonality to e_1 - e_2, c_1, c_2, and e_1 - e_3 for 72).

- d = 43: Taylor's 344 lines from the unitary two-graph U(7) (`taylor-1971`, Chapter 4, Section 4). Represent GF(49) as GF(7)[i] with i squared equal to -1. Enumerate projective triples with first nonzero coordinate 1 for which the standard Hermitian self-product vanishes. Two of the 344 points are adjacent when the norm to GF(7) of their Hermitian product is 1, 2 or 4. The resulting integer matrix G = 7I + S satisfies G squared = 56G and has trace 2408, giving a positive semidefinite Gram matrix of rank 43.

- d = 2 and d = 4 (2026-12-01, by an AI agent, Claude): K_3 with lambda = 2 (three lines 60 degrees apart) and the 6-cycle with lambda = 3 (Seidel eigenvalues -3 twice, 1 three times, and 3). The 6-cycle came from an exhaustive search over the graphs on 6 vertices with integer lambda from 2 to 7.

- Upper bounds for d = 2, 3, 7 and 23 (3, 6, 28 and 276) are certified by a Lean proof of Gerzon's absolute bound N(d) ≤ d(d+1)/2 (`EquiangularGerzon.absolute`), which is tight in those dimensions.
- d = 3, lower bound 6: the 6 diagonals of the icosahedron, at angle arccos(1/√5), certified by a Lean proof with exact golden-ratio coordinates (`EquiangularIcosahedron`), since a Seidel-matrix witness needs an integer `lambda`, which certifies at most 4 lines in R^3.
- d = 4, upper bound 6: a Lean proof (`EquiangularFour`) that splits on the signs of the inner products, shows that every 5 × 5 Gram determinant must vanish, and checks the 2^15 sign patterns by kernel computation. With the 6-cycle above, N(4) = 6 is certified.

## Not yet certified

- Other upper bounds need Lean proofs. The recent ones are computer-assisted (characteristic-polynomial enumeration in greaves-et-al-2020, greaves-et-al-2021 and greaves-syatriadi-2022, with code at github.com/grwgrvs; lattice embeddings in djaljapayan-et-al-2026, code at github.com/Wideep886/Equiangular_Lines_Maxima), so formalizing them would be a large project.

## Searches

None yet. The only open constant in the table (if djaljapayan-et-al-2026 holds) is d = 42, 276 <= N(42) <= 288; 288 is the relative bound at angle arccos(1/7), so a better lower bound would need more than 276 lines at angle arccos(1/7) in R^42 (Lin and Yu found 248).
