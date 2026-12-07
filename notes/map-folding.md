# Map folding

## Exact counts by listing every folding (generators)

Lower bounds are certified by listing every folding. Sizes reached, with counts matching OEIS A001415, A001416 ([OEIS A001416](https://oeis.org/A001416)) and A001418 where those exist:

- Plain witnesses: 2 × 2 to 2 × 8, 3 × 3 and 4 × 4. The largest (2 × 8, 320,896 foldings) is 330 kB with xz. 3 × 4 (15,552) and 3 × 5 (201,240, 224 kB with xz) likewise.
- Generators (`format: generator`, output `stacks`): 2 × 9, 2 × 10, 3 × 6, 4 × 5, 3 × 7, 2 × 11 and 4 × 6. The search inserts the cells into the stack one at a time in row-major order. Inserting cell k adds creases to its left and upper neighbours; a gap is allowed for one of them when it's in the same region of the nested creases already on that edge as the neighbour, found by one scan of the stack per edge. Crossings among placed creases can't be undone by later insertions, so this finds every folding once.

Generating and checking, on a busy machine:

| Map | Foldings | Output | Time | Memory |
| --- | --- | --- | --- | --- |
| 2 × 9 | 1,787,904 | 34 MB | about 2 min | |
| 3 × 6 | 2,016,432 | 38 MB | about 2 min | |
| 4 × 5 | 6,139,920 | 129 MB | about 10 min | 1.8 GB |
| 2 × 10 | 9,381,840 | 197 MB (just under the 200 MB limit) | about 19 min (8 min of CPU) | 2.6 GB |
| 3 × 7 | 21,582,624 | | about 7 min, with another check alongside | |
| 2 × 11 | 51,081,844 | | about 25 min, with another check alongside | |
| 4 × 6 | 94,808,928 | | 16 min alone | 2.9 GB |

The generator is the limit once the checker reads generator output as a stream: the Python search finds about 100,000 foldings a second on one core, while the checker keeps up with several hundred thousand. 4 × 6 failed verification when run alongside another check, because its generator didn't finish within the checker's hour, so verify it alone. 5 × 5 (186,086,600) and 3 × 8 (201,060,768) also generate correctly but took about an hour each with other jobs running; larger counts are further out.

## Lean upper bounds by relative-rank insertion

An exact count for the trusted map folding predicate via canonical cyclic cuts, insertion by relative rank, and disjoint groups of frontier states. Each cell is inserted at a gap of the existing stack. Interval tests compare the gap and the older endpoint with the interval of the older crease. The larger cases use a natural-number bit set for the allowed gaps. All equivalences, including transposition and the finite partition, have Lean proofs.

- The proof counts row-major height lists after a canonical cyclic cut. It packs heights as base-16 digits with a proved correspondence to the list search and checks each subcount in the kernel. It reaches the exact counts for 2 × 2 to 2 × 8, 3 × 3 and 4 × 4. A separate C++ run compared the full output of exhaustive permutation and insertion searches for five small sizes, and the independent C++ enumerator and generated Lean tables agree with the counts reported by Lunnon (1971).
- 3 × 4 and 3 × 5 (`MapFoldingParallel.ThreeByFour` and `MapFoldingParallel.ThreeByFive`): the proofs transpose to 4 × 3 and 5 × 3 and reuse the existing packed, cyclically normalized enumeration. Each schedule is checked against the crease rules. An equality checks the complete ordered frontier against the concatenated blocks, and the kernel checks each block subtotal. The frontier splits have depths 9 and 10, with 12 and 56 blocks respectively.
- For 3 × 5, direct column-first insertion and transposed row-first insertion have the same frontier sizes and the same multisets of rules at each step. The transpose uses the existing correctness theorem and avoids a separate column-first relabeling proof. An independent C++ search inserted into every linear stack gap, checking crossings of explicit crease pairs, and reproduced both counts.
- Replay times grow with the count: about 4.5 minutes for 2 × 8 and 5 minutes for 4 × 4, split into blocks of frontier states that Lake builds in parallel.

## Trivial upper bound

(mn)! in Lean (`MapFoldingFactorial.lean`, using `StampFoldingSmall.count_le`). The factorial is checked by `rfl` with `maxRecDepth` raised, about a second for 126!.

## Product lower bounds

For foldings `s` of the strip of `n` and `t` of the strip of `m` (levels `s(j)`, `t(i)`), the cell `(i, j)` at level `t(i) n + s(j)` for even `i` and `t(i) n + n - 1 - s(j)` for odd `i` is a folding: fold every row the same way, then fold the strip of rows. The same with rows and columns swapped gives as many more, and the two sets don't overlap for `m, n >= 2` (a row and a column can't both be contiguous in the stack). So there are at least `2 s(m) s(n)` foldings, but this isn't proved in Lean: the witnesses list products rather than a proved count.

- Plain witnesses list the first products in lexicographic order, as many as fit in about 430 kB with xz (80000 to 120000). The checker accepts cells as comma-separated decimals for maps of more than 36 cells.
- Generators print many more. The generator lists the foldings of the shorter strip, loops over those of the longer strip as a depth-first search finds them, and writes each row once per strip folding, so that each product is a join of the rows in the order of the other strip folding; it takes seconds. With the streaming checker, maps of more than 36 cells are written with two base-36 characters per cell, and the number printed is set by checking time, about 5 minutes each: all 2 s(m) s(n) products where that fits (3 × 15: 62,432,280; 4 × 9, 4 × 11 to 4 × 14; 5 × 9 to 5 × 13; 6 × 8 to 6 × 12; 7 × 8 to 7 × 11), and otherwise as many as fit, half of each kind, from 133 million for 3 × 16 down to 51 million for 7 × 18. Checking runs at about 170,000 stacks a second for 7 × 18 (126 cells) on an 8-core laptop, faster for smaller maps. Verified two at a time, they took 9 s to 15 minutes each (most 4 to 10 minutes). The earlier generators of this kind were limited to 200 MB of output (500,000 to 1,590,000 products).

## Pitfalls

- A table on Code Golf Stack Exchange (question 276709) has 4 × 5 to 4 × 8, 4 × 10, 5 × 6 to 5 × 8 and 6 × 7, but its 4 × 9 entry conflicts with its 9 × 4 entry.

## Ideas

- A faster generator for the exact counts: the Python search is the limit for maps (about 100,000 foldings a second). Keeping the partial stack as bytes of cell numbers instead of a string of digits gave the same output only 16% faster; 5 × 5, 3 × 8 and 2 × 12 need maybe 3 to 5 times faster, such as a search that updates the nesting of the creases on each edge as cells are inserted rather than rescanning the stack.
- A Lean proof of `count m n >= 2 * count 1 m * count 1 n` (the product construction above) would give much better lower bounds from the stamp counts, once those are proved in Lean.
- More Lean upper bounds from the counting procedure above, such as 2 × 9.
