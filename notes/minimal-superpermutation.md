# Minimal superpermutations

## Constructions

- The standard recursive construction (replace each permutation `p` of `n - 1` symbols, in order of first appearance in the string for `n - 1`, with `p n p`, merging overlaps) has length `1! + 2! + … + n!`. Checked for `n` up to 9 (46233 for `n = 8`, 409113 for `n = 9`). The string for `n = 9` is 409 kB, so it's stored xz-compressed (22 kB). The checker takes a few seconds.
- Egan's construction (`egan-superpermutations`) has length `n! + (n-1)! + (n-2)! + (n-3)! + n - 3` (46205 for `n = 8`, 408966 for `n = 9`) and uses Williams' Hamilton cycles in a Cayley graph of the symmetric group. Not reproduced here; the published strings are used instead.

## Published strings as witnesses

- The superpermutators repository (github.com/superpermutators/superperm, `superpermutations/<n>/`) keeps record strings, used for n = 6 to 9. For n = 8 it has strings shorter than Egan's 46205: 46204 (Raudvere), 46188 and 46173/46174. A string of length 5905 for n = 7 (Teodorescu, on the Google Group) wasn't in the repository when checked.
- The Superpermutation Almanac (https://superpermutations.com) lists words with raw text at `https://superpermutations.com/w/<id>/download/text` (data CC BY 4.0), and `/api/words` lists them with SHA-256 hashes. It has the n = 7 string of length 5905 (W-0021) and n = 9 words down to 408689 (W-0270, Echols).
- Pitfall: the Almanac writes a word on the symbols 0 to n - 1 and the checker here wants 1 to n, so shift each symbol by one. Compare the SHA-256 of the downloaded word with the one in `/api/words/<id>` first.
- A certificate for the shortest word implies the others, so shorter-but-superseded words need not be kept.
- L(6) = 872 is proved (`gheorghe-2026` and later Lean proofs), so for n = 6 the lower bound needs a Lean proof rather than a witness.
