module

/-!
# Book Ramsey cells: a compact text encoding of hint lists

Hints are untrusted data: a wrong hint only makes a check fail. `decodeHints` reads a string of base-26 numbers,
most significant digit first, with lower-case continuation digits and an upper-case final digit; `.` ends a list.
For example `"BcA.."` is `[[1, 52], []]`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen

/-- The decoder: current number `n`, current list `cur` (reversed), finished lists `acc` (reversed). -/
def decAux : List Char → Nat → List Nat → List (List Nat) → List (List Nat)
  | [], _, _, acc => acc.reverse
  | c :: cs, n, cur, acc =>
    if c.toNat = 46 then decAux cs 0 [] (cur.reverse :: acc)
    else if 97 ≤ c.toNat then decAux cs (n * 26 + (c.toNat - 97)) cur acc
    else decAux cs 0 ((n * 26 + (c.toNat - 65)) :: cur) acc

/-- The hint lists of a string. -/
def decodeHints (s : String) : List (List Nat) := decAux s.toList 0 [] []

example : decodeHints "BcA.." = [[1, 52], []] := by decide

/-- The hint lists of a list of strings, read as one text. The kernel reads a string literal in time quadratic in its
length, so long texts are given in short pieces. -/
def decodeHintsL (ss : List String) : List (List Nat) := decAux (ss.flatMap String.toList) 0 [] []

example : decodeHintsL ["B", "cA.."] = [[1, 52], []] := by decide

end LeapsInBounds.Proofs.BookRamseyGen
