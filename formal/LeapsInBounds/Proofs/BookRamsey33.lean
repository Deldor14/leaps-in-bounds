import LeapsInBounds.Proofs.BookNearDiagonal.BookUpper

/-!
# The diagonal three-page book Ramsey bound

Rousseau and Sheehan, *On Ramsey numbers for books* (1978), give
`R(B₃, B₃) = 14`. We certify the upper bound using the project's Goodman
identity. If neither color has a three-page book, every edge lies in at most
two triangles of its color. At a vertex of red and blue degrees `r` and `b`,
we have `r + b = 13` and `r * b ≤ 42`. These bounds contradict the identity
counting ordered triples of distinct vertices.
-/

namespace LeapsInBounds.Proofs.BookRamsey33

open Goodman

/-- Every graph on fourteen vertices contains a three-page book in the graph
or in its complement. -/
theorem upper : LeapsInBounds.BookRamsey.UpperBound 3 3 14 := by
  apply BookUpper.toOfficial
  apply BookPortable.upper_of (r := 2) (b := 2)
  intro e sym cap
  let V := List.range 14
  have nd : V.Nodup := List.nodup_range
  have len : V.length = 14 := List.length_range
  have budget := deficit (V := V) nd sym cap
  have perVertex (x : ℕ) (hx : x ∈ V) :
      2 * degree V e x + 2 * codegree V e x + 3 * (degree V e x * codegree V e x) ≤ 152 := by
    have sum := degrees (e := e) nd hx
    rw [len] at sum
    change degree V e x + codegree V e x = 13 at sum
    have product : ∀ d : Fin 14, d.val * (13 - d.val) ≤ 42 := by decide
    have maxProduct := product ⟨degree V e x, by omega⟩
    change degree V e x * (13 - degree V e x) ≤ 42 at maxProduct
    rw [show 13 - degree V e x = codegree V e x by omega] at maxProduct
    omega
  have bound := (tight_total V _ (fun _ => 152) perVertex).1
  rw [constant, len] at bound
  rw [len] at budget
  omega

end LeapsInBounds.Proofs.BookRamsey33
