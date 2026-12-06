import LeapsInBounds.Proofs.BookNearDiagonal.BookUpper

/-!
# Diagonal book Ramsey numbers

The diagonal case of Rousseau and Sheehan's Theorem 2 in
[*On Ramsey numbers for books* (1978)](https://doi.org/10.1002/jgt.3190020110)
gives `R(B_k, B_k) ≤ 4k + 2` for every positive `k`.

In a coloring without a monochromatic book, every edge belongs to at most
`k - 1` triangles of its color. The project's Goodman identity then bounds
the count of ordered triples in terms of the red and blue degrees. The
arithmetic mean–geometric mean inequality makes the bound at each vertex
strictly smaller than the number of ordered pairs of other vertices.
-/

namespace LeapsInBounds.Proofs.BookRamseyDiagonal

open Goodman

/-- With at most `m` pages per edge, red and blue degrees summing to
`4m + 5` give strictly less than the required contribution at one vertex. -/
private theorem vertexScore (m r b : ℕ) (sum : r + b = 4 * m + 5) :
    m * r + m * b + 3 * (r * b) + 1 ≤ (4 * m + 4) * (4 * m + 5) := by
  have amgm : 4 * r * b ≤ (r + b) ^ 2 := by
    rcases Nat.le_total r b with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      grind
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      grind
  rw [sum] at amgm
  rw [← Nat.mul_add, sum]
  grind

/-- Every graph on `4k + 2` vertices contains a `k`-page book in the graph
or in its complement. -/
theorem diagonal (k : ℕ) (hk : 0 < k) : BookRamsey.UpperBound k k (4 * k + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  apply BookUpper.toOfficial
  apply BookPortable.upper_of (r := m) (b := m)
  intro e sym cap
  let V := List.range (4 * (m + 1) + 2)
  have nd : V.Nodup := List.nodup_range
  have len : V.length = 4 * (m + 1) + 2 := List.length_range
  have h₁ : V.length - 1 = 4 * m + 5 := by omega
  have h₂ : V.length - 2 = 4 * m + 4 := by omega
  let scoreAt := fun x => m * degree V e x + m * codegree V e x +
    3 * (degree V e x * codegree V e x)
  let pairs := (4 * m + 4) * (4 * m + 5)
  have perVertex (x : ℕ) (hx : x ∈ V) : scoreAt x + 1 ≤ pairs := by
    exact vertexScore m _ _ ((degrees (e := e) nd hx).trans h₁)
  have totalBound : total V scoreAt + V.length ≤ pairs * V.length := calc
    _ = total V (fun x => scoreAt x + 1) := by rw [Goodman.add V scoreAt (fun _ => 1), constant, Nat.one_mul]
    _ ≤ total V (fun _ => pairs) := (tight_total V _ _ perVertex).1
    _ = _ := constant V pairs
  have count := deficit (V := V) nd sym cap
  rw [h₂, h₁] at count
  change pairs * V.length + total V (slack V e m m) = total V scoreAt at count
  omega

/-- The four-page case, in the registry's certificate format. -/
theorem upper_4_4 : BookRamsey.UpperBound 4 4 18 := diagonal 4 (by decide)

/-! Other diagonal cases where `4k + 2` is the current upper bound. -/
theorem upper_1_1 : BookRamsey.UpperBound 1 1 6 := diagonal 1 (by decide)

theorem upper_2_2 : BookRamsey.UpperBound 2 2 10 := diagonal 2 (by decide)

theorem upper_6_6 : BookRamsey.UpperBound 6 6 26 := diagonal 6 (by decide)

theorem upper_7_7 : BookRamsey.UpperBound 7 7 30 := diagonal 7 (by decide)

theorem upper_9_9 : BookRamsey.UpperBound 9 9 38 := diagonal 9 (by decide)

theorem upper_10_10 : BookRamsey.UpperBound 10 10 42 := diagonal 10 (by decide)

end LeapsInBounds.Proofs.BookRamseyDiagonal
