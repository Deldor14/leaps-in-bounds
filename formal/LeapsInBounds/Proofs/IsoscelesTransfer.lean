/-
Copyright 2025 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import LeapsInBounds.Statements.IsoscelesSet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card

/-! The set predicates are from Eonwoo Yoo's adaptations of the Formal Conjectures
definitions, distributed under Apache-2.0. Modifications for Leaps in Bounds:
share the predicates across certificates and add the finite-set transfer below.
See `IsoscelesPlane/LICENSE` for the license text. -/

@[expose] public section

namespace Set

/-- The ternary relation `r` holds triplewise on the set `s` if `r x y z` for all *distinct*
`x y z ∈ s`. -/
protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

def IsIsosceles {α : Type*} [Dist α] (p q r : α) : Prop :=
  dist p q = dist q r ∨ dist q r = dist r p ∨ dist r p = dist p q

nonrec def Set.IsIsosceles {α : Type} [Dist α] (A : Set α) :=
  Nonempty A ∧ A.Triplewise (IsIsosceles · · ·)

namespace LeapsInBounds.Proofs.IsoscelesPlane

/-- Transfer a set-based cardinality bound to the registry finite-set statement. -/
public theorem of_set_bound {d N : ℕ}
    (upper : ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, A.IsIsosceles → A.ncard ≤ N) :
    IsoscelesSet.UpperBound d N := by
  intro s hs
  rcases s.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [h]
  have hset : (s : Set (EuclideanSpace ℝ (Fin d))).IsIsosceles := by
    refine ⟨⟨⟨p,hp⟩⟩, ?_⟩
    intro x hx y hy z hz hxy hyz hxz
    rcases hs x hx y hy z hz hxy hxz hyz with h | h | h
    · exact Or.inr (Or.inr ((dist_comm z x).trans h.symm))
    · exact Or.inl ((dist_comm x y).trans h)
    · exact Or.inr (Or.inl ((dist_comm y z).trans h.symm))
  simpa only [Set.ncard_coe_finset] using upper hset

end LeapsInBounds.Proofs.IsoscelesPlane
