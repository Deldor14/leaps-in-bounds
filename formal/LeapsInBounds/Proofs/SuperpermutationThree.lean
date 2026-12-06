module

public import LeapsInBounds.Proofs.SuperpermutationCounting
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-!
# The minimum superpermutation length on three symbols

The registry credits Ashlock and Tillotson (1993) with the value nine.
At length eight, the six permutations must occupy the six possible windows.
Adjacent permutation windows force the letter three places later to repeat,
so the windows starting at zero and three coincide.
-/

namespace LeapsInBounds.Proofs.SuperpermutationThree

private def window (s : List (Fin 3)) (i : Fin 6) : List (Fin 3) := (s.drop i.val).take 3

/-- At the counting bound, the six starting positions are in bijection with the permutations. -/
private theorem window_properties (s : List (Fin 3)) (hlen : s.length = 8)
    (hs : Superpermutation.IsSuperpermutation 3 s) :
    (∀ i, (window s i).Nodup) ∧ Function.Injective (window s) := by
  classical
  have occurs (p : Equiv.Perm (Fin 3)) : ∃ i : Fin 6, window s i = List.ofFn p := by
    obtain ⟨before, after, he⟩ := hs p
    have length_eq := congrArg List.length he
    simp only [List.length_append, List.length_ofFn] at length_eq
    refine ⟨⟨before.length, by omega⟩, ?_⟩
    change (s.drop before.length).take 3 = List.ofFn p
    rw [← he, List.append_assoc, List.drop_left, List.take_left' (by simp)]
  choose start at_start using occurs
  have start_inj : Function.Injective start := by
    intro p q eq
    exact DFunLike.coe_injective (List.ofFn_injective
      ((at_start p).symm.trans ((congrArg (window s) eq).trans (at_start q))))
  have cover : Function.Surjective start := by
    apply ((Fintype.bijective_iff_injective_and_card start).2 ⟨start_inj, ?_⟩).surjective
    simp [Fintype.card_perm, Nat.factorial]
  constructor
  · intro i
    obtain ⟨p, rfl⟩ := cover i
    rw [at_start]
    exact List.nodup_ofFn_ofInjective p.injective
  · intro i j
    obtain ⟨p, rfl⟩ := cover i
    obtain ⟨q, rfl⟩ := cover j
    rw [at_start, at_start]
    intro h
    exact congrArg start (DFunLike.coe_injective (List.ofFn_injective h))

/-- The two middle symbols determine the missing symbol of both triples. -/
private theorem overlap (a b c d : Fin 3) (h : [a, b, c].Nodup) (h' : [b, c, d].Nodup) :
    a = d := by
  simp at h h'
  omega

public theorem lower : Superpermutation.LowerBound 3 9 := by
  intro s hs
  have bound := SuperpermutationCounting.lower_3 s hs
  by_contra! h
  have length_eight : s.length = 8 := by omega
  have represent {n : ℕ} (hn : s.length = n) : ∃ f : Fin n → Fin 3, List.ofFn f = s := by
    subst n
    exact ⟨s.get, List.ofFn_get _⟩
  obtain ⟨f, rfl⟩ := represent length_eight
  obtain ⟨valid, distinct⟩ := window_properties _ length_eight hs
  have e0 := overlap (f 0) (f 1) (f 2) (f 3) (valid 0) (valid 1)
  have e1 := overlap (f 1) (f 2) (f 3) (f 4) (valid 1) (valid 2)
  have e2 := overlap (f 2) (f 3) (f 4) (f 5) (valid 2) (valid 3)
  apply (by decide : (0 : Fin 6) ≠ 3)
  apply distinct
  change [f 0, f 1, f 2] = [f 3, f 4, f 5]
  rw [e0, e1, e2]

end LeapsInBounds.Proofs.SuperpermutationThree
