module

public import LeapsInBounds.Statements.Superpermutation
import LeapsInBounds.Proofs.SuperpermutationRotations
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.SuperpermutationFour

open Finset

/-! Choose a single occurrence of each of the 24 permutations. Consecutive
permutation windows rotate, so five consecutive chosen starts would repeat a
permutation. At length 32 there are only 29 possible starts. The 24 chosen
ones must therefore be six maximal runs of four, with a single gap between
runs. Each transition rotates the first three symbols and fixes the fourth. -/

private abbrev Letter := Fin 4
private def window (w : ℕ → Letter) (i : ℕ) := [w i, w (i+1), w (i+2), w (i+3)]

private theorem overlap : ∀ a b c d e : Letter,
    [a,b,c,d].Nodup → [b,c,d,e].Nodup → e = a := by decide +kernel

private theorem wrap (w : ℕ → Letter) (i : ℕ)
    (h : (window w i).Nodup) (h' : (window w (i+1)).Nodup) : w (i+4) = w i :=
  overlap _ _ _ _ _ h h'

/-- Pick one start for each permutation. Distinct chosen starts read distinct words. -/
private theorem starts (s : List Letter) (hs : Superpermutation.IsSuperpermutation 4 s)
    (hlen : s.length = 32) : ∃ (w : ℕ → Letter) (S : Finset ℕ),
    S ⊆ range 29 ∧ S.card = 24 ∧ (∀ i ∈ S, (window w i).Nodup) ∧
    ∀ i ∈ S, ∀ j ∈ S, window w i = window w j → i = j := by
  classical
  let w (i : ℕ) := s[i]?.getD (0 : Letter)
  have occurs (p : Equiv.Perm Letter) : ∃ i < 29, window w i = List.ofFn p := by
    obtain ⟨a,b,he⟩ := hs p
    have hl := congrArg List.length he
    simp only [List.length_append, List.length_ofFn] at hl
    refine ⟨a.length, by omega, ?_⟩
    have read (j : Fin 4) : w (a.length + j.val) = p j := by
      dsimp [w]; rw [← he, List.append_assoc, List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt)]
      simp only [List.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some]
    change List.ofFn (fun j : Fin 4 => w (a.length + j.val)) = List.ofFn p
    exact congrArg List.ofFn (funext read)
  choose pos hpos hwin using occurs
  have inj : Function.Injective pos := by
    intro p q eq
    exact DFunLike.coe_injective (List.ofFn_injective ((hwin p).symm.trans (eq ▸ hwin q)))
  refine ⟨w,univ.image pos,?_,?_,?_,?_⟩
  · intro i hi; obtain ⟨p,-,rfl⟩ := mem_image.mp hi; exact mem_range.mpr (hpos p)
  · simp [card_image_of_injective _ inj, Fintype.card_perm, Letter, Nat.factorial]
  · intro i hi; obtain ⟨p,-,rfl⟩ := mem_image.mp hi; rw [hwin]; exact List.nodup_ofFn_ofInjective p.injective
  · intro i hi j hj eq
    obtain ⟨p,-,rfl⟩ := mem_image.mp hi
    obtain ⟨q,-,rfl⟩ := mem_image.mp hj
    rw [hwin, hwin] at eq
    exact congrArg pos (DFunLike.coe_injective (List.ofFn_injective eq))

private theorem hole {w : ℕ → Letter} {S : Finset ℕ}
    (valid : ∀ i ∈ S, (window w i).Nodup)
    (unique : ∀ i ∈ S, ∀ j ∈ S, window w i = window w j → i = j)
    (i : ℕ) : ∃ x, i ≤ x ∧ x < i+5 ∧ x ∉ S := by
  by_contra! h
  have all (r : ℕ) (hr : r ≤ 4) := h (i+r) (by omega) (by omega)
  have eq (r : ℕ) (hr : r < 4) : w (i+r+4) = w (i+r) :=
    wrap w (i+r) (valid _ (all _ (by omega))) (valid _ (all (r+1) (by omega)))
  have same : window w (i+4) = window w i := by
    simp only [window, List.cons.injEq, and_true]
    exact ⟨eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide)⟩
  have := unique (i+4) (all 4 (by decide)) i (all 0 (by decide)) same
  omega

/-- The five holes occupy one place between each pair of four consecutive starts. -/
private theorem full_block {S : Finset ℕ} (hsub : S ⊆ range 29) (hcard : S.card = 24)
    (miss : ∀ i : ℕ, ∃ x, i ≤ x ∧ x < i+5 ∧ x ∉ S)
    (k r : ℕ) (hk : k ≤ 5) (hr : r < 4) : 5*k+r ∈ S := by
  classical
  choose f hlo hhi hout using miss
  let left (j : Fin 5) := if j.val < k then 5*j.val else 5*j.val+4
  -- Five disjoint intervals of length five avoid the target block of four.
  let gaps := (univ : Finset (Fin 5)).image (fun j => f (left j))
  have injective : Function.Injective (fun j : Fin 5 => f (left j)) := by
    intro j l he
    have jlo := hlo (left j); have jhi := hhi (left j)
    have llo := hlo (left l); have lhi := hhi (left l)
    apply Fin.ext
    by_cases hj : j.val < k <;> by_cases hl : l.val < k <;>
      simp only [left, hj, hl, ite_true, ite_false] at jlo jhi llo lhi he <;> omega
  have inc : gaps ⊆ range 29 \ S := by
    intro x hx
    obtain ⟨j,-,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨mem_range.mpr ?_, hout _⟩
    have hi := hhi (left j)
    have hj := j.isLt
    by_cases h : j.val < k <;> simp only [left, h, ite_true, ite_false] at hi ⊢ <;> omega
  have same : gaps = range 29 \ S := eq_of_subset_of_card_le inc (by
    rw [card_sdiff_of_subset hsub, card_range, hcard]; simp [gaps, card_image_of_injective _ injective])
  by_contra h
  have mem : 5*k+r ∈ gaps := same ▸ mem_sdiff.mpr ⟨mem_range.mpr (by omega), h⟩
  obtain ⟨j,-,he⟩ := mem_image.mp mem
  have lo := hlo (left j); have hi := hhi (left j)
  by_cases h : j.val < k <;> simp only [left, h, ite_true, ite_false] at lo hi he <;> omega

private def step : List Letter → List Letter
  | [a,b,c,d] => [b,c,a,d]
  | xs => xs

private theorem next_pair : ∀ a b c d x y : Letter,
    [a,b,c,d].Nodup → [b,c,x,y].Nodup → [b,c,x,y] ≠ [b,c,d,a] → x = a ∧ y = d := by decide +kernel

private theorem transition {w : ℕ → Letter} (i : ℕ)
    (valid : ∀ r : ℕ, r < 4 → (window w (i+r)).Nodup)
    (later : (window w (i+5)).Nodup) (new : window w (i+5) ≠ window w (i+1)) :
    window w (i+5) = step (window w i) := by
  have e0 := wrap w i (valid 0 (by decide)) (valid 1 (by decide))
  have e1 := wrap w (i+1) (valid 1 (by decide)) (valid 2 (by decide))
  have e2 := wrap w (i+2) (valid 2 (by decide)) (valid 3 (by decide))
  change w (i+5) = w (i+1) at e1
  change w (i+6) = w (i+2) at e2
  change [w (i+5),w (i+6),w (i+7),w (i+8)].Nodup at later
  change [w (i+5),w (i+6),w (i+7),w (i+8)] ≠ [w (i+1),w (i+2),w (i+3),w (i+4)] at new
  rw [e1,e2] at later; rw [e0,e1,e2] at new
  obtain ⟨e3,e4⟩ := next_pair _ _ _ _ _ _ (valid 0 (by decide)) later new
  change [w (i+5),w (i+6),w (i+7),w (i+8)] = [w (i+1),w (i+2),w i,w (i+3)]
  simp only [e1,e2,e3,e4,Nat.add_zero]

/-- A word of length 32 would revisit its first permutation after three changes of block. -/
public theorem lower_four : Superpermutation.LowerBound 4 33 := by
  intro s hs
  by_contra! h
  have lb := SuperpermutationRotations.lower_4 s hs
  obtain ⟨w,S,sub,card,valid,unique⟩ := starts s hs (by omega)
  have full := full_block sub card (hole valid unique)
  have turn (k : ℕ) (hk : k < 3) : window w (5*(k+1)) = step (window w (5*k)) := by
    have v (r : ℕ) (hr : r < 4) := valid _ (full k r (by omega) hr)
    have h5 := full (k+1) 0 (by omega) (by decide)
    have h1 := full k 1 (by omega) (by decide)
    rw [Nat.add_zero, Nat.mul_succ] at h5 ⊢
    exact transition _ v (valid _ h5) (fun eq => by have := unique _ h5 _ h1 eq; omega)
  have t0 := turn 0 (by decide); have t1 := turn 1 (by decide); have t2 := turn 2 (by decide)
  change window w 5 = step (window w 0) at t0
  change window w 10 = step (window w 5) at t1
  change window w 15 = step (window w 10) at t2
  rw [t1,t0] at t2
  have repeated : window w 15 = window w 0 := t2
  have := unique 15 (full 3 0 (by decide) (by decide)) 0 (full 0 0 (by decide) (by decide)) repeated
  omega

end LeapsInBounds.Proofs.SuperpermutationFour
