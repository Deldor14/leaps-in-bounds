module

public import LeapsInBounds.Statements.LineArrangement
import LeapsInBounds.Proofs.AffineLineFourAll.Cases
import LeapsInBounds.Proofs.AffineLineFourAll.Parallel
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# There are at most nine combinatorial types of four affine lines

Finschi (2001), Table 8.1, lists eight essential affine arrangements on
four lines. The all-parallel arrangement contributes the ninth type.

We adjoin the line at infinity. For an essential arrangement, the signs
of the five homogeneous coordinates are controlled by two equations,
or a rank-two Gale transform. Ordering the five column directions reduces
the proof to eight finite sign systems, with the line at infinity marked.
Zero columns, parallel lines and concurrent lines are included.
-/

namespace LeapsInBounds.Proofs.AffineLineFourAll

open LineArrangement

private noncomputable def models : Fin 9 → Set S4 :=
  Fin.snoc (fun k => patterns (representatives k)) parallelPatterns

private theorem essential_types {A : Arrangement 4} (c : Code) (d : Dense c)
    (r : Rich c) (t : Two c) (h : Rel (patterns c) A.covectors) :
    ∃ k : Fin 8, Rel (patterns (representatives k)) A.covectors := by
  let σ := Tuple.sort fun i : Fin 4 => c i.castSucc
  let π := extend σ
  let q := c ∘ π
  have monotone : Monotone (fun i : Fin 4 => q i.castSucc) := by
    simpa [q,π,Function.comp_def] using Tuple.monotone_sort (fun i : Fin 4 => c i.castSucc)
  have dense : Dense q := by
    intro i k hi hk
    obtain ⟨j,hj⟩ := d (π i) k hi hk
    exact ⟨π.symm j,by simpa [q] using hj⟩
  have rich : Rich q := by
    intro i j ij
    obtain ⟨s,hs,hi,hj⟩ := r (π i) (π j) (π.injective.ne ij)
    exact ⟨s ∘ π,(admits_comp _ _ _).mpr hs,hi,hj⟩
  have two : Two q := by
    obtain ⟨i,j,hi,hj,hh⟩ := t
    exact ⟨π.symm i,π.symm j,by simpa [q] using hi,by simpa [q] using hj,
      by simpa [q] using hh⟩
  obtain ⟨k,hk⟩ := classify_sorted q monotone dense rich two
  exact ⟨k,(hk.trans (patterns_relabel σ c).symm).trans h⟩

private theorem classify (A : Arrangement 4) : ∃ k, Rel (models k) A.covectors := by
  classical
  by_cases par : ∀ i,det (A.line 0) (A.line i)=0
  · exact ⟨Fin.last 8,by change Rel parallelPatterns A.covectors; exact parallel_model A par⟩
  push Not at par
  obtain ⟨j,hj⟩ := par
  have j0 : j ≠ 0 := by intro e; subst j; simp [det] at hj
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 j
  let B : Arrangement 4 := {
    line := A.line ∘ σ
    distinct := fun i j h => A.distinct _ _ (σ.injective.ne h) }
  have hB : det (B.line 0) (B.line 1) ≠ 0 := by
    simpa [B,σ,Equiv.swap_apply_of_ne_of_ne (show (0:Fin 4)≠1 by decide) j0.symm] using hj
  have rel : Rel A.covectors B.covectors := by
    refine ⟨σ,fun _ => 1,by simp,Set.ext fun s => ?_⟩
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨fun i => (A.line i).side p,⟨p,rfl⟩,funext fun i => by simp [twist,B]⟩
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,funext fun i => by simp [twist,B]⟩
  obtain ⟨c,dc,rc,tc,hs⟩ := essential_model B hB
  obtain ⟨k,hk⟩ := essential_types c dc rc tc hs
  exact ⟨k.castSucc,by simpa [models] using hk.trans rel.symm⟩

public theorem upper : UpperBound 4 9 := by
  classical
  intro A _
  choose k h using fun i => classify (A i)
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by decide)
  exact ⟨i,j,hn,(h i).symm.trans (he.symm ▸ h j)⟩

end LeapsInBounds.Proofs.AffineLineFourAll
