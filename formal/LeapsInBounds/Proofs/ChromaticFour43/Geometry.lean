module

public import LeapsInBounds.Statements.ChromaticNumberSpace
public import Mathlib.Tactic
public import LeapsInBounds.Proofs.ChromaticLatticeCover

/-!
# An integral lattice for a 43-coloring

We round a Cholesky basis of the four-dimensional form of Ivanov and
Glushkova, arXiv:2609.20436, Theorem 3.1. All lengths below refer to
the resulting integral lattice. The forbidden distance is 16340.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.ChromaticFour43

open scoped InnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev Site := Fin 4 → ℤ

def basis (a b c d : ℝ) : E :=
  !₂[10000*a - 5000*b + 3738*c - 4382*d, 8660*b + 2902*c + 1787*d,
    11604*c - 5802*d, 10049*d]

def center (i : Site) : E := basis (i 0) (i 1) (i 2) (i 3)

theorem center_add (i j : Site) : center (i+j) = center i + center j := by
  ext k
  fin_cases k <;> simp [center, basis] <;> ring

def inverse (p : E) : Fin 4 → ℝ :=
  let d := p 3 / 10049
  let c := (p 2 + 5802*d)/11604
  let b := (p 1 - 2902*c - 1787*d)/8660
  ![(p 0+5000*b-3738*c+4382*d)/10000,b,c,d]

theorem basis_inverse (p : E) :
    basis (inverse p 0) (inverse p 1) (inverse p 2) (inverse p 3) = p := by
  ext k
  fin_cases k <;> simp [basis, inverse] <;> ring

theorem inverse_center (i : Site) (k : Fin 4) : inverse (center i) k = i k := by
  fin_cases k <;> simp [inverse, center, basis] <;> ring

theorem nearest (p : E) :
    ∃ s : Site, ∀ t : Site, dist p (center s) ≤ dist p (center t) := by
  let L : Set E := ⋂ k : Fin 4, (fun x : E => inverse x k) ⁻¹' Set.range ((↑) : ℤ → ℝ)
  have hc : IsClosed L := isClosed_iInter fun k =>
    Real.isClosed_range_intCast.preimage (by fin_cases k <;> simp [inverse] <;> fun_prop)
  have mem (s : Site) : center s ∈ L := by
    exact Set.mem_iInter.mpr fun k => ⟨s k,(inverse_center s k).symm⟩
  obtain ⟨v,hv,hd⟩ := hc.exists_infDist_eq_dist ⟨_,mem 0⟩ p
  have coord (k : Fin 4) : ∃ a : ℤ, (a : ℝ) = inverse v k := Set.mem_iInter.mp hv k
  choose s hs using coord
  have he : center s = v := by
    unfold center
    rw [hs, hs, hs, hs, basis_inverse]
  exact ⟨s,fun t => he ▸ hd ▸ Metric.infDist_le_dist_of_mem (mem t)⟩

theorem dist_sq (x y : E) : dist x y ^ 2 =
    (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 + (x 3-y 3)^2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
  simp only [Real.dist_eq, sq_abs]
  rw [Real.sq_sqrt (by positivity)]

export ChromaticLatticeCover (simplex_radius)

end LeapsInBounds.Proofs.ChromaticFour43
