module

public import LeapsInBounds.Statements.ChromaticNumberSpace
public import Mathlib.Tactic
public import LeapsInBounds.Proofs.ChromaticLatticeCover

/-! # The integral lattice for a five-dimensional coloring

The lattice is an integer approximation to the basis of Ivanov and
Glushkova, Theorem 3.2. A unimodular change of the parameter coordinates
aligns all 120 simplex classes with a common fundamental cube.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.ChromaticFive132

open scoped InnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 5)
abbrev Site := Fin 5 → ℤ

def basis (a b c d e : ℝ) : E :=
  !₂[8907*a + 9688*b + 7814*c + 4058*d + 2975*e, 12676*b + 11132*c + 4887*d + 5783*e, 10564*c + 7342*d + 5008*e, 9353*d - 583*e, 8964*e]

def center (i : Site) : E := basis (i 0) (i 1) (i 2) (i 3) (i 4)

theorem center_add (i j : Site) : center (i+j) = center i + center j := by
  ext k
  fin_cases k <;> simp [center, basis] <;> ring

def inverse (p : E) : Fin 5 → ℝ :=
  let e := (p 4)/8964
  let d := (p 3 + 583*e)/9353
  let c := (p 2 - 7342*d - 5008*e)/10564
  let b := (p 1 - 11132*c - 4887*d - 5783*e)/12676
  let a := (p 0 - 9688*b - 7814*c - 4058*d - 2975*e)/8907
  ![a, b, c, d, e]

theorem basis_inverse (p : E) :
    basis (inverse p 0) (inverse p 1) (inverse p 2) (inverse p 3) (inverse p 4) = p := by
  ext k
  fin_cases k <;> simp [basis, inverse] <;> ring

theorem inverse_center (i : Site) (k : Fin 5) : inverse (center i) k = i k := by
  fin_cases k <;> simp [inverse, center, basis] <;> ring

theorem nearest (p : E) :
    ∃ s : Site, ∀ t : Site, dist p (center s) ≤ dist p (center t) := by
  let L : Set E := ⋂ k : Fin 5, (fun x : E => inverse x k) ⁻¹' Set.range ((↑) : ℤ → ℝ)
  have hc : IsClosed L := isClosed_iInter fun k =>
    Real.isClosed_range_intCast.preimage (by fin_cases k <;> simp [inverse] <;> fun_prop)
  have mem (s : Site) : center s ∈ L := by
    exact Set.mem_iInter.mpr fun k => ⟨s k,(inverse_center s k).symm⟩
  obtain ⟨v,hv,hd⟩ := hc.exists_infDist_eq_dist ⟨_,mem 0⟩ p
  have coord (k : Fin 5) : ∃ a : ℤ, (a : ℝ) = inverse v k := Set.mem_iInter.mp hv k
  choose s hs using coord
  have he : center s = v := by
    unfold center
    rw [hs, hs, hs, hs, hs, basis_inverse]
  exact ⟨s,fun t => he ▸ hd ▸ Metric.infDist_le_dist_of_mem (mem t)⟩

theorem dist_sq (x y : E) : dist x y ^ 2 =
    (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 + (x 3-y 3)^2 + (x 4-y 4)^2 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]
  rw [Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_succ]
  ring

def cubePoint (a b c d e : ℝ) : E :=
  !₂[-2975*a - 1874*b - 2194*c + 2975*d + 8907*e, 6431*a - 1544*b + 6893*c + 5783*d, -3222*a + 10564*b - 5008*c + 5008*d, 9353*a + 583*c - 583*d, -8964*c + 8964*d]

def cubeSite (i : Site) : Site :=
  ![-(i 0) - (i 2) + (i 4), (i 0) - (i 1) + (i 2), -(i 0) + (i 1), (i 0), -(i 2) + (i 3)]

def cubeCoord (p : E) : Fin 5 → ℝ :=
  ![(inverse p 3), (inverse p 2) + (inverse p 3), (inverse p 1) + (inverse p 2), (inverse p 1) + (inverse p 2) + (inverse p 4), (inverse p 0) + (inverse p 1) + (inverse p 2) + (inverse p 3)]

theorem cube_inverse (p : E) : cubePoint (cubeCoord p 0) (cubeCoord p 1) (cubeCoord p 2) (cubeCoord p 3) (cubeCoord p 4) = p := by
  rw [← basis_inverse p]
  ext j
  fin_cases j <;> simp [cubePoint,cubeCoord,inverse,basis] <;> ring

end LeapsInBounds.Proofs.ChromaticFive132
