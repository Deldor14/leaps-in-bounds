module

public import LeapsInBounds.Proofs.ChromaticFive132.Geometry

/-! # Integer verification of barycentric covering data

A simplex certificate gives six sites, six affine weights and an integer
center for an enclosing ball. Three integer identities certify that the
weights sum to one, reproduce the coordinates, and bound the radii.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.ChromaticFive132

abbrev Row := Fin 6 → ℤ
def affine (r : Row) (x : Fin 5 → ℝ) : ℝ :=
  r 0*x 0+r 1*x 1+r 2*x 2+r 3*x 3+r 4*x 4+r 5

def combine (w : Fin 6 → Row) (v : Fin 6 → ℤ) (k : Fin 6) : ℤ := ∑ j,w j k*v j

private theorem combine_eval (w : Fin 6 → Row) (v : Fin 6 → ℤ) (x : Fin 5 → ℝ) :
    ∑ j, affine (w j) x*(v j : ℝ) = affine (combine w v) x := by
  simp [Fin.sum_univ_succ,combine,affine]
  ring

def physical (i : Site) : Site :=
  ![8907*i 0 + 9688*i 1 + 7814*i 2 + 4058*i 3 + 2975*i 4, 12676*i 1 + 11132*i 2 + 4887*i 3 + 5783*i 4, 10564*i 2 + 7342*i 3 + 5008*i 4, 9353*i 3 - 583*i 4, 8964*i 4]

def cubeRow : Fin 5 → Row :=
  ![![-2975, -1874, -2194, 2975, 8907, 0], ![6431, -1544, 6893, 5783, 0, 0], ![-3222, 10564, -5008, 5008, 0, 0], ![9353, 0, 583, -583, 0, 0], ![0, 0, -8964, 8964, 0, 0]]

private theorem physical_coord (i : Site) (k : Fin 5) : center i k = (physical i k : ℝ) := by
  fin_cases k <;> simp [physical,center,basis]

private theorem cube_eval (x : Fin 5 → ℝ) (k : Fin 5) :
    affine (cubeRow k) x = cubePoint (x 0) (x 1) (x 2) (x 3) (x 4) k := by
  fin_cases k <;> simp [affine,cubePoint,cubeRow] <;> ring

def squaredRadius (o s : Site) : ℤ := ∑ k,(o k - physical s k)^2

private def asPoint (o : Site) : E := !₂[(o 0:ℝ),(o 1:ℝ),(o 2:ℝ),(o 3:ℝ),(o 4:ℝ)]

private theorem radius_le (o s : Site) (h : squaredRadius o s ≤ 8800^2) :
    dist (asPoint o) (center s) ≤ 8800 := by
  apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8800)).mp
  rw [dist_sq]
  simp only [physical_coord]
  simp [asPoint]
  simp [squaredRadius,Fin.sum_univ_succ] at h
  norm_cast
  norm_num
  linarith only [h]

theorem checked_simplex (s : Fin 6 → Site) (w : Fin 6 → Row) (o : Site)
    (sum_weights : ∀ k,combine w (fun _ => 1) k = (![0,0,0,0,0,1] : Row) k)
    (coord_weights : ∀ k j,combine w (fun i => physical (s i) k) j = cubeRow k j)
    (radii : ∀ i,squaredRadius o (s i) ≤ 8800^2) (x : Fin 5 → ℝ)
    (h : ∀ j, 0 ≤ affine (w j) x) :
    ∃ i : Site, dist (cubePoint (x 0) (x 1) (x 2) (x 3) (x 4)) (center i) ≤ 8800 := by
  have sum := combine_eval w (fun _ => 1) x
  rw [funext sum_weights] at sum
  obtain ⟨i,hi⟩ := ChromaticLatticeCover.simplex_radius (v := fun j => center (s j))
    (w := fun j => affine (w j) x) (p := cubePoint (x 0) (x 1) (x 2) (x 3) (x 4))
    (o := asPoint o) (R := 8800) h (by simpa [affine] using sum)
    (by
      ext k
      have hk := combine_eval w (fun i => physical (s i) k) x
      rw [funext (coord_weights k),cube_eval] at hk
      simpa [Fin.sum_univ_succ,physical_coord] using hk)
    (fun j => radius_le _ _ (radii j))
  exact ⟨s i,hi⟩

end LeapsInBounds.Proofs.ChromaticFive132
