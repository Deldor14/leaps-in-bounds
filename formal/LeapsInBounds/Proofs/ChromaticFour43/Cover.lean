module

public import LeapsInBounds.Proofs.ChromaticFour43.Geometry

/-! # The 24 lattice simplices in the fundamental cube

The integer center listed for each simplex is within 8160 of each of
its five vertices. The branches of `cube_cover` test the affine facets,
and each simplex uses its exact barycentric coordinates.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.ChromaticFour43

private theorem simplex0 (a b c d : ℝ)
    (h0 : 0 ≤ a - b - d + 1) (h1 : 0 ≤ -a - c + d) (h2 : 0 ≤ c) (h3 : 0 ≤ -a + b) (h4 : 0 ≤ a) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 1, 0, 1]]
  let w : Fin 5 → ℝ := ![a - b - d + 1, -a - c + d, c, -a + b, a]
  let o : E := !₂[-643, 5402, -1143, 5912]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex1 (a b c d : ℝ)
    (h0 : 0 ≤ -d + 1) (h1 : 0 ≤ -a - c + d) (h2 : 0 ≤ c) (h3 : 0 ≤ a - b) (h4 : 0 ≤ b) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 0, 0, 1], ![1, 1, 0, 1]]
  let w : Fin 5 → ℝ := ![-d + 1, -a - c + d, c, a - b, b]
  let o : E := !₂[618, 4674, -1368, 6463]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex2 (a b c d : ℝ)
    (h0 : 0 ≤ -b - d + 1) (h1 : 0 ≤ d) (h2 : 0 ≤ -a - c + 1) (h3 : 0 ≤ b + c - 1) (h4 : 0 ≤ a) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 0], ![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 1, 0], ![1, 1, 0, 0]]
  let w : Fin 5 → ℝ := ![-b - d + 1, d, -a - c + 1, b + c - 1, a]
  let o : E := !₂[0, 6517, 5692, 2128]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex3 (a b c d : ℝ)
    (h0 : 0 ≤ a - b + c - d) (h1 : 0 ≤ -a - c + d + 1) (h2 : 0 ≤ -a + b) (h3 : 0 ≤ -c + 1) (h4 : 0 ≤ a + c - 1) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 0], ![0, 0, 1, 1], ![0, 1, 1, 0], ![1, 1, 0, 0], ![1, 1, 1, 1]]
  let w : Fin 5 → ℝ := ![a - b + c - d, -a - c + d + 1, -a + b, -c + 1, a + c - 1]
  let o : E := !₂[3095, 8304, 6915, 3865]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex4 (a b c d : ℝ)
    (h0 : 0 ≤ c - d) (h1 : 0 ≤ -a - c + d + 1) (h2 : 0 ≤ a - b) (h3 : 0 ≤ -c + 1) (h4 : 0 ≤ b + c - 1) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 0], ![0, 0, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 1, 1]]
  let w : Fin 5 → ℝ := ![c - d, -a - c + d + 1, a - b, -c + 1, b + c - 1]
  let o : E := !₂[4356, 7576, 6691, 4416]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex5 (a b c d : ℝ)
    (h0 : 0 ≤ -b - c + 1) (h1 : 0 ≤ c - d) (h2 : 0 ≤ d) (h3 : 0 ≤ -a + b) (h4 : 0 ≤ a) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 1, 0, 0]]
  let w : Fin 5 → ℝ := ![-b - c + 1, c - d, d, -a + b, a]
  let o : E := !₂[0, 5773, 5323, 2047]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex6 (a b c d : ℝ)
    (h0 : 0 ≤ -b - c + 1) (h1 : 0 ≤ c - d) (h2 : 0 ≤ -a + b + d) (h3 : 0 ≤ a - b) (h4 : 0 ≤ b) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 0]]
  let w : Fin 5 → ℝ := ![-b - c + 1, c - d, -a + b + d, a - b, b]
  let o : E := !₂[4356, 3258, 4549, 3946]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex7 (a b c d : ℝ)
    (h0 : 0 ≤ -b - c + 1) (h1 : 0 ≤ c) (h2 : 0 ≤ -d + 1) (h3 : 0 ≤ -a + b + d - 1) (h4 : 0 ≤ a) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 0, 1], ![1, 1, 0, 1]]
  let w : Fin 5 → ℝ := ![-b - c + 1, c, -d + 1, -a + b + d - 1, a]
  let o : E := !₂[-4382, 7560, -479, 8002]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex8 (a b c d : ℝ)
    (h0 : 0 ≤ -a - c + d + 1) (h1 : 0 ≤ c - d) (h2 : 0 ≤ a - b - d) (h3 : 0 ≤ d) (h4 : 0 ≤ b) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 1, 1], ![1, 1, 0, 0]]
  let w : Fin 5 → ℝ := ![-a - c + d + 1, c - d, a - b - d, d, b]
  let o : E := !₂[5000, 2887, 4434, 3586]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex9 (a b c d : ℝ)
    (h0 : 0 ≤ -b - c + 1) (h1 : 0 ≤ c) (h2 : 0 ≤ -a + b) (h3 : 0 ≤ a + c - d) (h4 : 0 ≤ -c + d) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 1]]
  let w : Fin 5 → ℝ := ![-b - c + 1, c, -a + b, a + c - d, -c + d]
  let o : E := !₂[0, 5773, -889, 5633]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex10 (a b c d : ℝ)
    (h0 : 0 ≤ -b - d + 1) (h1 : 0 ≤ -a + b + d) (h2 : 0 ≤ -c + d) (h3 : 0 ≤ a - b + c - d) (h4 : 0 ≤ b) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 0, 0], ![0, 0, 1, 1], ![1, 0, 0, 1], ![1, 0, 1, 1], ![1, 1, 0, 0]]
  let w : Fin 5 → ℝ := ![-b - d + 1, -a + b + d, -c + d, a - b + c - d, b]
  let o : E := !₂[4356, 3258, 1003, 5993]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex11 (a b c d : ℝ)
    (h0 : 0 ≤ -a - c + 1) (h1 : 0 ≤ c) (h2 : 0 ≤ a - b) (h3 : 0 ≤ a + c - d) (h4 : 0 ≤ -a + b - c + d) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 0, 0], ![0, 0, 1, 1], ![1, 0, 0, 1], ![1, 1, 0, 0], ![1, 1, 0, 1]]
  let w : Fin 5 → ℝ := ![-a - c + 1, c, a - b, a + c - d, -a + b - c + d]
  let o : E := !₂[1261, 5045, -1113, 6184]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex12 (a b c d : ℝ)
    (h0 : 0 ≤ -b + 1) (h1 : 0 ≤ -d + 1) (h2 : 0 ≤ -a - c + d) (h3 : 0 ≤ b + c - 1) (h4 : 0 ≤ a) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 0, 1], ![0, 1, 1, 1], ![1, 1, 0, 1]]
  let w : Fin 5 → ℝ := ![-b + 1, -d + 1, -a - c + d, b + c - 1, a]
  let o : E := !₂[-4382, 8304, -110, 8083]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex13 (a b c d : ℝ)
    (h0 : 0 ≤ -b + 1) (h1 : 0 ≤ -c + 1) (h2 : 0 ≤ c - d) (h3 : 0 ≤ -a + b + d - 1) (h4 : 0 ≤ a) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 1, 1], ![1, 1, 1, 1]]
  let w : Fin 5 → ℝ := ![-b + 1, -c + 1, c - d, -a + b + d - 1, a]
  let o : E := !₂[-644, 10462, 4913, 4416]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex14 (a b c d : ℝ)
    (h0 : 0 ≤ -b + 1) (h1 : 0 ≤ -a + b - c + d) (h2 : 0 ≤ c - d) (h3 : 0 ≤ a - b - d + 1) (h4 : 0 ≤ b + d - 1) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 1, 0], ![1, 1, 0, 0], ![1, 1, 1, 1]]
  let w : Fin 5 → ℝ := ![-b + 1, -a + b - c + d, c - d, a - b - d + 1, b + d - 1]
  let o : E := !₂[0, 10091, 4799, 4056]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex15 (a b c d : ℝ)
    (h0 : 0 ≤ -b + 1) (h1 : 0 ≤ -d + 1) (h2 : 0 ≤ -a + b + d - 1) (h3 : 0 ≤ -c + d) (h4 : 0 ≤ a + c - d) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 1]]
  let w : Fin 5 → ℝ := ![-b + 1, -d + 1, -a + b + d - 1, -c + d, a + c - d]
  let o : E := !₂[-644, 10462, 1368, 6463]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex16 (a b c d : ℝ)
    (h0 : 0 ≤ -b + 1) (h1 : 0 ≤ -a + b) (h2 : 0 ≤ a - b - d + 1) (h3 : 0 ≤ -c + d) (h4 : 0 ≤ b + c - 1) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 1], ![1, 1, 1, 1]]
  let w : Fin 5 → ℝ := ![-b + 1, -a + b, a - b - d + 1, -c + d, b + c - 1]
  let o : E := !₂[0, 10091, 1253, 6103]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex17 (a b c d : ℝ)
    (h0 : 0 ≤ -b + 1) (h1 : 0 ≤ -a + b) (h2 : 0 ≤ -c + 1) (h3 : 0 ≤ a + c - d - 1) (h4 : 0 ≤ d) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 0], ![0, 1, 1, 0], ![1, 1, 0, 0], ![1, 1, 1, 0], ![1, 1, 1, 1]]
  let w : Fin 5 → ℝ := ![-b + 1, -a + b, -c + 1, a + c - d - 1, d]
  let o : E := !₂[3738, 8675, 7170, 3586]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex18 (a b c d : ℝ)
    (h0 : 0 ≤ -a + 1) (h1 : 0 ≤ -b - c + 1) (h2 : 0 ≤ a + c - d - 1) (h3 : 0 ≤ d) (h4 : 0 ≤ b) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 1, 0], ![1, 0, 1, 1], ![1, 1, 0, 0]]
  let w : Fin 5 → ℝ := ![-a + 1, -b - c + 1, a + c - d - 1, d, b]
  let o : E := !₂[8738, 5045, 5912, 1966]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex19 (a b c d : ℝ)
    (h0 : 0 ≤ -a + 1) (h1 : 0 ≤ -b - c + 1) (h2 : 0 ≤ a + c - 1) (h3 : 0 ≤ -d + 1) (h4 : 0 ≤ b + d - 1) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 1], ![1, 0, 0, 1], ![1, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 1]]
  let w : Fin 5 → ℝ := ![-a + 1, -b - c + 1, a + c - 1, -d + 1, b + d - 1]
  let o : E := !₂[4356, 6832, 110, 7921]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex20 (a b c d : ℝ)
    (h0 : 0 ≤ -a + 1) (h1 : 0 ≤ a - b - d) (h2 : 0 ≤ -c + d) (h3 : 0 ≤ c) (h4 : 0 ≤ b) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 1], ![1, 0, 1, 1], ![1, 1, 0, 0]]
  let w : Fin 5 → ℝ := ![-a + 1, a - b - d, -c + d, c, b]
  let o : E := !₂[5000, 2887, 889, 5633]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex21 (a b c d : ℝ)
    (h0 : 0 ≤ -a + 1) (h1 : 0 ≤ a - b - d) (h2 : 0 ≤ d) (h3 : 0 ≤ -c + 1) (h4 : 0 ≤ b + c - 1) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 0], ![1, 0, 1, 0], ![1, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 1, 0]]
  let w : Fin 5 → ℝ := ![-a + 1, a - b - d, d, -c + 1, b + c - 1]
  let o : E := !₂[8738, 5789, 6281, 2047]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex22 (a b c d : ℝ)
    (h0 : 0 ≤ -a + 1) (h1 : 0 ≤ a - b) (h2 : 0 ≤ -d + 1) (h3 : 0 ≤ -c + d) (h4 : 0 ≤ b + c - 1) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 1], ![1, 1, 1, 1]]
  let w : Fin 5 → ℝ := ![-a + 1, a - b, -d + 1, -c + d, b + c - 1]
  let o : E := !₂[4356, 7576, 479, 8002]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

private theorem simplex23 (a b c d : ℝ)
    (h0 : 0 ≤ -a + 1) (h1 : 0 ≤ a - b) (h2 : 0 ≤ -c + 1) (h3 : 0 ≤ a + c - d - 1) (h4 : 0 ≤ -a + b + d) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  let s : Fin 5 → Site := ![![0, 0, 1, 0], ![1, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 1, 0], ![1, 1, 1, 1]]
  let w : Fin 5 → ℝ := ![-a + 1, a - b, -c + 1, a + c - d - 1, -a + b + d]
  let o : E := !₂[4999, 7947, 6945, 4137]
  obtain ⟨i,hi⟩ := simplex_radius (v := fun j => center (s j)) (w := w)
    (p := basis a b c d) (o := o) (R := 8160)
    (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4)
    (by simp [w,Fin.sum_univ_succ]; ring)
    (by ext k; fin_cases k <;> simp [Fin.sum_univ_succ,w,s,center,basis] <;> ring)
    (by intro j; apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 8160)).mp
        rw [dist_sq]; fin_cases j <;> norm_num [o,s,center,basis])
  exact ⟨s i,hi⟩

theorem cube_cover (a b c d : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    ∃ i : Site, dist (basis a b c d) (center i) ≤ 8160 := by
  rcases le_total 0 (a - b + c - d) with h6 | h6
  · rcases le_total 0 (b + c - 1) with h2 | h2
    · rcases le_total 0 (b + d - 1) with h1 | h1
      · rcases le_total 0 (c - d) with h0 | h0
        · rcases le_total 0 (a - b) with h5 | h5
          · rcases le_total 0 (a + c - d - 1) with h7 | h7
            · apply simplex23 <;> linarith
            · apply simplex4 <;> linarith
          · rcases le_total 0 (a + c - d - 1) with h7 | h7
            · apply simplex17 <;> linarith
            · apply simplex3 <;> linarith
        · apply simplex22 <;> linarith
      · rcases le_total 0 (a - b) with h5 | h5
        · rcases le_total 0 (a - b - d) with h3 | h3
          · apply simplex21 <;> linarith
          · rcases le_total 0 (a + c - d - 1) with h7 | h7
            · apply simplex23 <;> linarith
            · apply simplex4 <;> linarith
        · rcases le_total 0 (a + c - d - 1) with h7 | h7
          · apply simplex17 <;> linarith
          · rcases le_total 0 (a + c - 1) with h9 | h9
            · apply simplex3 <;> linarith
            · apply simplex2 <;> linarith
    · rcases le_total 0 (c - d) with h0 | h0
      · rcases le_total 0 (a - b - d) with h3 | h3
        · rcases le_total 0 (a + c - d - 1) with h7 | h7
          · apply simplex18 <;> linarith
          · apply simplex8 <;> linarith
        · rcases le_total 0 (a - b) with h5 | h5
          · apply simplex6 <;> linarith
          · apply simplex5 <;> linarith
      · rcases le_total 0 (b + d - 1) with h1 | h1
        · apply simplex19 <;> linarith
        · rcases le_total 0 (a - b - d) with h3 | h3
          · apply simplex20 <;> linarith
          · apply simplex10 <;> linarith
  · rcases le_total 0 (b + c - 1) with h2 | h2
    · rcases le_total 0 (c - d) with h0 | h0
      · rcases le_total 0 (b + d - 1) with h1 | h1
        · rcases le_total 0 (a - b - d + 1) with h4 | h4
          · apply simplex14 <;> linarith
          · apply simplex13 <;> linarith
        · apply simplex2 <;> linarith
      · rcases le_total 0 (a - b - d + 1) with h4 | h4
        · rcases le_total 0 (a - b) with h5 | h5
          · apply simplex22 <;> linarith
          · apply simplex16 <;> linarith
        · rcases le_total 0 (a + c - d) with h8 | h8
          · apply simplex15 <;> linarith
          · apply simplex12 <;> linarith
    · rcases le_total 0 (b + d - 1) with h1 | h1
      · rcases le_total 0 (a - b) with h5 | h5
        · rcases le_total 0 (a + c - d) with h8 | h8
          · rcases le_total 0 (a + c - 1) with h9 | h9
            · apply simplex19 <;> linarith
            · apply simplex11 <;> linarith
          · apply simplex1 <;> linarith
        · rcases le_total 0 (a - b - d + 1) with h4 | h4
          · rcases le_total 0 (a + c - d) with h8 | h8
            · apply simplex9 <;> linarith
            · apply simplex0 <;> linarith
          · apply simplex7 <;> linarith
      · rcases le_total 0 (c - d) with h0 | h0
        · apply simplex5 <;> linarith
        · rcases le_total 0 (a - b) with h5 | h5
          · rcases le_total 0 (a + c - d) with h8 | h8
            · apply simplex11 <;> linarith
            · apply simplex1 <;> linarith
          · rcases le_total 0 (a + c - d) with h8 | h8
            · apply simplex9 <;> linarith
            · apply simplex0 <;> linarith

theorem covering (p : E) : ∃ i : Site, dist p (center i) ≤ 8160 := by
  let k : Site := fun j => ⌊inverse p j⌋
  let x (j : Fin 4) := inverse p j - (k j : ℝ)
  have lo (j) : 0 ≤ x j := sub_nonneg.mpr (Int.floor_le _)
  have hi (j) : x j ≤ 1 := by
    exact (Int.fract_lt_one (inverse p j)).le
  obtain ⟨i,h⟩ := cube_cover (x 0) (x 1) (x 2) (x 3)
    (lo _) (hi _) (lo _) (hi _) (lo _) (hi _) (lo _) (hi _)
  have shift : basis (x 0) (x 1) (x 2) (x 3) + center k = p := by
    calc
      _ = basis (inverse p 0) (inverse p 1) (inverse p 2) (inverse p 3) := by
        ext j
        fin_cases j <;> simp [x,center,basis] <;> ring
      _ = p := basis_inverse p
  refine ⟨i+k,?_⟩
  rw [center_add,← shift,dist_add_right]
  exact h

end LeapsInBounds.Proofs.ChromaticFour43
