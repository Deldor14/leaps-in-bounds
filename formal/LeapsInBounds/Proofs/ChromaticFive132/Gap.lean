module

public import LeapsInBounds.Proofs.ChromaticFive132.Geometry

/-! # Separation of the short same-color translates

The congruence and the length bound leave 38 nonzero lattice differences.
For each one a positive combination of Voronoi facet inequalities gives
a separating normal. All coordinates, lengths and comparisons are exact.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.ChromaticFive132

open scoped InnerProductSpace

def dot (p q : E) : ℝ := p 0*q 0 + p 1*q 1 + p 2*q 2 + p 3*q 3 + p 4*q 4

theorem dot_inner (p q : E) : dot p q = ⟪p,q⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Fin.sum_univ_succ]
  simp [dot,mul_comm]
  ring

def Slabs (i : Site) (delta : E) : Prop :=
  ∀ u : Site, dot (center i - delta) (center u) ≤ dot (center u) (center u)

private theorem separate {delta : E} (n : E) (hd : ‖delta‖ = 17655)
    (M : ℝ) (hm : 0 ≤ M) (hn : dot n n ≤ M^2)
    (h : 17655*M < dot delta n) : False := by
  rw [dot_inner, real_inner_self_eq_norm_sq] at hn
  have hn' := (sq_le_sq₀ (norm_nonneg n) hm).mp hn
  rw [dot_inner] at h
  have hc := real_inner_le_norm delta n
  rw [hd] at hc
  linarith

private theorem separate0 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-3, 0, 0, 0, 0] delta) : False := by
  let n : E := !₂[-8907, 0, 0, 0, 0]
  apply separate n hd 8908 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 0, 0, 0, 0]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

private theorem separate1 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-3, 0, 3, -2, -1] delta) : False := by
  let n : E := !₂[-5151, 6245, 3222, -9353, 0]
  apply separate n hd 12783 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 0, 1, -1, 0]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

private theorem separate2 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-3, 1, 1, 1, -3] delta) : False := by
  let n : E := !₂[-4068, 5349, 5556, 583, -8964]
  apply separate n hd 12519 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 0, 1, 0, -1]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

private theorem separate3 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-3, 2, -1, -1, 2] delta) : False := by
  let n : E := !₂[-1287503, 2162735, -1218234, -641459, 2241000]
  apply separate n hd 3640431 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 0, 1, -1, 0]
  have h1 := h ![-1, 1, -1, 0, 1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate4 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-3, 3, -3, 2, 0] delta) : False := by
  let n : E := !₂[-883353, 1349504, -1077524, 1870600, 0]
  apply separate n hd 2694750 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 1, -1, 1, 0]
  have h1 := h ![-1, 1, -1, 0, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate5 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-3, 3, 0, 0, -1] delta) : False := by
  let n : E := !₂[781, 12676, 0, 0, 0]
  apply separate n hd 12701 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 1, 0, 0, 0]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

private theorem separate6 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-2, -1, 1, 0, 2] delta) : False := by
  let n : E := !₂[-1304462, 1059328, 1667132, -116600, 1792800]
  apply separate n hd 2971676 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, -1, 1, 0, 0]
  have h1 := h ![-1, 0, 0, 0, 1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate7 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-2, 0, -1, 3, 0] delta) : False := by
  let n : E := !₂[-1426342, 865785, 1651846, 2871371, 0]
  apply separate n hd 3709098 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, -1, 1, 0]
  have h1 := h ![-1, 0, 0, 1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate8 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-2, 0, 2, 1, -1] delta) : False := by
  let n : E := !₂[-1621736, 19025429, 20792738, 8392755, -8964000]
  apply separate n hd 30785168 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 0, 1, 0, -1]
  have h1 := h ![0, 0, 0, 1, 0]
  have h2 := h ![-1, 0, 1, 0, 0]
  norm_num [dot,center,basis,n] at h0 h1 h2 ⊢
  linarith only [h0, h1, h2]

private theorem separate9 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-2, 2, -2, 2, 2] delta) : False := by
  let n : E := !₂[0, 12214, 1786, 8770, 8964]
  apply separate n hd 17597 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 0, 0, 1]
  have h1 := h ![-1, 1, -1, 1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate10 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-1, 0, 1, -3, 0] delta) : False := by
  let n : E := !₂[-1287503, -890765, -1664734, -2833959, 0]
  apply separate n hd 3640576 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 0, 1, -1, 0]
  have h1 := h ![0, 0, 0, -1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate11 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-1, 1, -1, 0, -2] delta) : False := by
  let n : E := !₂[-883353, -1093296, -1434724, 116600, -1792800]
  apply separate n hd 2694767 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 0, 0, -1]
  have h1 := h ![-1, 1, -1, 0, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate12 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-1, 1, 2, -2, -3] delta) : False := by
  let n : E := !₂[781, 462, -1786, -8770, -8964]
  apply separate n hd 12700 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 1, -1, -1]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

private theorem separate13 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![-1, 3, -2, -1, 0] delta) : False := by
  let n : E := !₂[1874, 1544, -10564, 0, 0]
  apply separate n hd 10840 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 1, -1, 0, 0]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

private theorem separate14 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![0, -3, 3, -2, 0] delta) : False := by
  let n : E := !₂[-1304462, -1383472, 1309932, -1870600, 0]
  apply separate n hd 2971647 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, -1, 1, 0, 0]
  have h1 := h ![0, -1, 1, -1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate15 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![0, -2, 1, 1, -2] delta) : False := by
  let n : E := !₂[-1426342, -2187715, 1205346, 678871, -2241000]
  apply separate n hd 3708956 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, -1, 1, 0]
  have h1 := h ![0, -1, 1, 0, -1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate16 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![0, -2, 4, -1, -3] delta) : False := by
  let n : E := !₂[-1621736, -1701729, 17761896, -6489935, -24175908]
  apply separate n hd 30783188 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 0, 1, 0, -1]
  have h1 := h ![1, -1, 1, 0, -1]
  have h2 := h ![0, -1, 2, -1, -1]
  norm_num [dot,center,basis,n] at h0 h1 h2 ⊢
  linarith only [h0, h1, h2]

private theorem separate17 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![0, -1, -1, -1, 3] delta) : False := by
  let n : E := !₂[-2567871, -2551748, -3097758, -1652732, 5710068]
  apply separate n hd 7618260 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, -1, 0, 1]
  have h1 := h ![0, 0, 0, -1, 1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate18 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![0, 0, -3, 2, 1] delta) : False := by
  let n : E := !₂[-2376417, -3673447, -2183268, 4616451, 923292]
  apply separate n hd 6787660 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, -1, 1, 0]
  have h1 := h ![0, 0, -1, 0, 1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate19 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![0, 0, 3, -2, -1] delta) : False := by
  let n : E := !₂[2376417, 3673447, 2183268, -4616451, -923292]
  apply separate n hd 6787660 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 1, -1, 0]
  have h1 := h ![0, 0, 1, 0, -1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate20 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![0, 1, 1, 1, -3] delta) : False := by
  let n : E := !₂[2567871, 2551748, 3097758, 1652732, -5710068]
  apply separate n hd 7618260 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 1, 0, -1]
  have h1 := h ![0, 0, 0, 1, -1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate21 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![0, 2, -4, 1, 3] delta) : False := by
  let n : E := !₂[1621736, 1701729, -17761896, 6489935, 24175908]
  apply separate n hd 30783188 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 0, -1, 0, 1]
  have h1 := h ![-1, 1, -1, 0, 1]
  have h2 := h ![0, 1, -2, 1, 1]
  norm_num [dot,center,basis,n] at h0 h1 h2 ⊢
  linarith only [h0, h1, h2]

private theorem separate22 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![0, 2, -1, -1, 2] delta) : False := by
  let n : E := !₂[1426342, 2187715, -1205346, -678871, 2241000]
  apply separate n hd 3708956 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 1, -1, 0]
  have h1 := h ![0, 1, -1, 0, 1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate23 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![0, 3, -3, 2, 0] delta) : False := by
  let n : E := !₂[1304462, 1383472, -1309932, 1870600, 0]
  apply separate n hd 2971647 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 1, -1, 0, 0]
  have h1 := h ![0, 1, -1, 1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate24 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![1, -3, 2, 1, 0] delta) : False := by
  let n : E := !₂[-1874, -1544, 10564, 0, 0]
  apply separate n hd 10840 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, -1, 1, 0, 0]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

private theorem separate25 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![1, -1, -2, 2, 3] delta) : False := by
  let n : E := !₂[-781, -462, 1786, 8770, 8964]
  apply separate n hd 12700 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, -1, 1, 1]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

private theorem separate26 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![1, -1, 1, 0, 2] delta) : False := by
  let n : E := !₂[883353, 1093296, 1434724, -116600, 1792800]
  apply separate n hd 2694767 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 0, 0, 1]
  have h1 := h ![1, -1, 1, 0, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate27 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![1, 0, -1, 3, 0] delta) : False := by
  let n : E := !₂[1287503, 890765, 1664734, 2833959, 0]
  apply separate n hd 3640576 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 0, -1, 1, 0]
  have h1 := h ![0, 0, 0, 1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate28 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![2, -2, 2, -2, -2] delta) : False := by
  let n : E := !₂[0, -12214, -1786, -8770, -8964]
  apply separate n hd 17597 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 0, 0, -1]
  have h1 := h ![1, -1, 1, -1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate29 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![2, 0, -2, -1, 1] delta) : False := by
  let n : E := !₂[1621736, -19025429, -20792738, -8392755, 8964000]
  apply separate n hd 30785168 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 0, -1, 0, 1]
  have h1 := h ![0, 0, 0, -1, 0]
  have h2 := h ![1, 0, -1, 0, 0]
  norm_num [dot,center,basis,n] at h0 h1 h2 ⊢
  linarith only [h0, h1, h2]

private theorem separate30 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![2, 0, 1, -3, 0] delta) : False := by
  let n : E := !₂[1426342, -865785, -1651846, -2871371, 0]
  apply separate n hd 3709098 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 1, -1, 0]
  have h1 := h ![1, 0, 0, -1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate31 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![2, 1, -1, 0, -2] delta) : False := by
  let n : E := !₂[1304462, -1059328, -1667132, 116600, -1792800]
  apply separate n hd 2971676 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 1, -1, 0, 0]
  have h1 := h ![1, 0, 0, 0, -1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate32 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![3, -3, 0, 0, 1] delta) : False := by
  let n : E := !₂[-781, -12676, 0, 0, 0]
  apply separate n hd 12701 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, -1, 0, 0, 0]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

private theorem separate33 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![3, -3, 3, -2, 0] delta) : False := by
  let n : E := !₂[883353, -1349504, 1077524, -1870600, 0]
  apply separate n hd 2694750 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, -1, 1, -1, 0]
  have h1 := h ![1, -1, 1, 0, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate34 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![3, -2, 1, 1, -2] delta) : False := by
  let n : E := !₂[1287503, -2162735, 1218234, 641459, -2241000]
  apply separate n hd 3640431 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 0, -1, 1, 0]
  have h1 := h ![1, -1, 1, 0, -1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate35 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![3, -1, -1, -1, 3] delta) : False := by
  let n : E := !₂[4068, -5349, -5556, -583, 8964]
  apply separate n hd 12519 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 0, -1, 0, 1]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

private theorem separate36 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![3, 0, -3, 2, 1] delta) : False := by
  let n : E := !₂[5151, -6245, -3222, 9353, 0]
  apply separate n hd 12783 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 0, -1, 1, 0]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

private theorem separate37 (delta : E) (hd : ‖delta‖ = 17655)
    (h : Slabs ![3, 0, 0, 0, 0] delta) : False := by
  let n : E := !₂[8907, 0, 0, 0, 0]
  apply separate n hd 8908 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 0, 0, 0, 0]
  norm_num [dot,center,basis,n] at h0 ⊢
  linarith only [h0]

abbrev Index5 := ℤ × ℤ × ℤ × ℤ × ℤ

def lengthSq (a b c d e : ℤ) : ℤ :=
  (8907*a + 9688*b + 7814*c + 4058*d + 2975*e)^2 + (12676*b + 11132*c + 4887*d + 5783*e)^2 + (10564*c + 7342*d + 5008*e)^2 + (9353*d - 583*e)^2 + (8964*e)^2

private def short : List Index5 :=
  [(0, 0, 0, 0, 0),
   (-3, 0, 0, 0, 0),
   (-3, 0, 3, -2, -1),
   (-3, 1, 1, 1, -3),
   (-3, 2, -1, -1, 2),
   (-3, 3, -3, 2, 0),
   (-3, 3, 0, 0, -1),
   (-2, -1, 1, 0, 2),
   (-2, 0, -1, 3, 0),
   (-2, 0, 2, 1, -1),
   (-2, 2, -2, 2, 2),
   (-1, 0, 1, -3, 0),
   (-1, 1, -1, 0, -2),
   (-1, 1, 2, -2, -3),
   (-1, 3, -2, -1, 0),
   (0, -3, 3, -2, 0),
   (0, -2, 1, 1, -2),
   (0, -2, 4, -1, -3),
   (0, -1, -1, -1, 3),
   (0, 0, -3, 2, 1),
   (0, 0, 3, -2, -1),
   (0, 1, 1, 1, -3),
   (0, 2, -4, 1, 3),
   (0, 2, -1, -1, 2),
   (0, 3, -3, 2, 0),
   (1, -3, 2, 1, 0),
   (1, -1, -2, 2, 3),
   (1, -1, 1, 0, 2),
   (1, 0, -1, 3, 0),
   (2, -2, 2, -2, -2),
   (2, 0, -2, -1, 1),
   (2, 0, 1, -3, 0),
   (2, 1, -1, 0, -2),
   (3, -3, 0, 0, 1),
   (3, -3, 3, -2, 0),
   (3, -2, 1, 1, -2),
   (3, -1, -1, -1, 3),
   (3, 0, -3, 2, 1),
   (3, 0, 0, 0, 0)]

private theorem strip0 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*(-8) + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq (-8) ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → ((-8), ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip1 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*(-7) + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq (-7) ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → ((-7), ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip2 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*(-6) + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq (-6) ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → ((-6), ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip3 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*(-5) + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq (-5) ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → ((-5), ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip4 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*(-4) + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq (-4) ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → ((-4), ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip5 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*(-3) + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq (-3) ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → ((-3), ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip6 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*(-2) + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq (-2) ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → ((-2), ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip7 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*(-1) + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq (-1) ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → ((-1), ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip8 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*0 + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq 0 ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → (0, ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip9 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88 + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq 1 ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → (1, ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip10 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*2 + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq 2 ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → (2, ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip11 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*3 + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq 3 ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → (3, ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip12 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*4 + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq 4 ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → (4, ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip13 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*5 + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq 5 ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → (5, ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip14 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*6 + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq 6 ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → (6, ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip15 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*7 + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq 7 ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → (7, ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem strip16 (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*8 + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq 8 ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → (8, ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  revert i1 i2 i3 i4
  decide +kernel

private theorem all_short (i0 : Fin 17) (i1 : Fin 13) (i2 : Fin 15) (i3 : Fin 9) (i4 : Fin 7) :
    (88*((i0.val : ℤ)-8) + 89*((i1.val : ℤ)-6) + 127*((i2.val : ℤ)-7) + 57*((i3.val : ℤ)-4) + 3*((i4.val : ℤ)-3))%132=0 →
    lengthSq ((i0.val : ℤ)-8) ((i1.val : ℤ)-6) ((i2.val : ℤ)-7) ((i3.val : ℤ)-4) ((i4.val : ℤ)-3) ≤ 35255^2 → (((i0.val : ℤ)-8), ((i1.val : ℤ)-6), ((i2.val : ℤ)-7), ((i3.val : ℤ)-4), ((i4.val : ℤ)-3)) ∈ short := by
  fin_cases i0
  · exact strip0 i1 i2 i3 i4
  · exact strip1 i1 i2 i3 i4
  · exact strip2 i1 i2 i3 i4
  · exact strip3 i1 i2 i3 i4
  · exact strip4 i1 i2 i3 i4
  · exact strip5 i1 i2 i3 i4
  · exact strip6 i1 i2 i3 i4
  · exact strip7 i1 i2 i3 i4
  · exact strip8 i1 i2 i3 i4
  · exact strip9 i1 i2 i3 i4
  · exact strip10 i1 i2 i3 i4
  · exact strip11 i1 i2 i3 i4
  · exact strip12 i1 i2 i3 i4
  · exact strip13 i1 i2 i3 i4
  · exact strip14 i1 i2 i3 i4
  · exact strip15 i1 i2 i3 i4
  · exact strip16 i1 i2 i3 i4

theorem short_separation (a b c d e : ℤ) (delta : E) (hd : ‖delta‖ = 17655)
    (ha : -8 ≤ a ∧ a ≤ 8) (hb : -6 ≤ b ∧ b ≤ 6) (hc : -7 ≤ c ∧ c ≤ 7) (hh_d : -4 ≤ d ∧ d ≤ 4) (he : -3 ≤ e ∧ e ≤ 3)
    (cong : (88*a + 89*b + 127*c + 57*d + 3*e)%132=0) (hlen : lengthSq a b c d e ≤ 35255^2)
    (slab : Slabs ![a,b,c,d,e] delta) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  let i0 : Fin 17 := ⟨(a+8).toNat,by omega⟩
  let i1 : Fin 13 := ⟨(b+6).toNat,by omega⟩
  let i2 : Fin 15 := ⟨(c+7).toNat,by omega⟩
  let i3 : Fin 9 := ⟨(d+4).toNat,by omega⟩
  let i4 : Fin 7 := ⟨(e+3).toNat,by omega⟩
  have t := all_short i0 i1 i2 i3 i4
  have e0 : (i0.val : ℤ)-8 = a := by dsimp [i0]; omega
  have e1 : (i1.val : ℤ)-6 = b := by dsimp [i1]; omega
  have e2 : (i2.val : ℤ)-7 = c := by dsimp [i2]; omega
  have e3 : (i3.val : ℤ)-4 = d := by dsimp [i3]; omega
  have e4 : (i4.val : ℤ)-3 = e := by dsimp [i4]; omega
  rw [e0,e1,e2,e3,e4] at t
  have mem := t cong hlen
  simp only [short,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simpa only [Prod.mk.injEq] using h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate0 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate1 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate2 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate3 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate4 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate5 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate6 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate7 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate8 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate9 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate10 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate11 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate12 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate13 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate14 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate15 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate16 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate17 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate18 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate19 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate20 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate21 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate22 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate23 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate24 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate25 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate26 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate27 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate28 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate29 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate30 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate31 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate32 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate33 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate34 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate35 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate36 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact (separate37 delta hd slab).elim

end LeapsInBounds.Proofs.ChromaticFive132
