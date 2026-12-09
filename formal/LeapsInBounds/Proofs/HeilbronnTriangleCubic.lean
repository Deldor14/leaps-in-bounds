module

public import LeapsInBounds.Proofs.HeilbronnHull
public import LeapsInBounds.Proofs.HeilbronnCubic

/-!
# Hexagonal cubic ear bound (`54 / h³`) and Heilbronn triangle upper bounds (`n = 9..36`)

For a strictly convex `h`-gon (`h ≥ 3`) inside `unitTriangle` (`(0, 0), (1, 0), (0, 1)`,
of area `1/2`), the hexagonal norm `hexn u = (|u.x| + |u.y| + |u.x + u.y|) / 2` has:
* hexagonal perimeter at most `3` (`HeilbronnHull.hexn_perimeter_le`), and
* normalized direction determinant sum at most `6` (`sum_hexDirDet_le_six`,
  twice the area `3` of the unit hexagon `{u | hexn u ≤ 1}`).

By 3-variable AM-GM on `ℓᵢ`, `ℓᵢ₊₁`, and `qᵢ / 2`, some ear has Euclidean area
at most `27 / h³`, i.e., at most `54 / h³` of the triangle's area `1/2`.
Combined with the `2n - h - 2` hull triangulation bound from `HeilbronnHull`,
this yields
`Δ(n) ≤ max_{3 ≤ h ≤ n} min(1 / (2n - h - 2), 54 / h³)`
improving all 28 open upper bounds `n = 9..36`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.HeilbronnTriangleCubic

open LeapsInBounds.Proofs.HeilbronnHull
open LeapsInBounds.Proofs.HeilbronnHull.Point2D
open LeapsInBounds.Proofs.HeilbronnCubic
open LeapsInBounds.Proofs.HeilbronnHull.Heilbronn (hexn)
open Finset

/-! ## Hexagonal edge lengths, normalized directions, and determinants -/

/-- Hexagonal norm length of the `i`-th edge of `V`. -/
noncomputable def edgeHex {h : ℕ} [NeZero h] (V : Fin h → Point2D) (i : Fin h) : ℝ :=
  hexn (edgeVec V i)

/-- Unit hexagonal-norm direction of the `i`-th edge of `V`. -/
noncomputable def edgeHexDir {h : ℕ} [NeZero h] (V : Fin h → Point2D) (i : Fin h) : Point2D :=
  (edgeHex V i)⁻¹ • edgeVec V i

/-- Determinant of consecutive hexagonal-normalized edge directions. -/
noncomputable def hexDirDet {h : ℕ} [NeZero h] (V : Fin h → Point2D) (i : Fin h) : ℝ :=
  cross (edgeHexDir V i) (edgeHexDir V (i + 1))

theorem hexn_neg (u : Point2D) : hexn (-u) = hexn u := by
  unfold hexn
  have h1 : (-u).x = -u.x := x_neg u
  have h2 : (-u).y = -u.y := y_neg u
  rw [h1, h2, abs_neg, abs_neg]
  have h3 : -u.x + -u.y = -(u.x + u.y) := by ring
  rw [h3, abs_neg]

theorem edgeHex_pos {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) (i : Fin h) : 0 < edgeHex V i := by
  have hl1 : 0 < l1 (edgeVec V i) := edgeL1_pos hh hV i
  unfold edgeHex hexn
  unfold l1 at hl1
  linarith [abs_nonneg ((edgeVec V i).x + (edgeVec V i).y)]

theorem hexn_edgeHexDir {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) (i : Fin h) : hexn (edgeHexDir V i) = 1 := by
  have hpos := edgeHex_pos hh hV i
  have hinv : 0 < (edgeHex V i)⁻¹ := inv_pos.mpr hpos
  unfold edgeHexDir hexn
  simp only [x_smul, y_smul]
  have hadd : (edgeHex V i)⁻¹ * (edgeVec V i).x + (edgeHex V i)⁻¹ * (edgeVec V i).y =
      (edgeHex V i)⁻¹ * ((edgeVec V i).x + (edgeVec V i).y) := by ring
  rw [hadd, abs_mul, abs_mul, abs_mul, abs_of_pos hinv]
  have : ((edgeHex V i)⁻¹ * |(edgeVec V i).x| + (edgeHex V i)⁻¹ * |(edgeVec V i).y| +
      (edgeHex V i)⁻¹ * |(edgeVec V i).x + (edgeVec V i).y|) / 2 =
      (edgeHex V i)⁻¹ * edgeHex V i := by
    unfold edgeHex hexn; ring
  rw [this, inv_mul_cancel₀ hpos.ne']

theorem orient_consecutive_eq_hex {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) (i : Fin h) :
    orient (V i) (V (i + 1)) (V (i + 1 + 1)) =
      edgeHex V i * edgeHex V (i + 1) * hexDirDet V i := by
  have h0 := (edgeHex_pos hh hV i).ne'
  have h1 := (edgeHex_pos hh hV (i + 1)).ne'
  have hcross : orient (V i) (V (i + 1)) (V (i + 1 + 1)) =
      cross (edgeVec V i) (edgeVec V (i + 1)) := by
    unfold orient edgeVec cross
    simp only [x_sub, y_sub]
    ring
  rw [hcross]
  unfold hexDirDet edgeHexDir
  rw [cross_smul_left, cross_smul_right]
  field_simp [h0, h1]

theorem hexDirDet_pos {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) (i : Fin h) : 0 < hexDirDet V i := by
  have hor := orient_consecutive_pos hh hV i
  rw [orient_consecutive_eq_hex hh hV i] at hor
  have h0 := edgeHex_pos hh hV i
  have h1 := edgeHex_pos hh hV (i + 1)
  exact pos_of_mul_pos_right hor (mul_pos h0 h1).le

/-! ## Hexagonal winding-once bound `∑ i, hexDirDet V i ≤ 6` -/

/-- Piecewise-linear potential along the upper half of the unit hexagon `{u | hexn u = 1}`:
it decreases from `1` at `(1, 0)` through `0` at `(0, 1)` and `-1` at `(-1, 1)` to `-2` at `(-1, 0)`. -/
noncomputable def hexPhi (u : Point2D) : ℝ :=
  u.x + min 0 (u.x + u.y)

theorem hex_cross_le_upper {u v : Point2D} (hu : hexn u = 1) (hv : hexn v = 1)
    (huy : 0 ≤ u.y) (hvy : 0 ≤ v.y) (hc : 0 < cross u v) :
    cross u v ≤ hexPhi u - hexPhi v := by
  unfold hexn at hu hv
  rw [abs_of_nonneg huy] at hu
  rw [abs_of_nonneg hvy] at hv
  unfold cross at hc ⊢
  unfold hexPhi
  rcases le_total 0 u.x with hux | hux <;>
  rcases le_total 0 (u.x + u.y) with huxy | huxy <;>
  rcases le_total 0 v.x with hvx | hvx <;>
  rcases le_total 0 (v.x + v.y) with hvxy | hvxy
  all_goals
    try rw [abs_of_nonneg hux] at hu
    try rw [abs_of_nonpos hux] at hu
    try rw [abs_of_nonneg huxy] at hu
    try rw [abs_of_nonpos huxy] at hu
    try rw [abs_of_nonneg hvx] at hv
    try rw [abs_of_nonpos hvx] at hv
    try rw [abs_of_nonneg hvxy] at hv
    try rw [abs_of_nonpos hvxy] at hv
    try rw [min_eq_left huxy]
    try rw [min_eq_right huxy]
    try rw [min_eq_left hvxy]
    try rw [min_eq_right hvxy]
    nlinarith

theorem hex_cross_le_lower {u v : Point2D} (hu : hexn u = 1) (hv : hexn v = 1)
    (huy : u.y ≤ 0) (hvy : v.y ≤ 0) (hc : 0 < cross u v) :
    cross u v ≤ hexPhi (-u) - hexPhi (-v) := by
  have h1 : hexn (-u) = 1 := by rw [hexn_neg]; exact hu
  have h2 : hexn (-v) = 1 := by rw [hexn_neg]; exact hv
  have h3 : 0 < cross (-u) (-v) := by simpa [cross] using hc
  have h := hex_cross_le_upper h1 h2 (by simp; linarith) (by simp; linarith) h3
  have hcr : cross (-u) (-v) = cross u v := by simp [cross]
  linarith

theorem hex_cross_le_upper_lower {u v : Point2D} (hu : hexn u = 1) (hv : hexn v = 1)
    (huy : 0 ≤ u.y) (hvy : v.y ≤ 0) :
    cross u v ≤ hexPhi u - hexPhi (-v) + 3 := by
  unfold hexn at hu hv
  rw [abs_of_nonneg huy] at hu
  rw [abs_of_nonpos hvy] at hv
  unfold cross hexPhi
  simp only [x_neg, y_neg]
  have hvsum : -v.x + -v.y = -(v.x + v.y) := by ring
  rw [hvsum]
  rcases le_total 0 u.x with hux | hux <;>
  rcases le_total 0 (u.x + u.y) with huxy | huxy <;>
  rcases le_total 0 v.x with hvx | hvx <;>
  rcases le_total 0 (v.x + v.y) with hvxy | hvxy
  all_goals
    try rw [abs_of_nonneg hux] at hu
    try rw [abs_of_nonpos hux] at hu
    try rw [abs_of_nonneg huxy] at hu
    try rw [abs_of_nonpos huxy] at hu
    try rw [abs_of_nonneg hvx] at hv
    try rw [abs_of_nonpos hvx] at hv
    try rw [abs_of_nonneg hvxy] at hv
    try rw [abs_of_nonpos hvxy] at hv
    try rw [min_eq_left huxy]
    try rw [min_eq_right huxy]
    try rw [min_eq_left (show 0 ≤ -(v.x + v.y) by linarith)]
    try rw [min_eq_right (show -(v.x + v.y) ≤ 0 by linarith)]
    nlinarith

theorem hex_cross_le_lower_upper {u v : Point2D} (hu : hexn u = 1) (hv : hexn v = 1)
    (huy : u.y ≤ 0) (hvy : 0 ≤ v.y) :
    cross u v ≤ hexPhi (-u) - hexPhi v + 3 := by
  have h1 : hexn (-u) = 1 := by rw [hexn_neg]; exact hu
  have h2 : hexn (-v) = 1 := by rw [hexn_neg]; exact hv
  have h := hex_cross_le_upper_lower h1 h2 (by simp; linarith) (by simp; linarith)
  have hcr : cross (-u) (-v) = cross u v := by simp [cross]
  simp only [neg_neg] at h
  linarith

/-- **Hexagonal winding-once bound.** For any strictly convex `h`-gon (`h ≥ 3`),
the consecutive hexagonal-normalized direction determinants sum to at most `6`. -/
theorem sum_hexDirDet_le_six {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) : ∑ i : Fin h, hexDirDet V i ≤ 6 := by
  obtain ⟨s, M, hM1, hMh, hup, hdown⟩ := exists_y_monotone_split hh hV
  let U : ℕ → Point2D := fun k => edgeHexDir V (rotIdx h s k)
  have hUh : U h = U 0 := by simp [U, rotIdx_h_eq_zero]
  have hUhex : ∀ k, hexn (U k) = 1 := fun k => hexn_edgeHexDir hh hV _
  have hcross_pos : ∀ k, 0 < cross (U k) (U (k + 1)) := fun k => by
    have : U (k + 1) = edgeHexDir V (rotIdx h s k + 1) := by simp [U, rotIdx_succ hh]
    rw [this]
    exact hexDirDet_pos hh hV (rotIdx h s k)
  have hU_up : ∀ k, k < M → 0 ≤ (U k).y := fun k hk => by
    have hℓ := inv_pos.mpr (edgeHex_pos hh hV (rotIdx h s k))
    have hvec : edgeVec V (rotIdx h s k) = rotSeq V s (k + 1) - rotSeq V s k := by
      rw [edgeVec, rotSeq_eq_rotIdx, rotSeq_eq_rotIdx, rotIdx_succ hh]
    simp only [U, edgeHexDir, y_smul, hvec]
    exact mul_nonneg hℓ.le (hup k hk)
  have hU_down : ∀ k, M ≤ k → k < h → (U k).y ≤ 0 := fun k hk hkh => by
    have hℓ := inv_pos.mpr (edgeHex_pos hh hV (rotIdx h s k))
    have hvec : edgeVec V (rotIdx h s k) = rotSeq V s (k + 1) - rotSeq V s k := by
      rw [edgeVec, rotSeq_eq_rotIdx, rotSeq_eq_rotIdx, rotIdx_succ hh]
    simp only [U, edgeHexDir, y_smul, hvec]
    exact mul_nonpos_of_nonneg_of_nonpos hℓ.le (hdown k hk hkh)
  have hsum_eq : ∑ i : Fin h, hexDirDet V i =
      ∑ k ∈ Finset.range h, cross (U k) (U (k + 1)) := by
    have hshift : ∑ i : Fin h, hexDirDet V (i + s) = ∑ i : Fin h, hexDirDet V i :=
      Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)
    have hpoint : ∀ i : Fin h, hexDirDet V (i + s) = cross (U i.val) (U (i.val + 1)) := fun i => by
      have hidx0 : i + s = rotIdx h s i.val := (rotIdx_fin_eq s i).symm
      unfold hexDirDet
      simp only [U]
      rw [hidx0, rotIdx_succ hh]
    rw [← hshift]
    simp_rw [hpoint]
    exact Fin.sum_univ_eq_sum_range (fun k => cross (U k) (U (k + 1))) h
  rw [hsum_eq]
  rw [← Finset.sum_range_add_sum_Ico (fun k => cross (U k) (U (k + 1))) hMh.le]
  have hsum1 : ∑ k ∈ Finset.range (M - 1), cross (U k) (U (k + 1)) ≤
      hexPhi (U 0) - hexPhi (U (M - 1)) := by
    calc ∑ k ∈ Finset.range (M - 1), cross (U k) (U (k + 1))
        ≤ ∑ k ∈ Finset.range (M - 1), (hexPhi (U k) - hexPhi (U (k + 1))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k < M - 1 := Finset.mem_range.mp hk
          exact hex_cross_le_upper (hUhex k) (hUhex (k + 1))
            (hU_up k (by omega)) (hU_up (k + 1) (by omega)) (hcross_pos k)
      _ = hexPhi (U 0) - hexPhi (U (M - 1)) :=
          Finset.sum_range_sub' (fun k => hexPhi (U k)) (M - 1)
  have hfirst : ∑ k ∈ Finset.range M, cross (U k) (U (k + 1)) =
      ∑ k ∈ Finset.range (M - 1), cross (U k) (U (k + 1)) + cross (U (M - 1)) (U M) := by
    calc ∑ k ∈ Finset.range M, cross (U k) (U (k + 1))
        = ∑ k ∈ Finset.range ((M - 1) + 1), cross (U k) (U (k + 1)) := by
            congr 1; congr 1; omega
      _ = ∑ k ∈ Finset.range (M - 1), cross (U k) (U (k + 1)) +
            cross (U (M - 1)) (U ((M - 1) + 1)) := Finset.sum_range_succ _ _
      _ = ∑ k ∈ Finset.range (M - 1), cross (U k) (U (k + 1)) + cross (U (M - 1)) (U M) := by
            rw [Nat.sub_add_cancel hM1]
  have hmid : cross (U (M - 1)) (U M) ≤ hexPhi (U (M - 1)) - hexPhi (-(U M)) + 3 :=
    hex_cross_le_upper_lower (hUhex (M - 1)) (hUhex M)
      (hU_up (M - 1) (by omega)) (hU_down M le_rfl hMh)
  have hsecond : ∑ k ∈ Finset.Ico M h, cross (U k) (U (k + 1)) =
      ∑ k ∈ Finset.Ico M (h - 1), cross (U k) (U (k + 1)) + cross (U (h - 1)) (U h) := by
    calc ∑ k ∈ Finset.Ico M h, cross (U k) (U (k + 1))
        = ∑ k ∈ Finset.Ico M ((h - 1) + 1), cross (U k) (U (k + 1)) := by
            congr 1; congr 1; omega
      _ = ∑ k ∈ Finset.Ico M (h - 1), cross (U k) (U (k + 1)) +
            cross (U (h - 1)) (U (h - 1 + 1)) :=
            Finset.sum_Ico_succ_top (by omega : M ≤ h - 1) (fun k => cross (U k) (U (k + 1)))
      _ = ∑ k ∈ Finset.Ico M (h - 1), cross (U k) (U (k + 1)) + cross (U (h - 1)) (U h) := by
            rw [show h - 1 + 1 = h by omega]
  have hsum2 : ∑ k ∈ Finset.Ico M (h - 1), cross (U k) (U (k + 1)) ≤
      hexPhi (-(U M)) - hexPhi (-(U (h - 1))) := by
    calc ∑ k ∈ Finset.Ico M (h - 1), cross (U k) (U (k + 1))
        ≤ ∑ k ∈ Finset.Ico M (h - 1), (hexPhi (-(U k)) - hexPhi (-(U (k + 1)))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hkM, hkh1⟩ := Finset.mem_Ico.mp hk
          exact hex_cross_le_lower (hUhex k) (hUhex (k + 1))
            (hU_down k hkM (by omega)) (hU_down (k + 1) (by omega) (by omega)) (hcross_pos k)
      _ = ∑ k ∈ Finset.range (h - 1 - M),
            (hexPhi (-(U (M + k))) - hexPhi (-(U (M + k + 1)))) := by
          rw [Finset.sum_Ico_eq_sum_range]
      _ = hexPhi (-(U M)) - hexPhi (-(U (h - 1))) := by
          have hsub := Finset.sum_range_sub' (fun k => hexPhi (-(U (M + k)))) (h - 1 - M)
          rw [show M + (h - 1 - M) = h - 1 by omega] at hsub
          simpa only [add_assoc, add_zero] using hsub
  have hlast : cross (U (h - 1)) (U h) ≤ hexPhi (-(U (h - 1))) - hexPhi (U 0) + 3 := by
    have := hex_cross_le_lower_upper (hUhex (h - 1)) (hUhex 0)
      (hU_down (h - 1) (by omega) (by omega)) (hU_up 0 hM1)
    simpa [hUh] using this
  linarith

/-! ## Cubic small ear theorem in the unit triangle (`54 / h³` of triangle area) -/

/-- **A cubic small ear in the unit triangle.** A strictly convex `h`-gon (`h ≥ 3`)
inside `unitTriangle` has three consecutive vertices spanning a triangle of Euclidean
area at most `27 / h³` (i.e. `54 / h³` of the triangle's area `1/2`). -/
theorem exists_small_ear_triangle_cubic {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) (hT : ∀ i, V i ∈ HeilbronnHull.Heilbronn.unitTriangle) :
    ∃ i : Fin h, |orient (V i) (V (i + 1)) (V (i + 1 + 1))| / 2 ≤ 54 / (h : ℝ) ^ 3 / 2 := by
  set ℓ : Fin h → ℝ := fun i => edgeHex V i
  set q : Fin h → ℝ := fun i => hexDirDet V i
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hperim : ∑ i, ℓ i ≤ 3 := HeilbronnHull.Heilbronn.hexn_perimeter_le hh hV hT
  have hperim1 : ∑ i, ℓ (i + 1) ≤ 3 := by
    have : ∑ i, ℓ (i + 1) = ∑ i, ℓ i :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
    rw [this]; exact hperim
  have hdet : ∑ i, q i ≤ 6 := sum_hexDirDet_le_six hh hV
  have hdet2 : ∑ i, (q i / 2) ≤ 3 := by
    rw [← Finset.sum_div]
    linarith
  have hsum : ∑ i, (ℓ i + ℓ (i + 1) + q i / 2) ≤ 9 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin h)), ℓ i + ℓ (i + 1) + q i / 2 ≤ 9 / (h : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ _i : Fin h, (9 / (h : ℝ)) < ∑ i, (ℓ i + ℓ (i + 1) + q i / 2) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcon i (Finset.mem_univ _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    rw [mul_div_cancel₀ _ hhpos.ne'] at hlt
    linarith
  refine ⟨i, ?_⟩
  have hℓ0 : 0 ≤ ℓ i := (edgeHex_pos hh hV i).le
  have hℓ1 : 0 ≤ ℓ (i + 1) := (edgeHex_pos hh hV (i + 1)).le
  have hq0 : 0 ≤ q i / 2 := by linarith [(hexDirDet_pos hh hV i).le]
  have hamgm : 27 * (ℓ i * ℓ (i + 1) * (q i / 2)) ≤ (ℓ i + ℓ (i + 1) + q i / 2) ^ 3 :=
    mul_three_le_cube_div_27 hℓ0 hℓ1 hq0
  have hcube : (ℓ i + ℓ (i + 1) + q i / 2) ^ 3 ≤ (9 / (h : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hi 3
  have horpos : 0 < orient (V i) (V (i + 1)) (V (i + 1 + 1)) := orient_consecutive_pos hh hV i
  have horeq : orient (V i) (V (i + 1)) (V (i + 1 + 1)) = ℓ i * ℓ (i + 1) * q i :=
    orient_consecutive_eq_hex hh hV i
  rw [abs_of_pos horpos, horeq]
  have hprod : ℓ i * ℓ (i + 1) * (q i / 2) ≤ 27 / (h : ℝ) ^ 3 := by
    calc ℓ i * ℓ (i + 1) * (q i / 2)
        ≤ (ℓ i + ℓ (i + 1) + q i / 2) ^ 3 / 27 := by linarith
      _ ≤ (9 / (h : ℝ)) ^ 3 / 27 := div_le_div_of_nonneg_right hcube (by norm_num)
      _ = 27 / (h : ℝ) ^ 3 := by field_simp; ring
  calc ℓ i * ℓ (i + 1) * q i / 2
      = ℓ i * ℓ (i + 1) * (q i / 2) := by ring
    _ ≤ 27 / (h : ℝ) ^ 3 := hprod
    _ = 54 / (h : ℝ) ^ 3 / 2 := by ring

/-- **A cubic small ear of a convex chain in the unit triangle.** -/
theorem exists_small_triangle_of_convexChain_tri_cubic {h : ℕ} (hh : 3 ≤ h)
    {x : Fin h → Point2D} (hc : ConvexChain x)
    (hT : ∀ i, x i ∈ HeilbronnHull.Heilbronn.unitTriangle) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      |orient (x i) (x j) (x k)| / 2 ≤ 54 / (h : ℝ) ^ 3 / 2 := by
  have : NeZero h := ⟨by omega⟩
  obtain ⟨σ, hσ, hconv⟩ := hc.exists_seq hh
  obtain ⟨i, hi⟩ := exists_small_ear_triangle_cubic hh hconv fun i => hT (σ i)
  obtain ⟨d1, d2, d3⟩ := fin_three_consecutive hh i
  exact ⟨σ i, σ (i + 1), σ (i + 1 + 1), hσ.ne d1, hσ.ne d3, hσ.ne d2, hi⟩

/-! ## Heilbronn triangle hull connection and 28 finite bounds (`n = 9..36`) -/

section Heilbronn

open LeapsInBounds.Proofs.HeilbronnHull.Heilbronn MeasureTheory Set

/-- **Both bounds in the unit triangle (cubic convex-hull bound).** -/
theorem triangle_le_hull_cubic {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) {x : Fin n → Point2D}
    (h : IsSpread unitTriangle b x) :
    3 ≤ hullCount x ∧ hullCount x ≤ n ∧ b ≤ 1 / (2 * n - hullCount x - 2 : ℕ) / 2 ∧
      b ≤ 54 / (hullCount x : ℝ) ^ 3 / 2 := by
  have hx := noThreeCollinear_of_spread hb h
  have h3 := three_le_hullCount hn hx
  refine ⟨h3, hullCount_le' x, ?_, ?_⟩
  · have := le_of_hullCount convex_unitTriangle (by rw [volume_unitTriangle]; simp) hn hb h
    rw [volume_unitTriangle, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at this
    calc b ≤ 1 / 2 / (2 * n - hullCount x - 2 : ℕ) := this
      _ = _ := by ring
  · obtain ⟨σ, hσ, hc⟩ := exists_hull_chain x hn hx
    obtain ⟨i, j, k, hij, hik, hjk, hs⟩ :=
      exists_small_triangle_of_convexChain_tri_cubic h3 hc (fun i => h.1 (σ i))
    calc b ≤ heilbronnArea ((x ∘ σ) i) ((x ∘ σ) j) ((x ∘ σ) k) :=
          (h.comp hσ).2 i j k hij hjk hik
      _ = |orient ((x ∘ σ) i) ((x ∘ σ) j) ((x ∘ σ) k)| / 2 := heilbronnArea_eq_orient _ _ _
      _ ≤ 54 / (hullCount x : ℝ) ^ 3 / 2 := hs

/-- **`Δ(n) ≤ p/q` from a finite check over the hull vertex count (`54 / h³`).** -/
theorem triangle_upperBound_hull_cubic {n : ℕ} (hn : 3 ≤ n) {p q : ℕ} (hq : 0 < q)
    (hcheck : ∀ h ∈ Finset.Icc 3 n, q ≤ p * (2 * n - h - 2) ∨ 54 * q ≤ p * (h * h * h)) :
    UpperBound unitTriangle n ((p : ℝ) / q / 2) := by
  intro b x hs
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans (by positivity)
  obtain ⟨h3, hle, h1, h2⟩ := triangle_le_hull_cubic hn hb hs
  have := le_of_check_cubic (b := 2 * b) (by omega) (by omega) hq (by linarith)
    (by push_cast at h2 ⊢; linarith) (hcheck _ (Finset.mem_Icc.mpr ⟨h3, hle⟩))
  linarith

end Heilbronn

/-- `Δ(n) ≤ p/q` in the trusted form, from the cubic hull-count check. -/
theorem triangle_upper_of_check_cubic {n p q : ℕ} (hn : 3 ≤ n) (hq : 0 < q)
    (hcheck : ∀ h ∈ Finset.Icc 3 n, q ≤ p * (2 * n - h - 2) ∨ 54 * q ≤ p * (h * h * h)) :
    LeapsInBounds.Heilbronn.TriangleRadicalUpperBound n [((p : ℤ), 1)] q := by
  unfold LeapsInBounds.Heilbronn.TriangleRadicalUpperBound
  rw [radical_nat]
  exact triangle_upperBound_hull_cubic hn hq hcheck

/-- `Δ(9) ≤ 1/9`. -/
theorem triangle_upper_9 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 9 [(1, 1)] 9 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(10) ≤ 1/10`. -/
theorem triangle_upper_10 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 10 [(1, 1)] 10 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(11) ≤ 1/12`. -/
theorem triangle_upper_11 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 11 [(1, 1)] 12 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(12) ≤ 2/27`. -/
theorem triangle_upper_12 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 12 [(2, 1)] 27 :=
  triangle_upper_of_check_cubic (p := 2) (by norm_num) (by norm_num) (by decide)

/-- `Δ(13) ≤ 1/15`. -/
theorem triangle_upper_13 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 13 [(1, 1)] 15 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(14) ≤ 1/17`. -/
theorem triangle_upper_14 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 14 [(1, 1)] 17 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(15) ≤ 27/500`. -/
theorem triangle_upper_15 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 15 [(27, 1)] 500 :=
  triangle_upper_of_check_cubic (p := 27) (by norm_num) (by norm_num) (by decide)

/-- `Δ(16) ≤ 1/20`. -/
theorem triangle_upper_16 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 16 [(1, 1)] 20 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(17) ≤ 1/22`. -/
theorem triangle_upper_17 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 17 [(1, 1)] 22 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(18) ≤ 1/24`. -/
theorem triangle_upper_18 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 18 [(1, 1)] 24 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(19) ≤ 1/25`. -/
theorem triangle_upper_19 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 19 [(1, 1)] 25 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(20) ≤ 1/27`. -/
theorem triangle_upper_20 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 20 [(1, 1)] 27 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(21) ≤ 1/29`. -/
theorem triangle_upper_21 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 21 [(1, 1)] 29 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(22) ≤ 1/31`. -/
theorem triangle_upper_22 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 22 [(1, 1)] 31 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(23) ≤ 1/32`. -/
theorem triangle_upper_23 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 23 [(1, 1)] 32 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(24) ≤ 1/34`. -/
theorem triangle_upper_24 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 24 [(1, 1)] 34 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(25) ≤ 1/36`. -/
theorem triangle_upper_25 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 25 [(1, 1)] 36 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(26) ≤ 1/38`. -/
theorem triangle_upper_26 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 26 [(1, 1)] 38 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(27) ≤ 1/40`. -/
theorem triangle_upper_27 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 27 [(1, 1)] 40 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(28) ≤ 1/41`. -/
theorem triangle_upper_28 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 28 [(1, 1)] 41 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(29) ≤ 1/43`. -/
theorem triangle_upper_29 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 29 [(1, 1)] 43 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(30) ≤ 1/45`. -/
theorem triangle_upper_30 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 30 [(1, 1)] 45 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(31) ≤ 1/47`. -/
theorem triangle_upper_31 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 31 [(1, 1)] 47 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(32) ≤ 1/49`. -/
theorem triangle_upper_32 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 32 [(1, 1)] 49 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(33) ≤ 27/1372`. -/
theorem triangle_upper_33 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 33 [(27, 1)] 1372 :=
  triangle_upper_of_check_cubic (p := 27) (by norm_num) (by norm_num) (by decide)

/-- `Δ(34) ≤ 1/52`. -/
theorem triangle_upper_34 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 34 [(1, 1)] 52 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(35) ≤ 1/54`. -/
theorem triangle_upper_35 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 35 [(1, 1)] 54 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

/-- `Δ(36) ≤ 1/56`. -/
theorem triangle_upper_36 : LeapsInBounds.Heilbronn.TriangleRadicalUpperBound 36 [(1, 1)] 56 :=
  triangle_upper_of_check_cubic (p := 1) (by norm_num) (by norm_num) (by decide)

end LeapsInBounds.Proofs.HeilbronnTriangleCubic
