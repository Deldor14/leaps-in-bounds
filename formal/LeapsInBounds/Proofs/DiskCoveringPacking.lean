module

public import LeapsInBounds.Statements.DiskCovering
import Mathlib.Tactic

/-!
# Packing-obstruction lower bounds for covering a disk with disks

If `n + 1` points in the closed unit disk have pairwise distances strictly
greater than `2 * r`, then no `n` closed disks of radius `r` can cover the
closed unit disk (by the pigeonhole principle, two of the `n + 1` points
would lie in the same disk of radius `r`, contradicting their separation).

Applying this to integer-scaled `(n + 1)`-point packings in the unit disk
improves the area lower bound `1 / √n` for `n = 22, 23, 24, 25`.
-/

public section

namespace LeapsInBounds.Proofs.DiskCoveringPacking

open DiskCovering

private theorem lower_of_packing_list
    {n S p q : ℕ} (hS : 0 < S) (hq : 0 < q)
    (pts : List (ℤ × ℤ)) (hlen : pts.length = n + 1)
    (hnorm : ∀ pt ∈ pts, pt.1 ^ 2 + pt.2 ^ 2 ≤ (S : ℤ) ^ 2)
    (hpair : pts.Pairwise (fun a b =>
      4 * ((p : ℤ) * S) ^ 2 < (q : ℤ) ^ 2 * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2))) :
    RadicalLowerBound n [(p, 1)] q := by
  have hval : radical ([(p, 1)] : List (ℤ × ℕ)) q = (p : ℝ) / q := by
    simp [radical]
  rw [RadicalLowerBound, hval]
  intro r c hc
  by_contra hlt
  push Not at hlt
  have hS_pos : (0 : ℝ) < S := by exact_mod_cast hS
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  let pt : Fin pts.length → Plane := fun i =>
    !₂[(pts[i].1 : ℝ) / S, (pts[i].2 : ℝ) / S]
  have hmem : ∀ i : Fin pts.length, pt i ∈ Metric.closedBall (0 : Plane) 1 := by
    intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    have hni := hnorm pts[i] (List.getElem_mem ..)
    have hniR : ((pts[i].1 : ℝ) ^ 2 + (pts[i].2 : ℝ) ^ 2) ≤ (S : ℝ) ^ 2 := by
      exact_mod_cast hni
    have hnorm_sq : ‖pt i‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      rw [one_pow, div_pow, div_pow, ← add_div, div_le_one (by positivity)]
      exact hniR
    nlinarith [norm_nonneg (pt i)]
  have hcov : ∀ i : Fin pts.length, ∃ k : Fin n, pt i ∈ Metric.closedBall (c k) r := by
    intro i
    exact Set.mem_iUnion.mp (hc (hmem i))
  choose f hf using hcov
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin pts.length) := by
    simp [hlen]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hri : dist (pt i) (c (f i)) ≤ r := Metric.mem_closedBall.mp (hf i)
  have hrj : dist (pt j) (c (f j)) ≤ r := Metric.mem_closedBall.mp (hf j)
  have hr0 : 0 ≤ r := le_trans dist_nonneg hri
  have hdist_le : dist (pt i) (pt j) ≤ 2 * r := by
    have htri := dist_triangle (pt i) (c (f i)) (pt j)
    rw [dist_comm (c (f i)) (pt j)] at htri
    rw [← hfeq] at hrj
    linarith
  have hdist_lt : dist (pt i) (pt j) < 2 * ((p : ℝ) / q) := by linarith
  have hdist_sq : dist (pt i) (pt j) ^ 2 < (2 * ((p : ℝ) / q)) ^ 2 := by
    nlinarith [dist_nonneg (x := pt i) (y := pt j)]
  have hsq_eq : dist (pt i) (pt j) ^ 2 =
      (((pts[i].1 : ℝ) - pts[j].1) ^ 2 + ((pts[i].2 : ℝ) - pts[j].2) ^ 2) / (S : ℝ) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [hsq_eq] at hdist_sq
  have hpair_get := List.pairwise_iff_getElem.mp hpair
  have hij_int : 4 * ((p : ℤ) * S) ^ 2 <
      (q : ℤ) ^ 2 * ((pts[i].1 - pts[j].1) ^ 2 + (pts[i].2 - pts[j].2) ^ 2) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt_val | hgt_val
    · simpa only [Fin.getElem_fin] using hpair_get i.1 j.1 i.2 j.2 hlt_val
    · have h := hpair_get j.1 i.1 j.2 i.2 hgt_val
      simp only [Fin.getElem_fin] at *
      have hsym : (pts[j.1].1 - pts[i.1].1) ^ 2 + (pts[j.1].2 - pts[i.1].2) ^ 2 =
          (pts[i.1].1 - pts[j.1].1) ^ 2 + (pts[i.1].2 - pts[j.1].2) ^ 2 := by ring
      linarith
  have hij_real : 4 * ((p : ℝ) * S) ^ 2 <
      (q : ℝ) ^ 2 * (((pts[i].1 : ℝ) - pts[j].1) ^ 2 + ((pts[i].2 : ℝ) - pts[j].2) ^ 2) := by
    exact_mod_cast hij_int
  have hclear : (((pts[i].1 : ℝ) - pts[j].1) ^ 2 + ((pts[i].2 : ℝ) - pts[j].2) ^ 2) * (q : ℝ) ^ 2 <
      4 * ((p : ℝ) * S) ^ 2 := by
    have h1 : (((pts[i].1 : ℝ) - pts[j].1) ^ 2 + ((pts[i].2 : ℝ) - pts[j].2) ^ 2) / (S : ℝ) ^ 2 <
        4 * (p : ℝ) ^ 2 / (q : ℝ) ^ 2 := by
      linarith [show (2 * ((p : ℝ) / q)) ^ 2 = 4 * (p : ℝ) ^ 2 / (q : ℝ) ^ 2 by ring]
    have h2 := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h1
    nlinarith
  linarith


private def pts_22 : List (ℤ × ℤ) := [
  (-99287, -11920),
  (-84558, -53384),
  (-94791, 31852),
  (-53457, -84512),
  (-58063, 3469),
  (-42050, -42014),
  (-71942, 69457),
  (-12006, -99276),
  (-37334, 42283),
  (-599, -56779),
  (-15336, -7049),
  (-35164, 93613),
  (31770, -94819),
  (4536, 55814),
  (39831, -39411),
  (27541, 2840),
  (8423, 99644),
  (69395, -72002),
  (46493, 42552),
  (71543, 2840),
  (50379, 86382),
  (93583, -35245),
  (90494, 42552)
]

theorem lower_22 : RadicalLowerBound 22 [(11, 1)] 50 :=
  lower_of_packing_list (S := 100000) (by decide) (by decide) pts_22 rfl (by decide) (by decide)


private def pts_23 : List (ℤ × ℤ) := [
  (-21498, -97661),
  (-60519, -79608),
  (21498, -97661),
  (-88352, -46838),
  (-17622, -54842),
  (60519, -79608),
  (-50275, -26870),
  (25373, -54842),
  (-99853, -5409),
  (88352, -46838),
  (15344, -13032),
  (-55497, 15807),
  (-92895, 37019),
  (58225, -16164),
  (-12668, 19586),
  (99853, -5409),
  (50222, 27459),
  (-68765, 72604),
  (-27699, 59868),
  (15935, 54158),
  (92895, 37019),
  (-10822, 99412),
  (68765, 72604),
  (31922, 94768)
]

theorem lower_23 : RadicalLowerBound 23 [(2149, 1)] 10000 :=
  lower_of_packing_list (S := 100000) (by decide) (by decide) pts_23 rfl (by decide) (by decide)


private def pts_24 : List (ℤ × ℤ) := [
  (-21040, 97761),
  (21040, 97761),
  (59395, 80450),
  (-73999, 67261),
  (-33081, 57441),
  (8999, 57441),
  (87231, 48894),
  (-95117, 30864),
  (46496, 38343),
  (-14219, 19825),
  (-56048, 15234),
  (76001, 8340),
  (24199, 2655),
  (-99393, -10999),
  (-9879, -22031),
  (-51708, -26622),
  (53704, -27348),
  (95759, -28813),
  (-86068, -50914),
  (21241, -54123),
  (-19914, -62897),
  (75427, -65656),
  (-57503, -81813),
  (41740, -90872),
  (462, -99974)
]

theorem lower_24 : RadicalLowerBound 24 [(2103, 1)] 10000 :=
  lower_of_packing_list (S := 100000) (by decide) (by decide) pts_24 rfl (by decide) (by decide)


private def pts_25 : List (ℤ × ℤ) := [
  (-44590, 89508),
  (-77037, 63759),
  (-4491, 99899),
  (-96266, 27069),
  (36379, 93148),
  (-23089, 54102),
  (-54846, 27504),
  (18296, 55880),
  (-98977, -14266),
  (71006, 70414),
  (-23167, 813),
  (-58164, -21349),
  (15921, 14525),
  (52924, 33146),
  (-84703, -53153),
  (94346, 33146),
  (8251, -26183),
  (-28503, -51232),
  (58261, -7933),
  (-55896, -82919),
  (99684, -7933),
  (10099, -67565),
  (46407, -47623),
  (-17498, -98457),
  (87862, -47742),
  (45523, -89037)
]

theorem lower_25 : RadicalLowerBound 25 [(2071, 1)] 10000 :=
  lower_of_packing_list (S := 100000) (by decide) (by decide) pts_25 rfl (by decide) (by decide)


end LeapsInBounds.Proofs.DiskCoveringPacking
