module

public import LeapsInBounds.Proofs.BookRamsey51031.CellDefs
public import LeapsInBounds.Proofs.BookRamseyGen.TightBridge

/-!
# R(B_5, B_10) <= 31: near-regular histograms, basic facts

Reference degree `14`, `delta_u = d_u - 14`, `sigma = ∑ delta`, `Q = ∑ delta^2`. For a graph of the cell:

* `rho5`: `rho_u = 2 - 2 delta_u - delta_u^2 + sigma - 2 ∑_{v ~ u} delta_v`;
* `rho_total`: `∑ rho = 62 + sigma - 3 Q`;
* `C5`: for a tight vertex `z` (degree `14`, `rho_z = 0`),
  `2 ∑_{u ~ z} D_uv = rho_v - 2 delta_v - delta_v^2 + 2 (3 delta_v + delta_v^2) A_zv`;
* `rho_lb`: if all degrees are in `12..15` and `z` is tight, then
  `rho_u >= 2 + delta_u - 2 [u tight] + 2 |delta_u| A_zu`;
* `tight_card`: then the number `t` of tight vertices satisfies `2 t >= 3 Q + |sigma + 2|`;
* `exists_tight`: if all degrees are in `12..15` and `Q > 0`, a tight vertex exists.

The identities are those of `BookRamseyGen.TightBridge` with `d0 = 14`, `c = 2`, `h = 4`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

theorem cardN : (Fintype.card (Fin Cell.N) : ℤ) = 31 := by simp [Cell.N]

theorem hc5 : ((CR : ℕ) : ℤ) + 2 * 2 = 2 * 4 := by decide

theorem hh5 : (2 : ℤ) * 4 = 2 * 14 + (CB : ℕ) + 2 - Fintype.card (Fin Cell.N) := by
  rw [cardN]; decide

/-- `Q = ∑ delta^2`. -/
def Qs : ℤ := ∑ u, dl G 14 u ^ 2

/-- The set of tight vertices. -/
def tightSet : Finset (Fin Cell.N) := univ.filter (fun u => Tight G 14 u)

theorem dl_deg (u : Fin Cell.N) : dl G 14 u = (G.degree u : ℤ) - 14 := by
  rw [dl, degree_card]

theorem rho5 (u : Fin Cell.N) :
    rhoAct G u = 2 - 2 * dl G 14 u - dl G 14 u ^ 2 + sgm G 14 - 2 * nbS G 14 u := by
  have h := rho_row G 14 2 4 hc5 hh5 u
  rw [cardN] at h
  linarith

theorem rho_total : ∑ u, rhoAct G u = 62 + sgm G 14 - 3 * Qs G := by
  rw [rhoAct_totalN]
  have p : ∀ u, fZ (G.degree u) = 2 + dl G 14 u - 3 * dl G 14 u ^ 2 := by
    intro u
    rw [dl_deg]
    have e1 : ((CR : ℕ) : ℤ) = 4 := by decide
    have e2 : ((CB : ℕ) : ℤ) = 9 := by decide
    have e3 : NV = 31 := by decide
    simp only [fZ, e1, e2, e3]
    ring
  simp only [p, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sgm, Qs]
  rw [cardN]
  ring

theorem rho_parity (u : Fin Cell.N) : rhoAct G u % 2 = dl G 14 u % 2 := by
  have h := rhoAct_mod G u
  have e1 : ((CR : ℕ) : ℤ) = 4 := by decide
  have e2 : ((CB : ℕ) : ℤ) = 9 := by decide
  have e3 : NV = 31 := by decide
  rw [parBit, e1, e2, e3] at h
  rw [dl_deg]
  omega

/-- The arithmetic behind `rho_lb`. -/
theorem lb_arith (d r S a : ℤ) (h1 : -2 ≤ d) (h2 : d ≤ 1) (ha : a = 0 ∨ a = 1) (nn : 0 ≤ r) (s0 : 0 ≤ S)
    (s1 : S ≤ r) (par : r % 2 = d % 2) (c : 2 * S = r - 2 * d - d ^ 2 + 2 * (3 * d + d ^ 2) * a)
    (nt : ¬ (d = 0 ∧ r = 0)) : 2 + d + 2 * |d| * a ≤ r := by
  have hd : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases hd with rfl | rfl | rfl | rfl <;> rcases ha with rfl | rfl <;> norm_num at c nt ⊢ <;> omega

section Valid
variable (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
  (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
include red blue

/-- The tight-vertex identity (C) for the cell. -/
theorem C5 {z : Fin Cell.N} (hz : Tight G 14 z) (v : Fin Cell.N) :
    2 * ∑ u, ar G z u * tdef G u v =
      rhoAct G v - 2 * dl G 14 v - dl G 14 v ^ 2 + 2 * (3 * dl G 14 v + dl G 14 v ^ 2) * ar G z v := by
  have h := tight_C G 14 2 4 hc5 hh5 z v (hz.row G 14 red blue) hz.1
  rw [cardN] at h
  linarith

/-- Lower bound on the row deficits, given one tight vertex `z`. -/
theorem rho_lb (hw : ∀ u, -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 1) {z : Fin Cell.N} (hz : Tight G 14 z)
    (u : Fin Cell.N) :
    2 + dl G 14 u - (if Tight G 14 u then 2 else 0) + 2 * |dl G 14 u| * ar G z u ≤ rhoAct G u := by
  have c := C5 G red blue hz u
  have s0 := nbD_nonneg G red blue z u
  have s1 := nbD_le G red blue z u
  have par := rho_parity G u
  have nn := rhoAct_nonneg G red blue u
  have tu : Tight G 14 u ↔ dl G 14 u = 0 ∧ rhoAct G u = 0 := by
    simp only [Tight, dl]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, b⟩
  obtain ⟨h1, h2⟩ := hw u
  by_cases t : Tight G 14 u
  · have t' := tu.mp t
    simp only [t, ite_true, t'.1, t'.2]
    norm_num
  · simp only [t, ite_false, sub_zero]
    rw [tu] at t
    exact lb_arith _ _ _ _ h1 h2 (ar_zero_or_one G z u) nn s0 s1 par c t

/-- With all degrees in `12..15`, the number of tight vertices satisfies `2 t >= 3 Q + |sigma + 2|`. -/
theorem tight_card (hw : ∀ u, -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 1) {z : Fin Cell.N} (hz : Tight G 14 z) :
    3 * Qs G + |sgm G 14 + 2| ≤ 2 * (#(tightSet G) : ℤ) := by
  have h := sum_le_sum (fun u (_ : u ∈ univ) => rho_lb G red blue hw hz u)
  rw [rho_total] at h
  have t1 : ∑ u, (if Tight G 14 u then (2 : ℤ) else 0) = 2 * (#(tightSet G) : ℤ) := by
    rw [tightSet, card_filter]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    split_ifs <;> simp
  have e1 : ∑ u, (2 + dl G 14 u - (if Tight G 14 u then 2 else 0) + 2 * |dl G 14 u| * ar G z u) =
      62 + sgm G 14 - 2 * (#(tightSet G) : ℤ) + 2 * ∑ u, |dl G 14 u| * ar G z u := by
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, t1, sgm, mul_assoc,
      ← mul_sum]
    rw [cardN]
    ring
  rw [e1] at h
  have rz := rho5 G z
  have dz : dl G 14 z = 0 := by simp [dl, hz.1]
  rw [hz.2, dz] at rz
  have e2 : |nbS G 14 z| ≤ ∑ u, |dl G 14 u| * ar G z u := by
    rw [nbS]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl (fun u _ => ?_)))
    rw [abs_mul, abs_of_nonneg (ar_nonneg' G z u), mul_comm]
  have e3 : sgm G 14 + 2 = 2 * nbS G 14 z := by linarith
  rw [e3, abs_mul, abs_two]
  linarith

/-- With all degrees in `12..15` and some degree different from `14`, a tight vertex exists. -/
theorem exists_tight (hw : ∀ u, -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 1) (hQ : 0 < Qs G) : ∃ z, Tight G 14 z := by
  by_contra hne
  have none : ∀ u, ¬ Tight G 14 u := fun u hu => hne ⟨u, hu⟩
  have lb : ∀ u, 2 + dl G 14 u - 2 * dl G 14 u ^ 2 ≤ rhoAct G u := by
    intro u
    have par := rho_parity G u
    have nn := rhoAct_nonneg G red blue u
    have t := none u
    have tu : Tight G 14 u ↔ dl G 14 u = 0 ∧ rhoAct G u = 0 := by
      simp only [Tight, dl]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, b⟩
    rw [tu] at t
    obtain ⟨h1, h2⟩ := hw u
    generalize dl G 14 u = d at *
    generalize rhoAct G u = r at *
    interval_cases d <;> norm_num at t ⊢ <;> omega
  have h := sum_le_sum (fun u (_ : u ∈ univ) => lb u)
  rw [rho_total] at h
  have e1 : ∑ u, (2 + dl G 14 u - 2 * dl G 14 u ^ 2) = 62 + sgm G 14 - 2 * Qs G := by
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sgm, Qs, mul_sum]
    rw [cardN]; ring
  rw [e1] at h
  linarith

/-- Lower bound on the row deficit of a vertex of degree other than `14`, given one tight vertex `z`. -/
theorem rho_lb' (hw : ∀ u, -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 1) {z : Fin Cell.N} (hz : Tight G 14 z)
    {u : Fin Cell.N} (hu : dl G 14 u ≠ 0) : 2 + dl G 14 u + 2 * |dl G 14 u| * ar G z u ≤ rhoAct G u := by
  have h := rho_lb G red blue hw hz u
  have t : ¬ Tight G 14 u := fun t => hu (by simp [dl, t.1])
  simpa only [t, ite_false, sub_zero] using h

/-- A vertex of degree `14` that is not tight has row deficit at least `2`. -/
theorem rho_ge_two {u : Fin Cell.N} (hu : dl G 14 u = 0) (t : ¬ Tight G 14 u) : 2 ≤ rhoAct G u := by
  have par := rho_parity G u
  have nn := rhoAct_nonneg G red blue u
  have ne : rhoAct G u ≠ 0 := fun e => t ⟨by simpa [dl, sub_eq_zero] using hu, e⟩
  rw [hu] at par
  omega

end Valid

/-- A sum of integers with a positive total has a positive term. -/
theorem exists_pos_of_sum_pos {ι : Type*} (s : Finset ι) (f : ι → ℤ) (h : 0 < ∑ i ∈ s, f i) :
    ∃ i ∈ s, 0 < f i := by
  by_contra hne
  exact absurd (sum_nonpos (fun i hi => not_lt.mp (fun h' => hne ⟨i, hi, h'⟩))) (not_le.mpr h)

/-! ## Neighbours by degree class -/

/-- The number of red neighbours of `u` with degree excess `d`. -/
def nbC (u : Fin Cell.N) (d : ℤ) : ℤ := ∑ x, ar G u x * (if dl G 14 x = d then 1 else 0)

/-- The number of vertices with degree excess `d`. -/
def clsN (d : ℤ) : ℤ := ∑ x : Fin Cell.N, (if dl G 14 x = d then (1 : ℤ) else 0)

theorem nbC_nonneg (u : Fin Cell.N) (d : ℤ) : 0 ≤ nbC G u d :=
  sum_nonneg (fun x _ => mul_nonneg (ar_nonneg' G u x) (by split_ifs <;> norm_num))

/-- A vertex is not its own neighbour, so `nbC u d <= clsN d - [delta_u = d]`. -/
theorem nbC_le (u : Fin Cell.N) (d : ℤ) : nbC G u d ≤ clsN G d - (if dl G 14 u = d then 1 else 0) := by
  have e : clsN G d - (if dl G 14 u = d then 1 else 0) =
      ∑ x, ((if dl G 14 x = d then (1 : ℤ) else 0) - (if x = u then (if dl G 14 u = d then 1 else 0) else 0)) := by
    simp only [clsN, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [e, nbC]
  apply sum_le_sum
  intro x _
  by_cases hx : x = u
  · subst hx; simp [ar_self]
  · have h1 := ar_le_one G u x
    simp only [hx, ite_false, sub_zero]
    split_ifs <;> linarith

/-- Double counting of red pairs between two degree classes. -/
theorem nbC_swap (a b : ℤ) :
    ∑ w, (if dl G 14 w = a then nbC G w b else 0) = ∑ x, (if dl G 14 x = b then nbC G x a else 0) := by
  have e1 : ∀ w, (if dl G 14 w = a then nbC G w b else 0) =
      ∑ x, (if dl G 14 w = a then (1 : ℤ) else 0) * ar G w x * (if dl G 14 x = b then 1 else 0) := by
    intro w; rw [nbC]; split_ifs <;> simp
  have e2 : ∀ x, (if dl G 14 x = b then nbC G x a else 0) =
      ∑ w, (if dl G 14 w = a then (1 : ℤ) else 0) * ar G w x * (if dl G 14 x = b then 1 else 0) := by
    intro x; rw [nbC]
    split_ifs
    · simp only [mul_one]; apply sum_congr rfl; intro w _; rw [ar_symm G x w]; ring
    · simp
  simp only [e1, e2]
  exact sum_comm

/-- With all degrees in `12..15`, the neighbour sum of the degree excesses splits by class. -/
theorem nbS_eq (hw : ∀ u, -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 1) (u : Fin Cell.N) :
    nbS G 14 u = nbC G u 1 - nbC G u (-1) - 2 * nbC G u (-2) := by
  simp only [nbS, nbC, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro x _
  obtain ⟨h1, h2⟩ := hw x
  generalize dl G 14 x = d at *
  interval_cases d <;> norm_num
  ring

/-- With all degrees in `12..15`, the neighbours of a vertex split into four classes. -/
theorem nbC_total (hw : ∀ u, -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 1) (u : Fin Cell.N) :
    nbC G u (-2) + nbC G u (-1) + nbC G u 0 + nbC G u 1 = degR G u := by
  simp only [nbC, degR, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  obtain ⟨h1, h2⟩ := hw x
  generalize dl G 14 x = d at *
  interval_cases d <;> norm_num

/-! ## Degree histograms -/

section Hist
variable (hv : List ℕ)
  (hcount : ∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = hv.getD i 0)
include hcount

theorem count_at (i : ℕ) (hi : i < 9) : #(univ.filter (fun u => G.degree u = 10 + i)) = hv.getD i 0 := by
  have h := hcount i (by simpa [vals] using hi)
  interval_cases i <;> simpa [vals] using h

/-- Sums over vertices of a function of the degree, by the histogram. -/
theorem hist_sum (hdeg : ∀ u, G.degree u ∈ vals) (g : ℕ → ℤ) :
    ∑ u, g (G.degree u) = ∑ i ∈ range 9, g (10 + i) * (hv.getD i 0 : ℤ) := by
  rw [sum_fiber (fun u => G.degree u) vals vals_nodup hdeg g]
  have c := count_at G hv hcount
  have c0 := c 0 (by norm_num)
  have c1 := c 1 (by norm_num)
  have c2 := c 2 (by norm_num)
  have c3 := c 3 (by norm_num)
  have c4 := c 4 (by norm_num)
  have c5 := c 5 (by norm_num)
  have c6 := c 6 (by norm_num)
  have c7 := c 7 (by norm_num)
  have c8 := c 8 (by norm_num)
  norm_num at c0 c1 c2 c3 c4 c5 c6 c7 c8
  simp only [vals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sum_range_succ, sum_range_zero,
    c0, c1, c2, c3, c4, c5, c6, c7, c8]
  norm_num
  ring

/-- If the histogram has no vertex of degree `10, 11, 16, 17, 18`, all degrees are in `12..15`. -/
theorem window (hdeg : ∀ u, G.degree u ∈ vals) (z0 : hv.getD 0 0 = 0) (z1 : hv.getD 1 0 = 0)
    (z6 : hv.getD 6 0 = 0) (z7 : hv.getD 7 0 = 0) (z8 : hv.getD 8 0 = 0) (u : Fin Cell.N) :
    -2 ≤ dl G 14 u ∧ dl G 14 u ≤ 1 := by
  rw [dl_deg]
  have pos : ∀ i < 9, G.degree u = 10 + i → 0 < hv.getD i 0 := by
    intro i hi e
    rw [← count_at G hv hcount i hi]
    exact card_pos.mpr ⟨u, by simp [e]⟩
  have hmem := hdeg u
  simp only [vals, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h
  · have := pos 0 (by norm_num) (by omega); omega
  · have := pos 1 (by norm_num) (by omega); omega
  · omega
  · omega
  · omega
  · omega
  · have := pos 6 (by norm_num) (by omega); omega
  · have := pos 7 (by norm_num) (by omega); omega
  · have := pos 8 (by norm_num) (by omega); omega

theorem sgm_hist (hdeg : ∀ u, G.degree u ∈ vals) :
    sgm G 14 = ∑ i ∈ range 9, (((10 + i : ℕ) : ℤ) - 14) * (hv.getD i 0 : ℤ) := by
  rw [← hist_sum G hv hcount hdeg (fun k => (k : ℤ) - 14)]
  simp only [sgm, dl_deg]

theorem Qs_hist (hdeg : ∀ u, G.degree u ∈ vals) :
    Qs G = ∑ i ∈ range 9, (((10 + i : ℕ) : ℤ) - 14) ^ 2 * (hv.getD i 0 : ℤ) := by
  rw [← hist_sum G hv hcount hdeg (fun k => ((k : ℤ) - 14) ^ 2)]
  simp only [Qs, dl_deg]

theorem clsN_hist (hdeg : ∀ u, G.degree u ∈ vals) (d : ℤ) :
    clsN G d = ∑ i ∈ range 9, (if ((10 + i : ℕ) : ℤ) - 14 = d then 1 else 0) * (hv.getD i 0 : ℤ) := by
  rw [← hist_sum G hv hcount hdeg (fun k => if (k : ℤ) - 14 = d then 1 else 0)]
  simp only [clsN, dl_deg]

end Hist

end LeapsInBounds.Proofs.BookRamsey51031
