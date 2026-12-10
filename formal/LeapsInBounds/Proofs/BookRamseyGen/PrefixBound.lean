module

public import LeapsInBounds.Proofs.BookRamseyGen.QPoly

/-!
# Prefix bounds for the quadratic histogram polynomial (ChatGPT (GPT-6.2))

AIRTIGHT VARIANT (drop-in replacement for `PrefixBound.lean`, same names): a node with `R > 0` and no open rows,
or with `R ≥ 2` and an empty (parity-filtered) pair list, is rejected outright (`qBound = 1`); such a node has no
completion. Every node rejected by the plain variant or by the parity-free test is rejected here.

The polynomial is `qPoly B P cls = Σ_p (2 B_p - P_pp) H_p + Σ_p Σ_q P_pq H_p H_q` (`= 2 Q(H)`), with
`B = q.qB`, `P = q.qP` from a checked table `q : QPoly` (`QPoly.lean`, `qPoly_nonpos`).

A node (`List (ℤ × ℤ × Bool)`: degree, lower count `L`, open flag; `qFit` is `RowFit`, restated here so
that this file can precede `EnvRows`) admits the counts `H = L + X` with `X ≥ 0` on the open rows and `Σ X = R`
(`qOpenR`). With `A_j = 2 a_j = 2 B_j + 2 Σ_i L_i P_ij`, `F = Σ_rows d L` and `m = min`:

* `R = 0`: `2Q(H) = 2Q(L)`;
* `R = 1`: `2Q(H) ≥ 2Q(L) + m_{j open} A_j`;
* `R = 2`: `4Q(H) ≥ 4Q(L) + 2 m (A_j + A_k + 2 P_jk)` over open `j, k` with `F + j + k` even (degree-sum parity);
* `R ≥ 3`: `4Q(H) ≥ 4Q(L) + R m_{j,k open} (A_j + A_k + 2 (R - 1) P_jk)` (`j = k` allowed).

The envelope comes from the exact identity (`pPair_id`)
`2 (R - 1) (2Q(H) - 2Q(L)) = Σ_{j,k} X_j (X_k - [j = k]) (A_j + A_k + 2 (R - 1) P_jk)`
with nonnegative integer weights summing to `R (R - 1)`. For `R = 2`, a pair of positive weight is the actual pair
of free degrees (`pWt_two`), so the degree-sum parity applies.

`qRej w nd` (the `w`-th polynomial of the cell, `qAt w`) also requires every row with `L ≠ 0` or open to lie in the
support. `qRej_sound` is stated in the graph context of `runSteps_sound`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen

open Finset

set_option linter.concreteInstances false

/-! ## The algebra over a finite index type -/

section PAlg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → ℤ) (P : ι → ι → ℤ)

/-- The doubled polynomial `2 Q(H)`. -/
def pQ2 (H : ι → ℤ) : ℤ := ∑ i, (2 * B i - P i i) * H i + ∑ i, ∑ j, P i j * H i * H j

/-- `A_j = 2 a_j = 2 B_j + 2 Σ_i L_i P_ij`. -/
def pAv (L : ι → ℤ) (j : ι) : ℤ := 2 * B j + 2 * ∑ i, L i * P i j

omit [DecidableEq ι] in
theorem pQ2_add (hP : ∀ i j, P i j = P j i) (L X : ι → ℤ) :
    pQ2 B P (fun i => L i + X i) =
      pQ2 B P L + (∑ j, (pAv B P L j - P j j) * X j + ∑ j, ∑ k, P j k * X j * X k) := by
  simp only [pQ2, pAv]
  have e0 : ∑ i, (2 * B i - P i i) * (L i + X i) = ∑ i, (2 * B i - P i i) * L i + ∑ i, (2 * B i - P i i) * X i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have e1 : ∑ i, ∑ j, P i j * (L i + X i) * (L j + X j) = ∑ i, ∑ j, P i j * L i * L j +
      ∑ i, ∑ j, P i j * L i * X j + ∑ i, ∑ j, P i j * X i * L j + ∑ i, ∑ j, P i j * X i * X j := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have cross : ∑ i, ∑ j, P i j * X i * L j = ∑ i, ∑ j, P i j * L i * X j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hP]; ring
  have e2 : ∑ j, (2 * B j + 2 * ∑ i, L i * P i j - P j j) * X j =
      ∑ j, (2 * B j - P j j) * X j + 2 * ∑ j, ∑ i, P i j * L i * X j := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j _
    have : ∑ i, P i j * L i * X j = (∑ i, L i * P i j) * X j := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have sc : ∑ j, ∑ i, P i j * L i * X j = ∑ i, ∑ j, P i j * L i * X j := sum_comm
  rw [e0, e1, cross, e2, sc]
  ring

/-- The pair weights `X_j (X_k - [j = k])`. -/
def pWt (X : ι → ℤ) (j k : ι) : ℤ := X j * (X k - if j = k then 1 else 0)

omit [Fintype ι] in
theorem pWt_nonneg (X : ι → ℤ) (hX : ∀ j, 0 ≤ X j) (j k : ι) : 0 ≤ pWt X j k := by
  unfold pWt
  split_ifs with e
  · subst e
    rcases (show X j = 0 ∨ 1 ≤ X j by have := hX j; omega) with h | h
    · rw [h]; norm_num
    · exact mul_nonneg (hX j) (by linarith)
  · rw [sub_zero]; exact mul_nonneg (hX j) (hX k)

theorem pWt_sum (X : ι → ℤ) (R : ℤ) (hR : ∑ j, X j = R) : ∑ j, ∑ k, pWt X j k = R * R - R := by
  have e : ∀ j, ∑ k, pWt X j k = X j * R - X j := by
    intro j
    simp only [pWt, mul_sub, sum_sub_distrib, ← mul_sum, hR]
    simp
  rw [sum_congr rfl fun j _ => e j, sum_sub_distrib, ← sum_mul, hR]

omit [Fintype ι] in
theorem pWt_pos (X : ι → ℤ) {j k : ι} (h : pWt X j k ≠ 0) : X j ≠ 0 ∧ X k ≠ 0 := by
  unfold pWt at h
  split_ifs at h with e
  · subst e
    exact ⟨fun h0 => h (by rw [h0]; ring), fun h0 => h (by rw [h0]; ring)⟩
  · rw [sub_zero] at h
    exact ⟨fun h0 => h (by rw [h0]; ring), fun h0 => h (by rw [h0]; ring)⟩

/-- For `Σ X = 2`, a pair of positive weight is the pair of free degrees. -/
theorem pWt_two (X : ι → ℤ) (hX : ∀ j, 0 ≤ X j) (hR : ∑ j, X j = 2) {j k : ι} (h : pWt X j k ≠ 0) (i : ι) :
    X i = (if i = j then 1 else 0) + (if i = k then 1 else 0) := by
  obtain ⟨xj, xk⟩ := pWt_pos X h
  have hY : ∀ i, 0 ≤ X i - (if i = j then 1 else 0) - (if i = k then 1 else 0) := by
    intro i
    have hi := hX i
    by_cases e : j = k
    · subst e
      have x1 : X j ≠ 1 := fun e1 => h (by unfold pWt; simp [e1])
      have := hX j
      by_cases ij : i = j
      · subst ij; simp; omega
      · simp [ij]; omega
    · by_cases ij : i = j
      · subst ij; simp [e]; omega
      · by_cases ik : i = k
        · subst ik; simp [ij]; omega
        · simp [ij, ik]; omega
  have sY : ∑ i, (X i - (if i = j then 1 else 0) - (if i = k then 1 else 0)) = 0 := by
    rw [sum_sub_distrib, sum_sub_distrib, hR]; simp
  have := (sum_eq_zero_iff_of_nonneg (fun i _ => hY i)).1 sY i (mem_univ i)
  linarith

/-- The exact identity behind the free-pair envelope. -/
theorem pPair_id (A : ι → ℤ) (X : ι → ℤ) (R : ℤ) (hR : ∑ j, X j = R) :
    2 * (R - 1) * (∑ j, (A j - P j j) * X j + ∑ j, ∑ k, P j k * X j * X k) =
      ∑ j, ∑ k, pWt X j k * (A j + A k + 2 * (R - 1) * P j k) := by
  have pt : ∀ j k, pWt X j k * (A j + A k + 2 * (R - 1) * P j k) =
      X j * A j * X k + A k * X k * X j + 2 * (R - 1) * (P j k * X j * X k) -
        (if j = k then X j * (A j + A k + 2 * (R - 1) * P j k) else 0) := by
    intro j k; unfold pWt; split_ifs <;> ring
  simp only [pt, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  have h1 : ∑ j, ∑ k, X j * A j * X k = R * ∑ j, A j * X j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [← mul_sum, hR]; ring
  have h2 : ∑ j, ∑ k, A k * X k * X j = R * ∑ j, A j * X j := by
    rw [sum_comm, mul_sum]; exact sum_congr rfl fun j _ => by rw [← mul_sum, hR]; ring
  have h3 : ∑ j, ∑ k, 2 * (R - 1) * (P j k * X j * X k) = 2 * (R - 1) * ∑ j, ∑ k, P j k * X j * X k := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [mul_sum]
  have h4 : ∑ j, X j * (A j + A j + 2 * (R - 1) * P j j) =
      2 * ∑ j, A j * X j + 2 * (R - 1) * ∑ j, P j j * X j := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have h5 : ∑ j, (A j - P j j) * X j = ∑ j, A j * X j - ∑ j, P j j * X j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3, h4, h5]
  ring

theorem pDiff_wt (A : ι → ℤ) (X : ι → ℤ) :
    ∑ j, (A j - P j j) * X j + ∑ j, ∑ k, P j k * X j * X k = ∑ j, A j * X j + ∑ j, ∑ k, pWt X j k * P j k := by
  have pt : ∀ j k, pWt X j k * P j k = P j k * X j * X k - (if j = k then P j k * X j else 0) := by
    intro j k; unfold pWt; split_ifs <;> ring
  simp only [pt, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  have : ∑ j, (A j - P j j) * X j = ∑ j, A j * X j - ∑ j, P j j * X j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [this]; ring

variable {B P}

/-- `R ≥ 2`: the free-pair envelope `R μ ≤ 2 D`, `μ` a lower bound on the pairs of positive weight. -/
theorem pEnv_two (A X : ι → ℤ) (R μ : ℤ) (hX : ∀ j, 0 ≤ X j) (hR : ∑ j, X j = R) (h2 : 2 ≤ R)
    (hμ : ∀ j k, pWt X j k ≠ 0 → μ ≤ A j + A k + 2 * (R - 1) * P j k) :
    R * μ ≤ 2 * (∑ j, (A j - P j j) * X j + ∑ j, ∑ k, P j k * X j * X k) := by
  have id := pPair_id P A X R hR
  have lo : μ * (R * R - R) ≤ ∑ j, ∑ k, pWt X j k * (A j + A k + 2 * (R - 1) * P j k) := by
    rw [← pWt_sum X R hR, mul_sum]
    apply sum_le_sum; intro j _
    rw [mul_sum]
    apply sum_le_sum; intro k _
    by_cases h0 : pWt X j k = 0
    · rw [h0]; ring_nf; rfl
    · have := hμ j k h0
      have := pWt_nonneg X hX j k
      nlinarith
  nlinarith

/-- `R = 1`: `μ ≤ D` for `μ ≤ A` on the support. -/
theorem pEnv_one (A X : ι → ℤ) (μ : ℤ) (hX : ∀ j, 0 ≤ X j) (hR : ∑ j, X j = 1)
    (hμ : ∀ j, X j ≠ 0 → μ ≤ A j) :
    μ ≤ ∑ j, (A j - P j j) * X j + ∑ j, ∑ k, P j k * X j * X k := by
  rw [pDiff_wt P A X]
  have ws := pWt_sum X 1 hR
  have z : ∀ j k, pWt X j k = 0 := by
    intro j k
    have nn := fun j k => pWt_nonneg X hX j k
    have inner : ∀ j, 0 ≤ ∑ k, pWt X j k := fun j => sum_nonneg fun k _ => nn j k
    have a := single_le_sum (fun j _ => inner j) (mem_univ j)
    have b := single_le_sum (fun k _ => nn j k) (mem_univ k)
    have := nn j k
    linarith
  simp only [z, zero_mul, sum_const_zero, add_zero]
  have : ∑ j, μ * X j ≤ ∑ j, A j * X j := by
    apply sum_le_sum; intro j _
    by_cases h0 : X j = 0
    · rw [h0]; ring_nf; rfl
    · have := hμ j h0; have := hX j; nlinarith
  rw [← mul_sum, hR, mul_one] at this
  exact this

omit [DecidableEq ι] in
/-- `R = 0`: no change. -/
theorem pEnv_zero (A X : ι → ℤ) (hX : ∀ j, 0 ≤ X j) (hR : ∑ j, X j = 0) :
    ∑ j, (A j - P j j) * X j + ∑ j, ∑ k, P j k * X j * X k = 0 := by
  have z : ∀ j, X j = 0 := fun j => (sum_eq_zero_iff_of_nonneg (fun j _ => hX j)).1 hR j (mem_univ j)
  simp [z]

end PAlg

/-! ## Lists of classes and rows -/

theorem pSumL {α : Type*} (z : List α) (f : α → ℤ) : (z.map f).sum = ∑ i : Fin z.length, f z[i] :=
  (Fin.sum_univ_fun_getElem z f).symm

theorem qPoly_fin (B : ℤ → ℤ) (P : ℤ → ℤ → ℤ) {α : Type*} (z : List α) (g : α → ℤ × ℤ) :
    qPoly B P (z.map g) = pQ2 (fun i : Fin z.length => B (g z[i]).1) (fun i j => P (g z[i]).1 (g z[j]).1)
      (fun i => (g z[i]).2) := by
  simp only [qPoly, pQ2, List.map_map, Function.comp_def, pSumL]

/-- A node row and a real class (`RowFit`, restated). -/
def qFit (r : ℤ × ℤ × Bool) (p : ℤ × ℤ) : Prop :=
  r.1 = p.1 ∧ 0 ≤ r.2.1 ∧ r.2.1 ≤ p.2 ∧ (r.2.2 = false → p.2 = r.2.1)

/-- The minimum of a list (`0` for the empty list). -/
def qMin : List ℤ → ℤ
  | [] => 0
  | [a] => a
  | a :: b :: l => min a (qMin (b :: l))

theorem qMin_le : ∀ (l : List ℤ) (x : ℤ), x ∈ l → qMin l ≤ x
  | [], _, h => by simp at h
  | [a], x, h => by simp only [List.mem_singleton] at h; simp [qMin, h]
  | a :: b :: l, x, h => by
    simp only [qMin]
    rcases List.mem_cons.mp h with e | h'
    · rw [e]; exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (qMin_le (b :: l) x h')

theorem qFit_zip : ∀ (nd : List (ℤ × ℤ × Bool)) (cls : List (ℤ × ℤ)), List.Forall₂ qFit nd cls →
    ∀ x ∈ nd.zip cls, qFit x.1 x.2
  | [], [], _ => by simp
  | r :: nd, p :: cls, h => by
    rcases List.forall₂_cons.mp h with ⟨h1, h2⟩
    intro x hx
    simp only [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h1
    · exact qFit_zip nd cls h2 x hx
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

variable [Cell]

/-- The open vertices `R = N - Σ L`. -/
def qOpenR (nd : List (ℤ × ℤ × Bool)) : ℤ := NV - (nd.map fun r => r.2.1).sum

/-- `A_d = 2 B_d + 2 Σ_rows L P(row, d)`. -/
def qARow (B : ℤ → ℤ) (P : ℤ → ℤ → ℤ) (nd : List (ℤ × ℤ × Bool)) (d : ℤ) : ℤ :=
  2 * B d + 2 * (nd.map fun s => s.2.1 * P s.1 d).sum

/-- The pair values over the open rows (`par`: only pairs with `F + j + k` even). -/
def qPairs (P : ℤ → ℤ → ℤ) (as : List (ℤ × ℤ)) (R F : ℤ) (par : Bool) : List ℤ :=
  as.flatMap fun x => (as.filter fun y => !par || decide ((F + x.1 + y.1) % 2 = 0)).map fun y =>
    x.2 + y.2 + 2 * (R - 1) * P x.1 y.1

/-- The lower bound of a node (doubled; doubled again for `R ≥ 2`). -/
def qBound (B : ℤ → ℤ) (P : ℤ → ℤ → ℤ) (nd : List (ℤ × ℤ × Bool)) : ℤ :=
  let R := qOpenR nd
  let as := (nd.filter fun r => r.2.2).map fun r => (r.1, qARow B P nd r.1)
  let L2 := qPoly B P (nd.map fun r => (r.1, r.2.1))
  let F := (nd.map fun r => r.1 * r.2.1).sum
  if R ≤ 0 then L2
  else if as.isEmpty then 1
  else if R = 1 then L2 + qMin (as.map Prod.snd)
  else if (qPairs P as R F (decide (R = 2))).isEmpty then 1
  else 2 * L2 + R * qMin (qPairs P as R F (decide (R = 2)))

/-- The node rejection: the bound is positive. -/
def qRejBP (B : ℤ → ℤ) (P : ℤ → ℤ → ℤ) (nd : List (ℤ × ℤ × Bool)) : Bool := decide (0 < qBound B P nd)

/-- A node rejected by `qRejBP` admits no fitting class list with `qPoly ≤ 0` and even degree sum. -/
theorem qRejBP_sound (B : ℤ → ℤ) (P : ℤ → ℤ → ℤ) (hP : ∀ d e, P d e = P e d) (nd : List (ℤ × ℤ × Bool))
    (cls : List (ℤ × ℤ)) (hfit : List.Forall₂ qFit nd cls) (hN : (cls.map Prod.snd).sum = NV)
    (hpar : (cls.map fun p => p.1 * p.2).sum % 2 = 0) (hQ : qPoly B P cls ≤ 0) : qRejBP B P nd = false := by
  have hlen := hfit.length_eq
  have hfst : (nd.zip cls).map Prod.fst = nd := List.map_fst_zip (by omega)
  have hsnd : (nd.zip cls).map Prod.snd = cls := List.map_snd_zip (by omega)
  have hall := qFit_zip nd cls hfit
  generalize nd.zip cls = z at hfst hsnd hall
  subst hfst hsnd
  have rf : ∀ i : Fin z.length, qFit z[i].1 z[i].2 := fun i => hall _ (List.getElem_mem _)
  set d : Fin z.length → ℤ := fun i => z[i].1.1 with hd
  set L : Fin z.length → ℤ := fun i => z[i].1.2.1 with hL
  set H : Fin z.length → ℤ := fun i => z[i].2.2 with hH
  set X : Fin z.length → ℤ := fun i => H i - L i with hXd
  have hX : ∀ j, 0 ≤ X j := fun j => by simp only [hXd, hH, hL]; have := (rf j).2.2.1; linarith
  have hXo : ∀ j, X j ≠ 0 → z[j].1.2.2 = true := by
    intro j h
    by_contra c
    have := (rf j).2.2.2 (by simpa using c)
    exact h (by simp only [hXd, hH, hL]; rw [this]; ring)
  have dd : ∀ i : Fin z.length, z[i].2.1 = d i := fun i => (rf i).1.symm
  have eH : qPoly B P (z.map Prod.snd) = pQ2 (fun i => B (d i)) (fun i j => P (d i) (d j)) H := by
    rw [qPoly_fin B P z Prod.snd]
    simp only [dd]
    rfl
  have eL : qPoly B P ((z.map Prod.fst).map fun r => (r.1, r.2.1)) =
      pQ2 (fun i => B (d i)) (fun i j => P (d i) (d j)) L := by
    rw [List.map_map]
    exact qPoly_fin B P z _
  have eA : ∀ j, qARow B P (z.map Prod.fst) (d j) = pAv (fun i => B (d i)) (fun i j => P (d i) (d j)) L j := by
    intro j
    simp only [qARow, pAv, List.map_map, Function.comp_def, pSumL]
    rfl
  have hsum : ∑ j, X j = qOpenR (z.map Prod.fst) := by
    simp only [qOpenR, List.map_map, Function.comp_def, pSumL] at hN ⊢
    rw [← hN]
    simp only [hXd, hH, hL, sum_sub_distrib]
  have hF : (z.map Prod.snd).map (fun p => p.1 * p.2) = z.map fun x => x.2.1 * x.2.2 := by
    rw [List.map_map]; rfl
  have hpar' : (∑ i, d i * L i + ∑ i, d i * X i) % 2 = 0 := by
    rw [hF, pSumL] at hpar
    rw [← sum_add_distrib]
    have : ∀ i, z[i].2.1 * z[i].2.2 = d i * L i + d i * X i := fun i => by
      rw [dd i]; simp only [hXd, hH, hL]; ring
    simp only [this] at hpar
    exact hpar
  have eF : ((z.map Prod.fst).map fun r => r.1 * r.2.1).sum = ∑ i, d i * L i := by
    rw [List.map_map, pSumL]; rfl
  have hHX : H = fun i => L i + X i := by funext i; simp only [hXd]; ring
  have hP' : ∀ i j, (fun i j => P (d i) (d j)) i j = (fun i j => P (d i) (d j)) j i := fun i j => hP _ _
  have add := pQ2_add (fun i => B (d i)) (fun i j => P (d i) (d j)) hP' L X
  rw [← hHX, ← eH] at add
  have memo : ∀ j, X j ≠ 0 →
      (d j, qARow B P (z.map Prod.fst) (d j)) ∈
        ((z.map Prod.fst).filter fun r => r.2.2).map fun r => (r.1, qARow B P (z.map Prod.fst) r.1) := by
    intro j h
    exact List.mem_map.2 ⟨z[j].1, List.mem_filter.2 ⟨List.mem_map.2 ⟨z[j], List.getElem_mem _, rfl⟩,
      by simpa using hXo j h⟩, rfl⟩
  unfold qRejBP
  rw [decide_eq_false_iff_not, not_lt]
  unfold qBound
  simp only
  rw [eL, eF, ← hsum]
  set A := pAv (fun i => B (d i)) (fun i j => P (d i) (d j)) L with hA
  -- every pair of positive weight is in the pair list
  have memp : ∀ j k, pWt X j k ≠ 0 →
      qARow B P (z.map Prod.fst) (d j) + qARow B P (z.map Prod.fst) (d k) +
          2 * (∑ j, X j - 1) * P (d j) (d k) ∈
        qPairs P (((z.map Prod.fst).filter fun r => r.2.2).map fun r =>
          (r.1, qARow B P (z.map Prod.fst) r.1)) (∑ j, X j) (∑ i, d i * L i) (decide (∑ j, X j = 2)) := by
    intro j k hjk
    obtain ⟨xj, xk⟩ := pWt_pos X hjk
    refine List.mem_flatMap.2 ⟨_, memo j xj, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨memo k xk, ?_⟩, rfl⟩⟩
    by_cases r2 : ∑ j, X j = 2
    · have pt := pWt_two X hX r2 hjk
      have sdx : ∑ i, d i * X i = d j + d k := by
        simp only [pt, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ,
          ↓reduceIte]
      rw [sdx] at hpar'
      simp only [r2, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]
      omega
    · simp [r2]
  split_ifs with h0 hE h1 hP2
  · have r0 : ∑ j, X j = 0 := by have := sum_nonneg fun j (_ : j ∈ univ) => hX j; omega
    have := pEnv_zero (P := fun i j => P (d i) (d j)) A X hX r0
    linarith
  · -- `R > 0` with no open rows: impossible
    exfalso
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, X j ≠ 0 by omega)
    rw [List.isEmpty_iff] at hE
    have := memo j hj
    rw [hE] at this
    simp at this
  · have := pEnv_one (P := fun i j => P (d i) (d j)) A X
      (qMin ((((z.map Prod.fst).filter fun r => r.2.2).map fun r =>
        (r.1, qARow B P (z.map Prod.fst) r.1)).map Prod.snd)) hX h1
      (fun j h => by
        rw [← eA j]
        exact qMin_le _ _ (List.mem_map.2 ⟨_, memo j h, rfl⟩))
    linarith
  · -- `R ≥ 2` with an empty pair list: impossible
    exfalso
    have ws := pWt_sum X (∑ j, X j) rfl
    have r2 : 2 ≤ ∑ j, X j := by omega
    have nz : ∑ j, ∑ k, pWt X j k ≠ 0 := by rw [ws]; nlinarith
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero nz
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hj
    rw [List.isEmpty_iff] at hP2
    have := memp j k hk
    rw [hP2] at this
    simp at this
  · have h2 : 2 ≤ ∑ j, X j := by omega
    have := pEnv_two (P := fun i j => P (d i) (d j)) A X (∑ j, X j)
      (qMin (qPairs P (((z.map Prod.fst).filter fun r => r.2.2).map fun r =>
        (r.1, qARow B P (z.map Prod.fst) r.1)) (∑ j, X j) (∑ i, d i * L i) (decide (∑ j, X j = 2))))
      hX rfl h2
      (fun j k hjk => by
        rw [← eA j, ← eA k]
        exact qMin_le _ _ (memp j k hjk))
    linarith

/-- The support condition: every row with `L ≠ 0` or open has its degree in `ds`. -/
def qSupp (ds : List ℤ) (nd : List (ℤ × ℤ × Bool)) : Bool :=
  nd.all fun r => (decide (r.2.1 = 0) && !r.2.2) || ds.contains r.1

omit [Cell] in
theorem qSupp_cls (ds : List ℤ) (nd : List (ℤ × ℤ × Bool)) (cls : List (ℤ × ℤ))
    (hfit : List.Forall₂ qFit nd cls) (h : qSupp ds nd = true) : ∀ p ∈ cls, p.2 ≠ 0 → p.1 ∈ ds := by
  intro p hp hp0
  have hlen := hfit.length_eq
  have hsnd : (nd.zip cls).map Prod.snd = cls := List.map_snd_zip (by omega)
  rw [← hsnd] at hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  have hf := qFit_zip nd cls hfit x hx
  have hr : x.1 ∈ nd := (List.of_mem_zip hx).1
  have := List.all_eq_true.1 h x.1 hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_iff_mem] at this
  rcases this with ⟨z0, cl⟩ | m
  · exact absurd (by rw [hf.2.2.2 cl, z0]) hp0
  · rw [← hf.1]; exact m

/-- The node test for a polynomial table: support condition and positive bound. -/
def qRejQ (q : QPoly) (nd : List (ℤ × ℤ × Bool)) : Bool := qSupp q.ds nd && qRejBP q.qB q.qP nd

/-- The `w`-th polynomial of the cell as a node test (step code `1000 w + 300`). -/
def qRej [QSet] (w : ℕ) (nd : List (ℤ × ℤ × Bool)) : Bool := qRejQ (qAt w) nd

/-- The handshake parity on `Fin N`. -/
theorem degR_sum_even (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] : (∑ u, degR G u) % 2 = 0 := by
  have e : ∑ u, degR G u = 2 * ∑ u, ∑ w, (if u < w then ar G u w else 0) := by
    have pt : ∀ u w, ar G u w = (if u < w then ar G u w else 0) + (if w < u then ar G w u else 0) := by
      intro u w
      rcases lt_trichotomy u w with h | h | h
      · simp [h, not_lt.2 h.le]
      · subst h; simp [ar]
      · simp [h, not_lt.2 h.le, ar, G.adj_comm]
    simp only [degR]
    rw [sum_congr rfl fun u _ => sum_congr rfl fun w _ => pt u w]
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun u w => if w < u then ar G w u else 0)]
    ring
  rw [e]; omega

section QSound

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include hnd hmem hcnt red blue in
/-- The node test is sound for the classes of every graph of the cell. -/
theorem qRejQ_sound (q : QPoly) (hq : q.ok = true) (nd : List (ℤ × ℤ × Bool)) (hfit : List.Forall₂ qFit nd cls) :
    qRejQ q nd = false := by
  unfold qRejQ
  cases hs : qSupp q.ds nd
  · rfl
  · simp only [Bool.true_and]
    have hS := qSupp_cls q.ds nd cls hfit hs
    have hQ := qPoly_nonpos G cls hnd hmem hcnt red blue q hq hS
    have hN : (cls.map Prod.snd).sum = NV := by
      have := wfiber1 G cls hnd hmem hcnt (fun _ => 1)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      simpa [NV] using this.symm
    have hpar : (cls.map fun p => p.1 * p.2).sum % 2 = 0 := by
      have := wfiber1 G cls hnd hmem hcnt (fun d => d)
      have ev := degR_sum_even G
      rw [this] at ev
      have e : (cls.map fun p => p.2 * p.1) = cls.map fun p => p.1 * p.2 :=
        List.map_congr_left fun p _ => mul_comm _ _
      rw [e] at ev
      exact ev
    exact qRejBP_sound q.qB q.qP (QPoly.qP_symm q) nd cls hfit hN hpar hQ

include hnd hmem hcnt red blue in
/-- `qRej w` is sound for the classes of every graph of the cell. -/
theorem qRej_sound [QSet] (w : ℕ) (nd : List (ℤ × ℤ × Bool)) (hfit : List.Forall₂ qFit nd cls) :
    qRej w nd = false :=
  qRejQ_sound G cls hnd hmem hcnt red blue (qAt w) (qAt_ok w) nd hfit

end QSound

end LeapsInBounds.Proofs.BookRamseyGen
