module

public import LeapsInBounds.Proofs.BookRamseyGen.SumRows

/-!
# Book Ramsey cells: a quadratic in the class counts (the summed rooted inequality as a polynomial)

Fix multipliers `μ_d` (`Mul7`) for the degrees `d` of a support `S`. Summing the rooted inequalities (`sum_root`) over all
roots and pairing the two orientations of every pair (`sumCheckF`) gives, for every graph of the cell whose degrees
all lie in `S`, `Q(h) = Σ_{i,j} h_i h_j a_ij + Σ_i h_i b_i ≤ 0`, where `h` are the class sizes and
`a_ij = z_ij - r_i f(j) - r_j f(i)`, `b_i = -z_ii - 2 c_i` with `z` the pair minima over the plain states (`pairLo`),
`f = fZ` and `rhs_i(T) = c_i + r_i T` (`q2_nonpos`).

The table `(a, b)` is data checked once per polynomial (`QPoly.ok`); a node test then only reads it. The
polynomial form of the summed inequality is due to ChatGPT (GPT-6.2); formalised and checked here.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- A polynomial: support, multipliers, and the table `a` (rows and columns in the order of `ds`) and `b`. -/
structure QPoly where
  ds : List ℤ
  ms : List (ℤ × Mul7)
  A : List (List ℤ)
  b : List ℤ

def QPoly.a (q : QPoly) (i j : ℤ) : ℤ := (q.A.getD (q.ds.idxOf i) []).getD (q.ds.idxOf j) 0
def QPoly.bb (q : QPoly) (i : ℤ) : ℤ := q.b.getD (q.ds.idxOf i) 0

/-- The constant of `rhsS`: `rhsS μ T i = cQ μ i + μ.r * T`. -/
def cQ (μ : Mul7) (i : ℤ) : ℤ := μ.al * i + μ.p * fRs i + μ.q * gBs i - μ.r * (fRs i + gBs i)

theorem rhsS_cQ (μ : Mul7) (T i : ℤ) : rhsS μ T i = cQ μ i + μ.r * T := by
  simp only [rhsS, cQ]; ring

omit [Cell] in
theorem rngQ8_symm [Cell] (i j a : ℤ) : rngQ8 i j a = rngQ8 j i a := by
  have hl : loQ8 i j a = loQ8 j i a := by unfold loQ8; rw [add_comm i j]
  have hh : hiQ8 i j a = hiQ8 j i a := by
    unfold hiQ8; rw [add_comm i j]; split_ifs
    · rw [min_left_comm]
    · rw [min_left_comm]
  unfold rngQ8; rw [hl, hh]

/-- The pair minima over the plain states are symmetric. -/
theorem pairLo_symm (ms : List (ℤ × Mul7)) (i j : ℤ) : pairLo ms okAll i j = pairLo ms okAll j i := by
  have hs : statesS okAll i j = statesS okAll j i := by
    unfold statesS; rw [rngQ8_symm i j 0, rngQ8_symm i j 1]; rfl
  unfold pairLo
  rw [hs]
  congr 2
  apply List.map_congr_left; intro s _; ring

/-- The table is the one of the multipliers (pair minima for `i ≤ j`, the rest by symmetry). -/
def QPoly.ok (q : QPoly) : Bool :=
  q.ms.all (fun e => e.2.ok) &&
    q.ds.all (fun i => decide (q.bb i = -pairLo q.ms okAll i i - 2 * cQ (mulOf q.ms i) i) &&
      q.ds.all (fun j => if i ≤ j then
        decide (q.a i j = pairLo q.ms okAll i j - (mulOf q.ms i).r * fZ j - (mulOf q.ms j).r * fZ i)
      else decide (q.a i j = q.a j i)))

/-- A double sum over a list. -/
def dsum {α : Type} (l : List α) (f : α → α → ℤ) : ℤ := (l.map (fun p => (l.map (fun p' => f p p')).sum)).sum

/-- The polynomial at the classes `cls` (degree, size). -/
def q2 (q : QPoly) (cls : List (ℤ × ℤ)) : ℤ :=
  dsum cls (fun p p' => p.2 * p'.2 * q.a p.1 p'.1) + (cls.map (fun p => p.2 * q.bb p.1)).sum

omit [Cell] in
theorem sum_map_sub' {α : Type} (l : List α) (f g : α → ℤ) :
    (l.map (fun a => f a - g a)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

omit [Cell] in
theorem sum_map_neg' {α : Type} (l : List α) (f : α → ℤ) : (l.map (fun a => -f a)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

omit [Cell] in
theorem sum_swap {α β : Type} (l : List α) (m : List β) (f : α → β → ℤ) :
    (l.map (fun a => (m.map (fun b => f a b)).sum)).sum = (m.map (fun b => (l.map (fun a => f a b)).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]

omit [Cell] in
theorem dsum_comm {α : Type} (l : List α) (f : α → α → ℤ) : dsum l f = dsum l (fun p p' => f p' p) := by
  unfold dsum; exact sum_swap l l f

omit [Cell] in
theorem dsum_add {α : Type} (l : List α) (f g : α → α → ℤ) : dsum l (fun p p' => f p p' + g p p') = dsum l f + dsum l g := by
  unfold dsum; simp only [List.sum_map_add]

omit [Cell] in
theorem dsum_congr {α : Type} (l : List α) (f g : α → α → ℤ) (h : ∀ p ∈ l, ∀ p' ∈ l, f p p' = g p p') :
    dsum l f = dsum l g := by
  unfold dsum
  congr 1; apply List.map_congr_left; intro p hp
  congr 1; apply List.map_congr_left; intro p' hp'
  exact h p hp p' hp'

section Sound
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include hnd hmem hcnt red blue in
/-- The polynomial is nonpositive on every graph of the cell whose degrees lie in the support. -/
theorem q2_nonpos (q : QPoly) (hq : q.ok = true) (hS : ∀ p ∈ cls, p.2 ≠ 0 → p.1 ∈ q.ds) : q2 q cls ≤ 0 := by
  by_contra hpos
  push Not at hpos
  simp only [QPoly.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hq
  obtain ⟨hms, htab0⟩ := hq
  have htab : ∀ i ∈ q.ds, q.bb i = -pairLo q.ms okAll i i - 2 * cQ (mulOf q.ms i) i ∧
      ∀ j ∈ q.ds, q.a i j = pairLo q.ms okAll i j - (mulOf q.ms i).r * fZ j - (mulOf q.ms j).r * fZ i := by
    intro i hi
    refine ⟨(htab0 i hi).1, fun j hj => ?_⟩
    have h1 := (htab0 i hi).2 j hj
    by_cases hij : i ≤ j
    · simpa [hij] using h1
    · have h2 := (htab0 j hj).2 i hi
      simp only [hij, ↓reduceIte, decide_eq_true_eq] at h1
      simp only [show j ≤ i by omega, ↓reduceIte, decide_eq_true_eq] at h2
      rw [h1, h2, pairLo_symm]; ring
  apply sumCheckF_sound G cls hnd hmem hcnt red blue okAll (fun _ _ _ => rfl) q.ms
  simp only [sumCheckF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hms, ?_⟩
  set r : ℤ → ℤ := fun d => (mulOf q.ms d).r with hr
  have hpair : ∀ p ∈ cls, ∀ p' ∈ cls, p.2 * p'.2 * pairLo q.ms okAll p.1 p'.1 =
      p.2 * p'.2 * q.a p.1 p'.1 + p.2 * p'.2 * (r p.1 * fZ p'.1) + p.2 * p'.2 * (r p'.1 * fZ p.1) := by
    intro p hp p' hp'
    by_cases h0 : p.2 = 0
    · simp [h0]
    by_cases h1 : p'.2 = 0
    · simp [h1]
    rw [(htab p.1 (hS p hp h0)).2 p'.1 (hS p' hp' h1)]
    simp only [hr]; ring
  have hdiag : ∀ p ∈ cls, p.2 * pairLo q.ms okAll p.1 p.1 = -(p.2 * q.bb p.1) - 2 * (p.2 * cQ (mulOf q.ms p.1) p.1) := by
    intro p hp
    by_cases h0 : p.2 = 0
    · simp [h0]
    rw [(htab p.1 (hS p hp h0)).1]; ring
  -- the right side
  have eR : (cls.map (fun pr => pr.2 * ((cls.map (fun pq => pq.2 * pairLo q.ms okAll pr.1 pq.1)).sum -
      pairLo q.ms okAll pr.1 pr.1))).sum =
      dsum cls (fun p p' => p.2 * p'.2 * q.a p.1 p'.1) + dsum cls (fun p p' => p.2 * p'.2 * (r p.1 * fZ p'.1)) +
        dsum cls (fun p p' => p.2 * p'.2 * (r p'.1 * fZ p.1)) + (cls.map (fun p => p.2 * q.bb p.1)).sum +
        2 * (cls.map (fun p => p.2 * cQ (mulOf q.ms p.1) p.1)).sum := by
    have e1 : ∀ pr ∈ cls, pr.2 * ((cls.map (fun pq => pq.2 * pairLo q.ms okAll pr.1 pq.1)).sum -
        pairLo q.ms okAll pr.1 pr.1) = (cls.map (fun pq => pr.2 * pq.2 * pairLo q.ms okAll pr.1 pq.1)).sum -
          pr.2 * pairLo q.ms okAll pr.1 pr.1 := by
      intro pr _
      rw [mul_sub, ← List.sum_map_mul_left]
      congr 2; apply List.map_congr_left; intro pq _; ring
    rw [List.map_congr_left e1, sum_map_sub']
    rw [List.map_congr_left (fun pr hpr => hdiag pr hpr)]
    have e2 : (cls.map (fun pr => (cls.map (fun pq => pr.2 * pq.2 * pairLo q.ms okAll pr.1 pq.1)).sum)).sum =
        dsum cls (fun p p' => p.2 * p'.2 * q.a p.1 p'.1 + p.2 * p'.2 * (r p.1 * fZ p'.1) +
          p.2 * p'.2 * (r p'.1 * fZ p.1)) := dsum_congr cls _ _ hpair
    rw [e2, dsum_add, dsum_add]
    simp only [sum_map_sub', sum_map_neg', List.sum_map_mul_left]
    ring
  -- the left side
  have eL : 2 * (cls.map (fun pr => pr.2 * rhsS (mulOf q.ms pr.1) (totS cls) pr.1)).sum =
      2 * (cls.map (fun p => p.2 * cQ (mulOf q.ms p.1) p.1)).sum +
        dsum cls (fun p p' => p.2 * p'.2 * (r p.1 * fZ p'.1)) +
        dsum cls (fun p p' => p.2 * p'.2 * (r p'.1 * fZ p.1)) := by
    have sw : dsum cls (fun p p' => p.2 * p'.2 * (r p'.1 * fZ p.1)) =
        dsum cls (fun p p' => p.2 * p'.2 * (r p.1 * fZ p'.1)) := by
      rw [dsum_comm]; apply dsum_congr; intro p _ p' _; ring
    rw [sw]
    have e3 : (cls.map (fun pr => pr.2 * rhsS (mulOf q.ms pr.1) (totS cls) pr.1)).sum =
        (cls.map (fun p => p.2 * cQ (mulOf q.ms p.1) p.1)).sum +
          dsum cls (fun p p' => p.2 * p'.2 * (r p.1 * fZ p'.1)) := by
      unfold dsum
      rw [← List.sum_map_add]
      congr 1; apply List.map_congr_left; intro p _
      rw [rhsS_cQ, totS, mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 1; congr 1; apply List.map_congr_left; intro p' _
      simp only [hr]; ring
    rw [e3]; ring
  rw [eR, eL]
  unfold q2 at hpos
  linarith

end Sound

/-! ## The interface of the prefix bound -/

/-- The doubled polynomial `2 Q(H) = Σ_d (2 B_d - P_dd) H_d + Σ_d Σ_e P_de H_d H_e` with constants by degree. -/
def qPoly (B : ℤ → ℤ) (P : ℤ → ℤ → ℤ) (cls : List (ℤ × ℤ)) : ℤ :=
  (cls.map fun p => (2 * B p.1 - P p.1 p.1) * p.2).sum + (cls.map fun p => (cls.map fun q => P p.1 q.1 * p.2 * q.2).sum).sum

/-- The constants of a table: `B_d = b_d + a_dd`, `P = a + aᵀ` (symmetric by construction). -/
def QPoly.qB (q : QPoly) (d : ℤ) : ℤ := q.bb d + q.a d d
def QPoly.qP (q : QPoly) (d e : ℤ) : ℤ := q.a d e + q.a e d

omit [Cell] in
theorem QPoly.qP_symm (q : QPoly) (d e : ℤ) : q.qP d e = q.qP e d := by unfold QPoly.qP; ring

omit [Cell] in
theorem qPoly_eq (q : QPoly) (cls : List (ℤ × ℤ)) : qPoly q.qB q.qP cls = 2 * q2 q cls := by
  unfold qPoly q2 QPoly.qB QPoly.qP
  have e1 : (cls.map fun p => (cls.map fun q' => (q.a p.1 q'.1 + q.a q'.1 p.1) * p.2 * q'.2).sum).sum =
      2 * dsum cls (fun p p' => p.2 * p'.2 * q.a p.1 p'.1) := by
    have : dsum cls (fun p p' => p.2 * p'.2 * q.a p'.1 p.1) = dsum cls (fun p p' => p.2 * p'.2 * q.a p.1 p'.1) := by
      rw [dsum_comm]; apply dsum_congr; intros; ring
    rw [two_mul]; nth_rewrite 2 [← this]; rw [← dsum_add]
    unfold dsum; congr 1; apply List.map_congr_left; intro p _; congr 1; apply List.map_congr_left; intros; ring
  rw [e1, mul_add, ← List.sum_map_mul_left]
  have e2 : (cls.map fun p => (2 * (q.bb p.1 + q.a p.1 p.1) - (q.a p.1 p.1 + q.a p.1 p.1)) * p.2).sum =
      (cls.map fun p => 2 * (p.2 * q.bb p.1)).sum := by
    congr 1; apply List.map_congr_left; intros; ring
  rw [e2]; ring

section Iface
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include hnd hmem hcnt red blue in
/-- The graph lemma for the prefix bound: `2 Q(H) ≤ 0` for the classes of every graph of the cell whose nonempty
classes lie in the support. -/
theorem qPoly_nonpos (q : QPoly) (hq : q.ok = true) (hS : ∀ p ∈ cls, p.2 ≠ 0 → p.1 ∈ q.ds) :
    qPoly q.qB q.qP cls ≤ 0 := by
  rw [qPoly_eq]
  have := q2_nonpos G cls hnd hmem hcnt red blue q hq hS
  linarith

end Iface

/-- The polynomials of a cell, with their tables checked once. -/
class QSet where
  qs : List QPoly
  ok : qs.all QPoly.ok = true

theorem QPoly.ok_empty : (⟨[], [], [], []⟩ : QPoly).ok = true := rfl

/-- The `w`-th polynomial (the empty one if missing). -/
def qAt [QSet] (w : ℕ) : QPoly := QSet.qs.getD w ⟨[], [], [], []⟩

theorem qAt_ok [QSet] (w : ℕ) : (qAt w).ok = true := by
  unfold qAt
  have h := QSet.ok
  rw [List.getD_eq_getElem?_getD]
  cases e : QSet.qs[w]? with
  | none => exact QPoly.ok_empty
  | some q => exact List.all_eq_true.mp h q (List.mem_of_getElem? e)

end LeapsInBounds.Proofs.BookRamseyGen
