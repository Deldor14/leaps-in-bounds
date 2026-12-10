module

public import LeapsInBounds.Proofs.BookRamseyGen.TriRows

/-!
# R(B_m, B_n) <= N, generic cell: the rooted cut identity on a degree histogram

For a symmetric `0/1` adjacency `X` (red or blue) with degrees `d` and codegrees `c`, and pair deficits
`D_xy = X_xy (l + b - d_x - d_y) + (d_x + d_y - b) - c_xy` off the diagonal, the deficit inside the neighbourhood
`R = N_X(o)` of a root `o` of degree `i` is a sum over the other vertices (`cut_ident`):
`∑_{x, y ∈ R} D_xy = -(b + 1) i (i - 1) + ∑_{v ≠ o} F(i, d_v, X_ov, c_ov)`,
`F(i, j, a, c) = 2a((i - 1) j - j c) + (l + b) a c - c (c - 1)`. It holds for the red graph with `(l, b) = (λ, N - 1 - n)`
and for the blue graph with `(l, b) = (n - 1, N - 1 - m)`; both left sides are nonnegative.

The cut-defect identity and test are due to ChatGPT (GPT-6.2); formalised and checked here.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

/-- The term of a vertex `v ≠ o` in the rooted cut identity. -/
def Fcut (l b i j a c : ℤ) : ℤ := 2 * a * ((i - 1) * j - j * c) + (l + b) * a * c - c * (c - 1)

section Generic
variable {V : Type*} [Fintype V] [DecidableEq V] (X : V → V → ℤ)

/-- Degrees of `X`. -/
def dX (x : V) : ℤ := ∑ w, X x w
/-- Codegrees of `X`. -/
def cX (x y : V) : ℤ := ∑ w, X x w * X y w

theorem cut_ident (hsym : ∀ x y, X x y = X y x) (h01 : ∀ x y, X x y * X x y = X x y) (hdiag : ∀ x, X x x = 0)
    (l b : ℤ) (D : V → V → ℤ)
    (hD : ∀ x y, D x y = X x y * (l + b - dX X x - dX X y) + (dX X x + dX X y - b) - cX X x y +
      (if x = y then b - dX X x else 0)) (o : V) :
    ∑ x, ∑ y, X o x * X o y * D x y = -(b + 1) * (dX X o * (dX X o - 1)) +
      ∑ v, (if v = o then 0 else Fcut l b (dX X o) (dX X v) (X o v) (cX X o v)) := by
  -- the sums of the left side
  have e1 : ∑ x, ∑ y, X o x * X o y * X x y = ∑ x, X o x * cX X o x := by
    apply sum_congr rfl; intro x _
    simp only [cX, mul_sum]
    apply sum_congr rfl; intro y _
    ring
  have e2 : ∑ x, ∑ y, X o x * X o y * X x y * dX X x = ∑ x, X o x * dX X x * cX X o x := by
    apply sum_congr rfl; intro x _
    simp only [cX, mul_sum]
    apply sum_congr rfl; intro y _
    ring
  have e3 : ∑ x, ∑ y, X o x * X o y * X x y * dX X y = ∑ x, X o x * dX X x * cX X o x := by
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    simp only [cX, mul_sum]
    apply sum_congr rfl; intro x _
    rw [hsym x y]
    ring
  have e4 : ∑ x, ∑ y, X o x * X o y * (dX X x + dX X y - b) =
      2 * dX X o * ∑ x, X o x * dX X x - b * dX X o * dX X o := by
    have sp : ∀ x y, X o x * X o y * (dX X x + dX X y - b) =
        (X o x * dX X x) * X o y + X o x * (X o y * dX X y) - b * X o x * X o y := by intros; ring
    simp only [sp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    have d0 : ∑ y, X o y = dX X o := rfl
    rw [d0]
    ring
  have e6 : ∑ x, ∑ y, X o x * X o y * cX X x y = ∑ w, cX X o w * cX X o w := by
    have sp : ∀ x y, X o x * X o y * cX X x y = ∑ w, (X o x * X x w) * (X o y * X y w) := by
      intro x y; simp only [cX, mul_sum]; apply sum_congr rfl; intro w _; ring
    simp only [sp]
    have inner : ∀ x, ∑ y, ∑ w, (X o x * X x w) * (X o y * X y w) = ∑ w, (X o x * X x w) * cX X o w := by
      intro x
      rw [sum_comm]
      apply sum_congr rfl; intro w _
      rw [← mul_sum]
      congr 1
      simp only [cX]
      apply sum_congr rfl; intro y _
      rw [hsym y w]
    simp only [inner]
    rw [sum_comm]
    apply sum_congr rfl; intro w _
    rw [← sum_mul]
    congr 1
    simp only [cX]
    apply sum_congr rfl; intro x _
    rw [hsym x w]
  have e7 : ∑ x, ∑ y, X o x * X o y * (if x = y then b - dX X x else 0) =
      b * dX X o - ∑ x, X o x * dX X x := by
    have sp : ∀ x, ∑ y, X o x * X o y * (if x = y then b - dX X x else 0) = b * X o x - X o x * dX X x := by
      intro x
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      rw [h01 o x]; ring
    rw [sum_congr rfl (fun x _ => sp x), sum_sub_distrib, ← mul_sum]
    rfl
  have lhs : ∑ x, ∑ y, X o x * X o y * D x y =
      (l + b) * ∑ x, X o x * cX X o x - 2 * ∑ x, X o x * dX X x * cX X o x +
        (2 * dX X o * ∑ x, X o x * dX X x - b * dX X o * dX X o) -
        ∑ w, cX X o w * cX X o w + (b * dX X o - ∑ x, X o x * dX X x) := by
    have sp : ∀ x y, X o x * X o y * D x y = (l + b) * (X o x * X o y * X x y) -
        X o x * X o y * X x y * dX X x - X o x * X o y * X x y * dX X y +
        X o x * X o y * (dX X x + dX X y - b) - X o x * X o y * cX X x y +
        X o x * X o y * (if x = y then b - dX X x else 0) := by
      intro x y; rw [hD]; ring
    rw [sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => sp x y))]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [e1, e2, e3, e4, e6, e7]
    ring
  -- the right side
  have hco : cX X o o = dX X o := by
    simp only [cX, dX]; exact sum_congr rfl (fun w _ => h01 o w)
  have hsc : ∑ v, cX X o v = ∑ x, X o x * dX X x := by
    simp only [cX, dX]
    rw [sum_comm]
    apply sum_congr rfl; intro w _
    rw [← mul_sum]
    congr 1
    apply sum_congr rfl; intro v _
    rw [hsym v w]
  have rhs : ∑ v, (if v = o then 0 else Fcut l b (dX X o) (dX X v) (X o v) (cX X o v)) =
      ∑ v, Fcut l b (dX X o) (dX X v) (X o v) (cX X o v) + dX X o * (dX X o - 1) := by
    have sp : ∀ v, (if v = o then 0 else Fcut l b (dX X o) (dX X v) (X o v) (cX X o v)) =
        Fcut l b (dX X o) (dX X v) (X o v) (cX X o v) -
          (if v = o then Fcut l b (dX X o) (dX X o) 0 (dX X o) else 0) := by
      intro v
      by_cases e : v = o
      · subst e; simp [hdiag, hco]
      · simp [e]
    rw [sum_congr rfl (fun v _ => sp v), sum_sub_distrib, sum_ite_eq']
    simp only [mem_univ, ite_true, Fcut]
    ring
  have fsum : ∑ v, Fcut l b (dX X o) (dX X v) (X o v) (cX X o v) =
      2 * (dX X o - 1) * ∑ x, X o x * dX X x - 2 * ∑ x, X o x * dX X x * cX X o x +
        (l + b) * ∑ x, X o x * cX X o x - ∑ w, cX X o w * cX X o w + ∑ x, X o x * dX X x := by
    have sp : ∀ v, Fcut l b (dX X o) (dX X v) (X o v) (cX X o v) = 2 * (dX X o - 1) * (X o v * dX X v) -
        2 * (X o v * dX X v * cX X o v) + (l + b) * (X o v * cX X o v) - cX X o v * cX X o v + cX X o v := by
      intro v; simp only [Fcut]; ring
    rw [sum_congr rfl (fun v _ => sp v)]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hsc]
  rw [lhs, rhs, fsum]
  ring

end Generic

/-! ## The cell -/

variable [Cell]
set_option linter.concreteInstances false

/-- `b = N - 1 - n` of the red graph and `b' = N - 1 - m` of the blue graph. -/
def bR : ℤ := NV - 1 - Cell.n
def bB : ℤ := NV - 1 - Cell.m

/-- The term of a vertex `v ≠ o` (degree `j`, colour `a` and codegree `c` towards the root of degree `i`) in
`p · (red identity) + q · (blue identity) + β · (walk identity)`. -/
def valQ8 (p q β i j a c : ℤ) : ℤ :=
  p * Fcut CR bR i j a c + q * Fcut CB bB (NV - 1 - i) (NV - 1 - j) (1 - a) (NV - 2 - i - j + 2 * a + c) +
    β * (c - a * (j - 1))

/-- The constant of the same combination. -/
def constQ8 (p q i : ℤ) : ℤ :=
  p * (-(bR + 1) * (i * (i - 1))) + q * (-(bB + 1) * ((NV - 1 - i) * (NV - 1 - i - 1)))

section Sound
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

theorem cardNVc : (Fintype.card (Fin Cell.N) : ℤ) = NV := by simp [NV]

theorem ab01 (u w : Fin Cell.N) : ab G u w = 0 ∨ ab G u w = 1 := by
  by_cases h : w = u
  · subst h; left; exact ab_self G w
  · rw [ab_of_ne G (Ne.symm h)]
    rcases ar_zero_or_one G u w with a | a <;> rw [a] <;> norm_num

theorem ar_id : ∀ x y : Fin Cell.N, ar G x y * ar G x y = ar G x y := by
  intro x y; rcases ar_zero_or_one G x y with h | h <;> rw [h] <;> norm_num

theorem ab_id : ∀ x y : Fin Cell.N, ab G x y * ab G x y = ab G x y := by
  intro x y; rcases ab01 G x y with h | h <;> rw [h] <;> norm_num

/-- The red pair deficits in the form of `cut_ident`. -/
theorem hD_red : ∀ x y, tdef G x y = ar G x y * (CR + bR - dX (ar G) x - dX (ar G) y) +
    (dX (ar G) x + dX (ar G) y - bR) - cX (ar G) x y + (if x = y then bR - dX (ar G) x else 0) := by
  intro x y
  have hdx : ∀ u, dX (ar G) u = degR G u := fun u => rfl
  have hcx : ∀ u v, cX (ar G) u v = cRR G u v := fun u v => rfl
  have n1 : (1 : ℤ) ≤ Cell.n := by exact_mod_cast Cell.n_pos
  have eCB : (CB : ℤ) = Cell.n - 1 := by simp only [CB]; omega
  simp only [hdx, hcx, bR]
  by_cases e : x = y
  · subst e
    have t0 : tdef G x x = 0 := by simp [tdef, ar_self, ab_self]
    have c0 : cRR G x x = degR G x := by simp only [cRR, degR]; exact sum_congr rfl (fun w _ => ar_id G x w)
    simp only [t0, ar_self, c0, ↓reduceIte]; ring
  · simp only [e, ↓reduceIte, add_zero]
    by_cases adj : G.Adj x y
    · have a1 : ar G x y = 1 := by simp [ar, adj]
      have h := (counts_red G e adj).1
      rw [a1]; linarith
    · have a0 : ar G x y = 0 := by simp [ar, adj]
      obtain ⟨h1, h2, -, -⟩ := counts_blue G e adj
      rw [cardNVc] at h2
      rw [a0]
      linarith

/-- The blue pair deficits in the form of `cut_ident`. -/
theorem hD_blue : ∀ x y, tdef G x y = ab G x y * (CB + bB - dX (ab G) x - dX (ab G) y) +
    (dX (ab G) x + dX (ab G) y - bB) - cX (ab G) x y + (if x = y then bB - dX (ab G) x else 0) := by
  intro x y
  have hdx : ∀ u, dX (ab G) u = NV - 1 - degR G u := by
    intro u; simp only [dX]; rw [sum_ab, cardNVc]
  have hcx : ∀ u v, cX (ab G) u v = cBB G u v := fun u v => rfl
  have m1 : (1 : ℤ) ≤ Cell.m := by exact_mod_cast Cell.m_pos
  have eCR : (CR : ℤ) = Cell.m - 1 := by simp only [CR]; omega
  simp only [hdx, hcx, bB]
  by_cases e : x = y
  · subst e
    have t0 : tdef G x x = 0 := by simp [tdef, ar_self, ab_self]
    have c0 : cBB G x x = NV - 1 - degR G x := by
      simp only [cBB]
      rw [sum_congr rfl (fun w _ => ab_id G x w), sum_ab, cardNVc]
    simp only [t0, ab_self, c0, ↓reduceIte]; ring
  · simp only [e, ↓reduceIte, add_zero]
    by_cases adj : G.Adj x y
    · have a0 : ab G x y = 0 := by rw [ab_of_ne G e]; simp [ar, adj]
      obtain ⟨h1, h2, -, -⟩ := counts_red G e adj
      rw [a0]
      rw [cardNVc] at h2
      linarith
    · have a1 : ab G x y = 1 := by rw [ab_of_ne G e]; simp [ar, adj]
      have h := (counts_blue G e adj).1
      rw [a1]; linarith

/-- The three rooted identities at a root `o`: red `(B)`, blue `(B)` in red variables, and the walk identity. -/
theorem q8_parts (o : Fin Cell.N) :
    constQ8 1 0 (degR G o) +
        ∑ v, (if v = o then 0 else Fcut CR bR (degR G o) (degR G v) (ar G o v) (cRR G o v)) =
      ∑ x, ∑ y, ar G o x * ar G o y * tdef G x y ∧
    constQ8 0 1 (degR G o) +
        ∑ v, (if v = o then 0 else Fcut CB bB (NV - 1 - degR G o) (NV - 1 - degR G v) (1 - ar G o v)
          (NV - 2 - degR G o - degR G v + 2 * ar G o v + cRR G o v)) =
      ∑ x, ∑ y, ab G o x * ab G o y * tdef G x y ∧
    ∑ v, (if v = o then 0 else cRR G o v - ar G o v * (degR G v - 1)) = 0 := by
  have R := cut_ident (ar G) (fun x y => ar_symm G x y) (ar_id G) (ar_self G) CR bR (tdef G) (hD_red G) o
  have B := cut_ident (ab G) (fun x y => ab_symm G x y) (ab_id G) (ab_self G) CB bB (tdef G) (hD_blue G) o
  have hdx : ∀ u, dX (ab G) u = NV - 1 - degR G u := by
    intro u; simp only [dX]; rw [sum_ab, cardNVc]
  -- the blue terms in red variables
  have conv : ∀ v, (if v = o then 0 else Fcut CB bB (dX (ab G) o) (dX (ab G) v) (ab G o v) (cX (ab G) o v)) =
      (if v = o then 0 else Fcut CB bB (NV - 1 - degR G o) (NV - 1 - degR G v) (1 - ar G o v)
        (NV - 2 - degR G o - degR G v + 2 * ar G o v + cRR G o v)) := by
    intro v
    by_cases e : v = o
    · simp [e]
    · simp only [e, ↓reduceIte, hdx]
      have ne : o ≠ v := Ne.symm e
      rw [ab_of_ne G ne]
      have hc : cX (ab G) o v = NV - 2 - degR G o - degR G v + 2 * ar G o v + cRR G o v := by
        show cBB G o v = _
        by_cases adj : G.Adj o v
        · have a1 : ar G o v = 1 := by simp [ar, adj]
          have := (counts_red G ne adj).2.1
          rw [cardNVc] at this; rw [a1]; linarith
        · have a0 : ar G o v = 0 := by simp [ar, adj]
          have := (counts_blue G ne adj).2.1
          rw [cardNVc] at this; rw [a0]; linarith
      rw [hc]
  rw [sum_congr rfl (fun v _ => conv v)] at B
  -- the walk identity
  have walk : ∑ v, (if v = o then 0 else cRR G o v - ar G o v * (degR G v - 1)) = 0 := by
    have sp : ∀ v, (if v = o then 0 else cRR G o v - ar G o v * (degR G v - 1)) =
        cRR G o v - ar G o v * (degR G v - 1) - (if v = o then degR G o else 0) := by
      intro v
      by_cases e : v = o
      · subst e
        have c0 : cRR G v v = degR G v := by simp only [cRR, degR]; exact sum_congr rfl (fun w _ => ar_id G v w)
        simp [c0, ar_self]
      · simp [e]
    rw [sum_congr rfl (fun v _ => sp v), sum_sub_distrib, sum_sub_distrib, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte, sum_cRR, mul_sub, mul_one, sum_sub_distrib]
    have : ∑ v, ar G o v = degR G o := rfl
    rw [this]; ring
  have hdr : ∀ u, dX (ar G) u = degR G u := fun _ => rfl
  have hcr : ∀ u v, cX (ar G) u v = cRR G u v := fun _ _ => rfl
  simp only [hdr, hcr] at R
  simp only [hdx] at B
  refine ⟨?_, ?_, walk⟩ <;> simp only [constQ8] <;> linarith

include red blue in
/-- The rooted cut inequality (D) at a root `o`, for `p, q ≥ 0` and any `β`. -/
theorem q8_root (p q β : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (o : Fin Cell.N) :
    0 ≤ constQ8 p q (degR G o) +
      ∑ v, (if v = o then 0 else valQ8 p q β (degR G o) (degR G v) (ar G o v) (cRR G o v)) := by
  obtain ⟨eR, eB, walk⟩ := q8_parts G o
  have R0 : 0 ≤ ∑ x, ∑ y, ar G o x * ar G o y * tdef G x y := sum_nonneg (fun x _ => sum_nonneg (fun y _ =>
    mul_nonneg (mul_nonneg (ar_nonneg' G o x) (ar_nonneg' G o y)) (tdef_nonneg G red blue x y)))
  have abn : ∀ u w, 0 ≤ ab G u w := fun u w => by rcases ab01 G u w with h | h <;> omega
  have B0 : 0 ≤ ∑ x, ∑ y, ab G o x * ab G o y * tdef G x y := sum_nonneg (fun x _ => sum_nonneg (fun y _ =>
    mul_nonneg (mul_nonneg (abn o x) (abn o y)) (tdef_nonneg G red blue x y)))
  have comb : ∑ v, (if v = o then 0 else valQ8 p q β (degR G o) (degR G v) (ar G o v) (cRR G o v)) =
      p * ∑ v, (if v = o then 0 else Fcut CR bR (degR G o) (degR G v) (ar G o v) (cRR G o v)) +
      q * ∑ v, (if v = o then 0 else Fcut CB bB (NV - 1 - degR G o) (NV - 1 - degR G v) (1 - ar G o v)
        (NV - 2 - degR G o - degR G v + 2 * ar G o v + cRR G o v)) +
      β * ∑ v, (if v = o then 0 else cRR G o v - ar G o v * (degR G v - 1)) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro v _
    by_cases e : v = o
    · simp [e]
    · simp only [e, ↓reduceIte, valQ8]
  rw [comb, walk]
  simp only [constQ8] at eR eB
  have eR' : ∑ v, (if v = o then 0 else Fcut CR bR (degR G o) (degR G v) (ar G o v) (cRR G o v)) =
      ∑ x, ∑ y, ar G o x * ar G o y * tdef G x y + (bR + 1) * (degR G o * (degR G o - 1)) := by linarith
  have eB' : ∑ v, (if v = o then 0 else Fcut CB bB (NV - 1 - degR G o) (NV - 1 - degR G v) (1 - ar G o v)
      (NV - 2 - degR G o - degR G v + 2 * ar G o v + cRR G o v)) =
      ∑ x, ∑ y, ab G o x * ab G o y * tdef G x y + (bB + 1) * ((NV - 1 - degR G o) * (NV - 1 - degR G o - 1)) := by
    linarith
  rw [eR', eB']
  simp only [constQ8]
  nlinarith [mul_nonneg hp R0, mul_nonneg hq B0]

end Sound

/-! ## The check -/

/-- The plain range of the red codegree of a pair with degrees `i, j` and colour `a`. -/
def loQ8 (i j a : ℤ) : ℤ := if a = 1 then max 0 (i + j - NV) else max 0 (i + j - (NV - 2))
def hiQ8 (i j a : ℤ) : ℤ := if a = 1 then min (i - 1) (min (j - 1) CR) else min i (min j (i + j - bR))
def rngQ8 (i j a : ℤ) : List ℤ :=
  (List.range (hiQ8 i j a - loQ8 i j a + 1).toNat).map (fun (k : ℕ) => loQ8 i j a + (k : ℤ))

/-- The largest element, if any. -/
def maxOptL : List ℤ → Option ℤ
  | [] => none
  | a :: l => match maxOptL l with
    | none => some a
    | some b => some (max a b)

omit [Cell] in
theorem maxOptL_ge : ∀ (l : List ℤ) (x : ℤ), x ∈ l → ∃ z, maxOptL l = some z ∧ x ≤ z
  | [], _, h => by simp at h
  | a :: l, x, h => by
    simp only [maxOptL]
    rcases List.mem_cons.mp h with e | h
    · subst e
      cases hm : maxOptL l with
      | none => exact ⟨x, rfl, le_rfl⟩
      | some b => exact ⟨max x b, rfl, le_max_left _ _⟩
    · obtain ⟨z, hz, hxz⟩ := maxOptL_ge l x h
      rw [hz]
      exact ⟨max a z, rfl, hxz.trans (le_max_right _ _)⟩

/-- The pair states `(i, j, a, c)` kept by a filter `ok` (every real state must pass it). -/
abbrev StFilt := ℤ → ℤ → ℤ → ℤ → Bool

/-- The trivial filter. -/
def okAll : StFilt := fun _ _ _ _ => true

/-- The largest term of a vertex of degree `j` and colour `a` towards a root of degree `i`. -/
def zQ8 (ok : StFilt) (p q β i j a : ℤ) : Option ℤ :=
  maxOptL (((rngQ8 i j a).filter (fun c => ok i j a c)).map (valQ8 p q β i j a))

/-- The bound of a vertex of degree `j` at colour `0`; colour `1` adds `θ`. -/
def ub0Q8 (ok : StFilt) (p q β i θ j : ℤ) : ℤ :=
  match zQ8 ok p q β i j 0, zQ8 ok p q β i j 1 with
  | some x, some y => x + max (y - x - θ) 0
  | none, some y => y - θ
  | some x, none => x
  | none, none => 0

/-- The upper bound for the left side of (D). -/
def boundQ8 (ok : StFilt) (p q β i θ : ℤ) (cls : List (ℤ × ℤ)) : ℤ :=
  constQ8 p q i + (cls.map (fun pr => pr.2 * ub0Q8 ok p q β i θ pr.1)).sum - ub0Q8 ok p q β i θ i + θ * i

/-- The values of `θ` tried: `0`, `±2^30` and the gains `z_1 - z_0` of the classes. -/
def thetasQ8 (ok : StFilt) (p q β i : ℤ) (cls : List (ℤ × ℤ)) : List ℤ :=
  0 :: 1073741824 :: -1073741824 :: cls.filterMap (fun pr =>
    match zQ8 ok p q β i pr.1 0, zQ8 ok p q β i pr.1 1 with
    | some x, some y => some (y - x)
    | _, _ => none)

/-- Some class has a root for which one parameter set `(p, q, β)` makes (D) impossible. -/
def cutCheck (ok : StFilt) (pars : List (ℤ × ℤ × ℤ)) (cls : List (ℤ × ℤ)) : Bool :=
  cls.any (fun r => decide (0 < r.2) && pars.any (fun par => decide (0 ≤ par.1) && decide (0 ≤ par.2.1) &&
    (thetasQ8 ok par.1 par.2.1 par.2.2 r.1 cls).any (fun θ => decide (boundQ8 ok par.1 par.2.1 par.2.2 r.1 θ cls < 0))))

section Sound2
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include red blue in
/-- The codegree of a pair lies in its plain range. -/
theorem mem_rngQ8 {o v : Fin Cell.N} (ne : o ≠ v) :
    cRR G o v ∈ rngQ8 (degR G o) (degR G v) (ar G o v) := by
  have hlh : loQ8 (degR G o) (degR G v) (ar G o v) ≤ cRR G o v ∧ cRR G o v ≤ hiQ8 (degR G o) (degR G v) (ar G o v) := by
    have c0 : 0 ≤ cRR G o v := sum_nonneg (fun w _ => mul_nonneg (ar_nonneg' G o w) (ar_nonneg' G v w))
    have abn : ∀ u w, 0 ≤ ab G u w := fun u w => by rcases ab01 G u w with h | h <;> omega
    have bb : 0 ≤ cBB G o v := sum_nonneg (fun w _ => mul_nonneg (abn o w) (abn v w))
    have rb : 0 ≤ cRB G o v := sum_nonneg (fun w _ => mul_nonneg (ar_nonneg' G o w) (abn v w))
    have br : 0 ≤ cBR G o v := sum_nonneg (fun w _ => mul_nonneg (abn o w) (ar_nonneg' G v w))
    by_cases adj : G.Adj o v
    · have a1 : ar G o v = 1 := by simp [ar, adj]
      obtain ⟨-, h2, h3, h4⟩ := counts_red G ne adj
      have cl := cRR_le_CR G red blue adj
      rw [cardNVc] at h2
      simp only [loQ8, hiQ8, a1, ↓reduceIte]
      exact ⟨max_le c0 (by linarith), le_min (by linarith) (le_min (by linarith) cl)⟩
    · have a0 : ar G o v = 0 := by simp [ar, adj]
      obtain ⟨h1, h2, h3, h4⟩ := counts_blue G ne adj
      have cb := cBB_le_CB G red blue ne adj
      have n1 : (1 : ℤ) ≤ Cell.n := by exact_mod_cast Cell.n_pos
      have eCB : (CB : ℤ) = Cell.n - 1 := by simp only [CB]; omega
      rw [cardNVc] at h2
      simp only [loQ8, hiQ8, a0, bR, zero_ne_one, ↓reduceIte]
      exact ⟨max_le c0 (by linarith), le_min (by linarith) (le_min (by linarith) (by linarith))⟩
  obtain ⟨hl, hh⟩ := hlh
  simp only [rngQ8, List.mem_map]
  have hk : loQ8 (degR G o) (degR G v) (ar G o v) +
      (((cRR G o v - loQ8 (degR G o) (degR G v) (ar G o v)).toNat : ℕ) : ℤ) = cRR G o v := by omega
  have hr : (cRR G o v - loQ8 (degR G o) (degR G v) (ar G o v)).toNat <
      (hiQ8 (degR G o) (degR G v) (ar G o v) - loQ8 (degR G o) (degR G v) (ar G o v) + 1).toNat := by omega
  exact ⟨_, List.mem_range.mpr hr, hk⟩

include red blue in
/-- The per-vertex bound. -/
theorem val_le_ub (ok : StFilt) (p q β θ : ℤ) {o v : Fin Cell.N} (ne : o ≠ v)
    (hok : ok (degR G o) (degR G v) (ar G o v) (cRR G o v) = true) :
    valQ8 p q β (degR G o) (degR G v) (ar G o v) (cRR G o v) ≤
      ub0Q8 ok p q β (degR G o) θ (degR G v) + θ * ar G o v := by
  have hm : valQ8 p q β (degR G o) (degR G v) (ar G o v) (cRR G o v) ∈
      ((rngQ8 (degR G o) (degR G v) (ar G o v)).filter (fun c => ok (degR G o) (degR G v) (ar G o v) c)).map
        (valQ8 p q β (degR G o) (degR G v) (ar G o v)) :=
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_rngQ8 G red blue ne, hok⟩, rfl⟩
  obtain ⟨z, hz, hle⟩ := maxOptL_ge _ _ hm
  have hz0 : zQ8 ok p q β (degR G o) (degR G v) (ar G o v) = some z := hz
  rcases ar_zero_or_one G o v with a | a
  · rw [a] at hz0 hle ⊢
    have hz' := hz0
    simp only [ub0Q8, hz', mul_zero, add_zero]
    cases zQ8 ok p q β (degR G o) (degR G v) 1 with
    | none => exact hle
    | some y => have := le_max_right (y - z - θ) 0; simp only; linarith
  · rw [a] at hz0 hle ⊢
    have hz' := hz0
    simp only [ub0Q8, hz', mul_one]
    cases zQ8 ok p q β (degR G o) (degR G v) 0 with
    | none => simp only; linarith
    | some x => have := le_max_left (z - x - θ) 0; simp only; linarith

include hnd hmem hcnt red blue in
/-- The core: for every root `o`, `p, q ≥ 0`, `β` and `θ`, the bound is nonnegative. -/
theorem cut_core (ok : StFilt)
    (hok : ∀ o v : Fin Cell.N, o ≠ v → ok (degR G o) (degR G v) (ar G o v) (cRR G o v) = true)
    (p q β θ : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (o : Fin Cell.N) : 0 ≤ boundQ8 ok p q β (degR G o) θ cls := by
  have root := q8_root G red blue p q β hp hq o
  have pt : ∀ v, (if v = o then 0 else valQ8 p q β (degR G o) (degR G v) (ar G o v) (cRR G o v)) ≤
      ub0Q8 ok p q β (degR G o) θ (degR G v) + θ * ar G o v -
        (if v = o then ub0Q8 ok p q β (degR G o) θ (degR G o) else 0) := by
    intro v
    by_cases e : v = o
    · subst e; simp [ar_self]
    · simp only [e, ↓reduceIte, sub_zero]
      exact val_le_ub G red blue ok _ _ _ θ (Ne.symm e) (hok o v (Ne.symm e))
  have s := sum_le_sum (fun v (_ : v ∈ univ) => pt v)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq'] at s
  simp only [mem_univ, ↓reduceIte] at s
  have w := wfiber1 G cls hnd hmem hcnt (fun d => ub0Q8 ok p q β (degR G o) θ d)
  have da : ∑ v, ar G o v = degR G o := rfl
  rw [w, da] at s
  simp only [boundQ8]
  linarith

include hcnt in
/-- A class of positive size has a vertex. -/
theorem exists_of_pos (r : ℤ × ℤ) (hr : r ∈ cls) (hpos : 0 < r.2) : ∃ o, degR G o = r.1 := by
  by_contra hne
  push Not at hne
  have : ∑ u, (if degR G u = r.1 then (1 : ℤ) else 0) = 0 := sum_eq_zero (fun u _ => by simp [hne u])
  rw [hcnt r hr] at this
  omega

include hnd hmem hcnt red blue in
/-- No graph of the cell has the classes `cls` if `cutCheck` accepts them. -/
theorem cutCheck_sound (ok : StFilt)
    (hok : ∀ o v : Fin Cell.N, o ≠ v → ok (degR G o) (degR G v) (ar G o v) (cRR G o v) = true)
    (pars : List (ℤ × ℤ × ℤ)) (h : cutCheck ok pars cls = true) : False := by
  simp only [cutCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨r, hr, hpos, par, -, ⟨hp, hq⟩, θ, -, hneg⟩ := h
  obtain ⟨o, ho⟩ := exists_of_pos G cls hcnt r hr hpos
  have := cut_core G cls hnd hmem hcnt red blue ok hok par.1 par.2.1 par.2.2 θ hp hq o
  rw [ho] at this
  omega

end Sound2

/-- A histogram over `vals` whose classes pass `cutCheck` does not occur. -/
theorem noHist_of_cut (vals hv : List ℕ) (pars : List (ℤ × ℤ × ℤ)) (hnd : ((clsOf vals hv).map Prod.fst).Nodup)
    (h : cutCheck okAll pars (clsOf vals hv) = true) : NoHist vals hv := by
  intro G _ red blue hdeg hcount
  obtain ⟨hmem, hcnt⟩ := clsOf_mem vals hv G hdeg hcount
  exact cutCheck_sound G (clsOf vals hv) hnd hmem hcnt red blue okAll (fun _ _ _ => rfl) pars h

end LeapsInBounds.Proofs.BookRamseyGen
