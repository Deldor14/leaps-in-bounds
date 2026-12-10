module

public import LeapsInBounds.Proofs.BookRamseyGen.FirstRows

/-!
# R(B_m, B_n) <= N, generic cell: the rooted inequalities summed over all roots

Fix a root `o` of degree `i`; every other vertex `v` has degree `j`, colour `a` and codegree `c` towards `o`. The red
and blue rooted cut identities and the walk identity (`q8_parts`), the row deficit `ρ_o = ∑_v (L - c)`, the bound
`2D(R) + 2D(B) + 2ρ_o ≤ ∑_u ρ_u` and the rooted weighted triangle inequalities (`jtri`, red and blue) give, for
multipliers `α, β` (any sign) and `p, q, r, t, u ≥ 0` depending on the root degree,
`∑_{v ≠ o} cost_i(j, a, c) ≤ rhs_i` (`sum_root`). Summing over all roots, pairing the two orientations of every pair
and bounding each ordered pair by the minimum over its allowed states (`statesS`, with a verified table of pair
states) gives a check on the histogram alone (`sumCheck`, `noHist_of_sum`).

The degree-class budget lemma is due to ChatGPT (GPT-6.2); formalised and checked here.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

section Generic
variable {V : Type*} [Fintype V] (X : V → V → ℤ)

/-- Inclusion-exclusion for three neighbourhoods of a `0/1` matrix. -/
theorem tri_ieX (h01 : ∀ x y, X x y = 0 ∨ X x y = 1) (x y z : V) :
    dX X x + dX X y + dX X z - cX X x y - cX X y z - cX X x z ≤ Fintype.card V := by
  have pt : ∀ w, X x w + X y w + X z w - X x w * X y w - X y w * X z w - X x w * X z w ≤ 1 := by
    intro w
    rcases h01 x w with a | a <;> rcases h01 y w with b | b <;> rcases h01 z w with c | c <;>
      rw [a, b, c] <;> norm_num
  have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at s
  simp only [dX, cX]
  linarith

/-- The rooted weighted triangle inequality: summing `d_u + d_v ≤ N + l - d_o + c_ou + c_ov` over the edges `uv`
inside the neighbourhood of `o`. -/
theorem jtri (hsym : ∀ x y, X x y = X y x) (h01 : ∀ x y, X x y = 0 ∨ X x y = 1) (l : ℤ)
    (hcap : ∀ x y, X x y = 1 → cX X x y ≤ l) (o : V) :
    ∑ u, X o u * (cX X o u * (2 * (dX X u - cX X o u) - ((Fintype.card V : ℤ) + l - dX X o))) ≤ 0 := by
  have pt : ∀ u v, X o u * X o v * X u v *
      ((dX X u - cX X o u) + (dX X v - cX X o v) - ((Fintype.card V : ℤ) + l - dX X o)) ≤ 0 := by
    intro u v
    rcases h01 o u with a | a
    · rw [a]; simp
    rcases h01 o v with b | b
    · rw [b]; simp
    rcases h01 u v with c | c
    · rw [c]; simp
    have t := tri_ieX X h01 o u v
    have hc := hcap u v c
    rw [a, b, c]
    linarith
  have e2 : ∀ v, ∑ u, X o u * X u v = cX X o v := by
    intro v; simp only [cX]; apply sum_congr rfl; intro u _; rw [hsym u v]
  have s1 : ∑ u, ∑ v, X o u * X o v * X u v * (dX X u - cX X o u) =
      ∑ u, X o u * (dX X u - cX X o u) * cX X o u := by
    apply sum_congr rfl; intro u _
    have h : X o u * (dX X u - cX X o u) * cX X o u =
        ∑ v, X o u * (dX X u - cX X o u) * (X o v * X u v) := by rw [← mul_sum]; rfl
    rw [h]
    apply sum_congr rfl; intro v _
    ring
  have s2 : ∑ u, ∑ v, X o u * X o v * X u v * (dX X v - cX X o v) =
      ∑ v, X o v * (dX X v - cX X o v) * cX X o v := by
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    have h : X o v * (dX X v - cX X o v) * cX X o v =
        ∑ u, X o v * (dX X v - cX X o v) * (X o u * X u v) := by rw [← mul_sum, e2 v]
    rw [h]
    apply sum_congr rfl; intro u _
    ring
  have s3 : ∑ u, ∑ v, X o u * X o v * X u v * ((Fintype.card V : ℤ) + l - dX X o) =
      ((Fintype.card V : ℤ) + l - dX X o) * ∑ u, X o u * cX X o u := by
    rw [mul_sum]
    apply sum_congr rfl; intro u _
    have h : ((Fintype.card V : ℤ) + l - dX X o) * (X o u * cX X o u) =
        ∑ v, ((Fintype.card V : ℤ) + l - dX X o) * (X o u * (X o v * X u v)) := by
      rw [← mul_sum, ← mul_sum]; rfl
    rw [h]
    apply sum_congr rfl; intro v _
    ring
  have sp : ∀ u v, X o u * X o v * X u v *
      ((dX X u - cX X o u) + (dX X v - cX X o v) - ((Fintype.card V : ℤ) + l - dX X o)) =
      X o u * X o v * X u v * (dX X u - cX X o u) + X o u * X o v * X u v * (dX X v - cX X o v) -
        X o u * X o v * X u v * ((Fintype.card V : ℤ) + l - dX X o) := by intros; ring
  have s := sum_le_sum (fun u (_ : u ∈ univ) => sum_le_sum (fun v (_ : v ∈ univ) => pt u v))
  simp only [sp, sum_add_distrib, sum_sub_distrib, sum_const_zero] at s
  rw [s1, s2, s3] at s
  have tgt : ∑ u, X o u * (cX X o u * (2 * (dX X u - cX X o u) - ((Fintype.card V : ℤ) + l - dX X o))) =
      2 * ∑ u, X o u * (dX X u - cX X o u) * cX X o u -
        ((Fintype.card V : ℤ) + l - dX X o) * ∑ u, X o u * cX X o u := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro u _
    ring
  rw [tgt]
  linarith

end Generic

variable [Cell]
set_option linter.concreteInstances false

/-! ## Rooted terms -/

/-- The deficit `L(i, j, a) - c` of a pair. -/
def LcQ (i j a c : ℤ) : ℤ := a * (CR + bR - i - j) + (i + j - bR) - c
/-- The red and blue terms of the rooted cut identities. -/
def FRs (i j a c : ℤ) : ℤ := Fcut CR bR i j a c
def FBs (i j a c : ℤ) : ℤ := Fcut CB bB (NV - 1 - i) (NV - 1 - j) (1 - a) (NV - 2 - i - j + 2 * a + c)
/-- The red and blue rooted weighted triangle terms. -/
def JRs (i j c : ℤ) : ℤ := c * (2 * (j - c) - (NV + CR - i))
def JBs (i j c : ℤ) : ℤ :=
  (NV - 2 - i - j + c) * (2 * ((NV - 1 - j) - (NV - 2 - i - j + c)) - (NV + CB - (NV - 1 - i)))
/-- The constants of the red and blue identities. -/
def fRs (i : ℤ) : ℤ := -(bR + 1) * (i * (i - 1))
def gBs (i : ℤ) : ℤ := -(bB + 1) * ((NV - 1 - i) * (NV - 1 - i - 1))

/-- Multipliers of one root degree: `α, β` of the two equalities, `p, q, r` of the three cut masses, `t, u` of
the two triangle inequalities. -/
structure Mul7 where
  al : ℤ
  be : ℤ
  p : ℤ
  q : ℤ
  r : ℤ
  t : ℤ
  u : ℤ

/-- The multipliers allowed: the five of inequalities are nonnegative. -/
def Mul7.ok (μ : Mul7) : Bool :=
  decide (0 ≤ μ.p) && decide (0 ≤ μ.q) && decide (0 ≤ μ.r) && decide (0 ≤ μ.t) && decide (0 ≤ μ.u)

/-- The cost of a vertex of degree `j`, colour `a` and codegree `c` seen from a root of degree `i`. -/
def costS (μ : Mul7) (i j a c : ℤ) : ℤ :=
  μ.al * a + μ.be * (c - a * (j - 1)) - μ.p * FRs i j a c - μ.q * FBs i j a c +
    μ.r * (2 * LcQ i j a c + FRs i j a c + FBs i j a c) + μ.t * (a * JRs i j c) + μ.u * ((1 - a) * JBs i j c)

/-- The bound for a root of degree `i`; `T` is the total row deficit. -/
def rhsS (μ : Mul7) (T i : ℤ) : ℤ := μ.al * i + μ.p * fRs i + μ.q * gBs i + μ.r * (T - fRs i - gBs i)

section Sound5
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

theorem tdef_LcQ {o v : Fin Cell.N} (ne : o ≠ v) :
    tdef G o v = LcQ (degR G o) (degR G v) (ar G o v) (cRR G o v) := by
  have h := hD_red G o v
  simp only [ne, ↓reduceIte, add_zero] at h
  rw [h]; rfl

/-- The total deficit splits into the red and blue neighbourhood masses, the cross masses and the row of `o`. -/
theorem split_total (o : Fin Cell.N) :
    ∑ x, ∑ y, ar G o x * ar G o y * tdef G x y + ∑ x, ∑ y, ab G o x * ab G o y * tdef G x y +
      ∑ x, ∑ y, (ar G o x * ab G o y + ab G o x * ar G o y) * tdef G x y + 2 * rhoAct G o =
      ∑ u, rhoAct G u := by
  have key : ∀ x y, tdef G x y = ar G o x * ar G o y * tdef G x y + ab G o x * ab G o y * tdef G x y +
      (ar G o x * ab G o y + ab G o x * ar G o y) * tdef G x y +
      ((if x = o then tdef G x y else 0) + (if y = o then tdef G x y else 0) -
        (if x = o then (if y = o then tdef G x y else 0) else 0)) := by
    intro x y
    by_cases hx : x = o <;> by_cases hy : y = o
    · subst hx; subst hy; simp [ar_self, ab_self]
    · subst hx; simp [ar_self, ab_self, hy]
    · subst hy; simp [ar_self, ab_self, hx]
    · simp only [hx, hy, ↓reduceIte, ab_of_ne G (Ne.symm hx), ab_of_ne G (Ne.symm hy)]; ring
  have tot : ∑ u, rhoAct G u = ∑ x, ∑ y, tdef G x y := rfl
  rw [tot]
  have e : ∑ x, ∑ y, tdef G x y = ∑ x, ∑ y, ar G o x * ar G o y * tdef G x y +
      ∑ x, ∑ y, ab G o x * ab G o y * tdef G x y +
      ∑ x, ∑ y, (ar G o x * ab G o y + ab G o x * ar G o y) * tdef G x y +
      (∑ x, ∑ y, (if x = o then tdef G x y else 0) + ∑ x, ∑ y, (if y = o then tdef G x y else 0) -
        ∑ x, ∑ y, (if x = o then (if y = o then tdef G x y else 0) else 0)) := by
    conv_lhs => rw [sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => key x y))]
    simp only [sum_add_distrib, sum_sub_distrib]
  have a1 : ∑ x, ∑ y, (if x = o then tdef G x y else 0) = rhoAct G o := by
    rw [Fintype.sum_eq_single o (fun x hx => by simp [hx])]; simp [rhoAct]
  have a2 : ∑ x, ∑ y, (if y = o then tdef G x y else 0) = rhoAct G o := by
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, rhoAct]
    exact sum_congr rfl (fun x _ => tdef_symm' G x o)
  have a3 : ∑ x, ∑ y, (if x = o then (if y = o then tdef G x y else 0) else 0) = 0 := by
    rw [Fintype.sum_eq_single o (fun x hx => by simp [hx])]; simp [tdef_self]
  rw [e, a1, a2, a3]; ring

include red blue in
/-- The red rooted weighted triangle inequality. -/
theorem jtri_red (o : Fin Cell.N) :
    ∑ v, (if v = o then 0 else ar G o v * JRs (degR G o) (degR G v) (cRR G o v)) ≤ 0 := by
  have hcap : ∀ x y, ar G x y = 1 → cX (ar G) x y ≤ CR := by
    intro x y h
    have ne : x ≠ y := by rintro rfl; rw [ar_self] at h; omega
    have t := tdef_nonneg G red blue x y
    rw [tdef, h, ab_of_ne G ne, h] at t
    show cRR G x y ≤ CR
    linarith
  have J := jtri (ar G) (fun x y => ar_symm G x y) (ar_zero_or_one G) CR hcap o
  rw [cardNVc] at J
  refine le_trans (le_of_eq ?_) J
  apply sum_congr rfl; intro v _
  by_cases e : v = o
  · subst e; simp [ar_self]
  · simp only [e, ↓reduceIte, JRs]; rfl

include red blue in
/-- The blue rooted weighted triangle inequality, in red variables. -/
theorem jtri_blue (o : Fin Cell.N) :
    ∑ v, (if v = o then 0 else (1 - ar G o v) * JBs (degR G o) (degR G v) (cRR G o v)) ≤ 0 := by
  have hcap : ∀ x y, ab G x y = 1 → cX (ab G) x y ≤ CB := by
    intro x y h
    have ne : x ≠ y := by rintro rfl; rw [ab_self] at h; omega
    have h0 : ar G x y = 0 := by rw [ab_of_ne G ne] at h; omega
    have t := tdef_nonneg G red blue x y
    rw [tdef, h0, h] at t
    show cBB G x y ≤ CB
    linarith
  have J := jtri (ab G) (fun x y => ab_symm G x y) (ab01 G) CB hcap o
  rw [cardNVc] at J
  refine le_trans (le_of_eq ?_) J
  apply sum_congr rfl; intro v _
  have hdx : ∀ u, dX (ab G) u = NV - 1 - degR G u := by
    intro u; simp only [dX]; rw [sum_ab, cardNVc]
  by_cases e : v = o
  · subst e; simp [ab_self]
  · have ne : o ≠ v := Ne.symm e
    simp only [e, ↓reduceIte, hdx]
    rw [ab_of_ne G ne]
    by_cases adj : G.Adj o v
    · have a1 : ar G o v = 1 := by simp [ar, adj]
      rw [a1]; ring
    · have a0 : ar G o v = 0 := by simp [ar, adj]
      have hc : cX (ab G) o v = NV - 2 - degR G o - degR G v + cRR G o v := by
        show cBB G o v = _
        have := (counts_blue G ne adj).2.1
        rw [cardNVc] at this; linarith
      rw [a0, hc]; simp only [JBs]

include red blue in
/-- The summed rooted inequality at one root. -/
theorem sum_root (μ : Mul7) (hμ : μ.ok = true) (o : Fin Cell.N) :
    ∑ v, (if v = o then 0 else costS μ (degR G o) (degR G v) (ar G o v) (cRR G o v)) ≤
      rhsS μ (∑ u, rhoAct G u) (degR G o) := by
  simp only [Mul7.ok, Bool.and_eq_true, decide_eq_true_eq] at hμ
  obtain ⟨⟨⟨⟨hp, hq⟩, hr⟩, ht⟩, hu⟩ := hμ
  obtain ⟨eR, eB, walk⟩ := q8_parts G o
  have hA : ∑ v, (if v = o then 0 else ar G o v) = degR G o := by
    show _ = ∑ v, ar G o v
    apply sum_congr rfl; intro v _
    by_cases e : v = o
    · subst e; simp [ar_self]
    · simp [e]
  have hL : ∑ v, (if v = o then 0 else LcQ (degR G o) (degR G v) (ar G o v) (cRR G o v)) = rhoAct G o := by
    show _ = ∑ v, tdef G o v
    apply sum_congr rfl; intro v _
    by_cases e : v = o
    · subst e; simp [tdef_self]
    · simp only [e, ↓reduceIte]; exact (tdef_LcQ G (Ne.symm e)).symm
  have abn : ∀ u w, 0 ≤ ab G u w := fun u w => by rcases ab01 G u w with h | h <;> omega
  have X0 : 0 ≤ ∑ x, ∑ y, (ar G o x * ab G o y + ab G o x * ar G o y) * tdef G x y :=
    sum_nonneg (fun x _ => sum_nonneg (fun y _ => mul_nonneg (add_nonneg
      (mul_nonneg (ar_nonneg' G o x) (abn o y)) (mul_nonneg (abn o x) (ar_nonneg' G o y)))
      (tdef_nonneg G red blue x y)))
  have R0 : 0 ≤ ∑ x, ∑ y, ar G o x * ar G o y * tdef G x y := sum_nonneg (fun x _ => sum_nonneg (fun y _ =>
    mul_nonneg (mul_nonneg (ar_nonneg' G o x) (ar_nonneg' G o y)) (tdef_nonneg G red blue x y)))
  have B0 : 0 ≤ ∑ x, ∑ y, ab G o x * ab G o y * tdef G x y := sum_nonneg (fun x _ => sum_nonneg (fun y _ =>
    mul_nonneg (mul_nonneg (abn o x) (abn o y)) (tdef_nonneg G red blue x y)))
  have tot := split_total G o
  have jr := jtri_red G red blue o
  have jb := jtri_blue G red blue o
  have pt : ∀ v, (if v = o then 0 else costS μ (degR G o) (degR G v) (ar G o v) (cRR G o v)) =
      μ.al * (if v = o then 0 else ar G o v) +
      μ.be * (if v = o then 0 else cRR G o v - ar G o v * (degR G v - 1)) +
      (μ.r - μ.p) * (if v = o then 0 else Fcut CR bR (degR G o) (degR G v) (ar G o v) (cRR G o v)) +
      (μ.r - μ.q) * (if v = o then 0 else Fcut CB bB (NV - 1 - degR G o) (NV - 1 - degR G v) (1 - ar G o v)
          (NV - 2 - degR G o - degR G v + 2 * ar G o v + cRR G o v)) +
      (2 * μ.r) * (if v = o then 0 else LcQ (degR G o) (degR G v) (ar G o v) (cRR G o v)) +
      μ.t * (if v = o then 0 else ar G o v * JRs (degR G o) (degR G v) (cRR G o v)) +
      μ.u * (if v = o then 0 else (1 - ar G o v) * JBs (degR G o) (degR G v) (cRR G o v)) := by
    intro v
    by_cases e : v = o
    · simp [e]
    · simp only [e, ↓reduceIte, costS, FRs, FBs]; ring
  rw [sum_congr rfl (fun v _ => pt v)]
  simp only [sum_add_distrib, ← mul_sum]
  rw [hA, walk, hL]
  simp only [constQ8] at eR eB
  simp only [rhsS, fRs, gBs]
  have e1 := congrArg (fun z => μ.p * z) eR
  have e2 := congrArg (fun z => μ.q * z) eB
  have e3 := congrArg (fun z => μ.r * z) eR
  have e4 := congrArg (fun z => μ.r * z) eB
  have e5 := congrArg (fun z => μ.r * z) tot
  nlinarith [mul_nonneg hp R0, mul_nonneg hq B0, mul_nonneg hr X0, mul_nonneg ht (neg_nonneg.mpr jr),
    mul_nonneg hu (neg_nonneg.mpr jb)]

end Sound5

/-! ## The check -/

/-- The multipliers of a degree. -/
def mulOf : List (ℤ × Mul7) → ℤ → Mul7
  | [], _ => ⟨0, 0, 0, 0, 0, 0, 0⟩
  | e :: t, g => if e.1 = g then e.2 else mulOf t g

omit [Cell] in
theorem mulOf_ok : ∀ (ms : List (ℤ × Mul7)) (_ : ms.all (fun e => e.2.ok) = true) (g : ℤ), (mulOf ms g).ok = true
  | [], _, _ => by simp [mulOf, Mul7.ok]
  | e :: t, h, g => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [mulOf]
    split_ifs
    · exact h.1
    · exact mulOf_ok t h.2 g

/-- The allowed states `(a, c)` of an ordered pair of degrees `(i, j)`: plain ranges filtered by `ok`. -/
def statesS (ok : StFilt) (i j : ℤ) : List (ℤ × ℤ) :=
  ((rngQ8 i j 0).filter (fun c => ok i j 0 c)).map (fun c => ((0 : ℤ), c)) ++
    ((rngQ8 i j 1).filter (fun c => ok i j 1 c)).map (fun c => ((1 : ℤ), c))

/-- A lower bound for the cost of an ordered pair of degrees `(i, j)`, both orientations. -/
def pairLo (ms : List (ℤ × Mul7)) (ok : StFilt) (i j : ℤ) : ℤ :=
  match maxOptL ((statesS ok i j).map
      (fun s => -(costS (mulOf ms i) i j s.1 s.2 + costS (mulOf ms j) j i s.1 s.2))) with
  | some z => -z
  | none => 0

/-- The total row deficit of the histogram. -/
def totS (cls : List (ℤ × ℤ)) : ℤ := (cls.map (fun pr => pr.2 * fZ pr.1)).sum

/-- The check for a state filter `ok`: the summed bound is below the sum of the pair minima. -/
def sumCheckF (ok : StFilt) (cls : List (ℤ × ℤ)) (ms : List (ℤ × Mul7)) : Bool :=
  ms.all (fun e => e.2.ok) &&
    decide (2 * (cls.map (fun pr => pr.2 * rhsS (mulOf ms pr.1) (totS cls) pr.1)).sum <
      (cls.map (fun pr => pr.2 * ((cls.map (fun pq => pq.2 * pairLo ms ok pr.1 pq.1)).sum -
        pairLo ms ok pr.1 pr.1))).sum)

/-- The check with a verified table of pair states (`FirstRows`). -/
def sumCheck (cls : List (ℤ × ℤ)) (ms : List (ℤ × Mul7)) (tab : CTab) : Bool :=
  tabOKW cls tab && sumCheckF (okTab (tabKeep tab)) cls ms

section Sound6
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include red blue in
/-- The real state of a pair is allowed. -/
theorem mem_statesS (ok : StFilt)
    (hok : ∀ o v : Fin Cell.N, o ≠ v → ok (degR G o) (degR G v) (ar G o v) (cRR G o v) = true)
    {o v : Fin Cell.N} (ne : o ≠ v) : (ar G o v, cRR G o v) ∈ statesS ok (degR G o) (degR G v) := by
  have hr := mem_rngQ8 G red blue ne
  have hk := hok o v ne
  simp only [statesS, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq]
  rcases ar_zero_or_one G o v with a | a
  · left; rw [a] at hr hk ⊢; exact ⟨_, ⟨hr, hk⟩, rfl, rfl⟩
  · right; rw [a] at hr hk ⊢; exact ⟨_, ⟨hr, hk⟩, rfl, rfl⟩

include red blue in
theorem pairLo_le (ms : List (ℤ × Mul7)) (ok : StFilt)
    (hok : ∀ o v : Fin Cell.N, o ≠ v → ok (degR G o) (degR G v) (ar G o v) (cRR G o v) = true) {o v : Fin Cell.N}
    (ne : o ≠ v) : pairLo ms ok (degR G o) (degR G v) ≤
      costS (mulOf ms (degR G o)) (degR G o) (degR G v) (ar G o v) (cRR G o v) +
        costS (mulOf ms (degR G v)) (degR G v) (degR G o) (ar G o v) (cRR G o v) := by
  have hm := mem_statesS G red blue ok hok ne
  obtain ⟨z, hz, hle⟩ := maxOptL_ge _ _ (List.mem_map_of_mem
    (f := fun s => -(costS (mulOf ms (degR G o)) (degR G o) (degR G v) s.1 s.2 +
      costS (mulOf ms (degR G v)) (degR G v) (degR G o) s.1 s.2)) hm)
  dsimp only at hle
  simp only [pairLo, hz]
  linarith

include hnd hmem hcnt red blue in
/-- No graph of the cell has the classes `cls` if `sumCheckF` accepts them for a filter passed by every real state. -/
theorem sumCheckF_sound (ok : StFilt)
    (hok : ∀ o v : Fin Cell.N, o ≠ v → ok (degR G o) (degR G v) (ar G o v) (cRR G o v) = true)
    (ms : List (ℤ × Mul7)) (h : sumCheckF ok cls ms = true) : False := by
  simp only [sumCheckF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hms, hlt⟩ := h
  set P : Fin Cell.N → Fin Cell.N → ℤ := fun o v =>
    if v = o then 0 else costS (mulOf ms (degR G o)) (degR G o) (degR G v) (ar G o v) (cRR G o v) with hP
  -- the upper bound
  have up : ∑ o, ∑ v, P o v ≤ ∑ o, rhsS (mulOf ms (degR G o)) (∑ u, rhoAct G u) (degR G o) :=
    sum_le_sum (fun o _ => sum_root G red blue (mulOf ms (degR G o)) (mulOf_ok ms hms _) o)
  have hT : ∑ u, rhoAct G u = totS cls := by
    rw [rhoAct_total, cardNVc, totS, ← wfiber1 G cls hnd hmem hcnt fZ]
    rfl
  rw [hT, wfiber1 G cls hnd hmem hcnt (fun d => rhsS (mulOf ms d) (totS cls) d)] at up
  -- the lower bound
  have sw : ∑ o, ∑ v, P o v = ∑ o, ∑ v, P v o := sum_comm
  have lo : ∀ o v, (if v = o then 0 else pairLo ms ok (degR G o) (degR G v)) ≤ P o v + P v o := by
    intro o v
    by_cases e : v = o
    · simp [hP, e]
    · have ne : o ≠ v := Ne.symm e
      have h1 := pairLo_le G red blue ms ok hok ne
      simp only [hP, e, ne, ↓reduceIte]
      rw [ar_symm G v o, cRR_comm G v o]
      exact h1
  have lo2 := sum_le_sum (fun o (_ : o ∈ univ) => sum_le_sum (fun v (_ : v ∈ univ) => lo o v))
  simp only [sum_add_distrib] at lo2
  rw [← sw] at lo2
  have rowL : ∀ o, ∑ v, (if v = o then 0 else pairLo ms ok (degR G o) (degR G v)) =
      (cls.map (fun pq => pq.2 * pairLo ms ok (degR G o) pq.1)).sum - pairLo ms ok (degR G o) (degR G o) := by
    intro o
    have sp : ∀ v, (if v = o then 0 else pairLo ms ok (degR G o) (degR G v)) =
        pairLo ms ok (degR G o) (degR G v) - (if v = o then pairLo ms ok (degR G o) (degR G o) else 0) := by
      intro v; by_cases e : v = o
      · subst e; simp
      · simp [e]
    rw [sum_congr rfl (fun v _ => sp v), sum_sub_distrib, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    rw [wfiber1 G cls hnd hmem hcnt (fun d => pairLo ms ok (degR G o) d)]
  simp only [rowL] at lo2
  rw [wfiber1 G cls hnd hmem hcnt (fun d => (cls.map (fun pq => pq.2 * pairLo ms ok d pq.1)).sum -
    pairLo ms ok d d)] at lo2
  linarith

include hnd hmem hcnt red blue in
/-- No graph of the cell has the classes `cls` if `sumCheck` accepts them. -/
theorem sumCheck_sound (ms : List (ℤ × Mul7)) (tab : CTab) (h : sumCheck cls ms tab = true) : False := by
  simp only [sumCheck, Bool.and_eq_true] at h
  exact sumCheckF_sound G cls hnd hmem hcnt red blue (okTab (tabKeep tab))
    (fun o v ne => okTabW_real G cls hnd hmem hcnt red blue tab h.1 ne) ms h.2

end Sound6

/-- A histogram over `vals` whose classes pass `sumCheck` does not occur. -/
theorem noHist_of_sum (vals hv : List ℕ) (ms : List (ℤ × Mul7)) (tab : CTab)
    (hnd : ((clsOf vals hv).map Prod.fst).Nodup) (h : sumCheck (clsOf vals hv) ms tab = true) : NoHist vals hv := by
  intro G _ red blue hdeg hcount
  obtain ⟨hmem, hcnt⟩ := clsOf_mem vals hv G hdeg hcount
  exact sumCheck_sound G (clsOf vals hv) hnd hmem hcnt red blue ms tab h

end LeapsInBounds.Proofs.BookRamseyGen
