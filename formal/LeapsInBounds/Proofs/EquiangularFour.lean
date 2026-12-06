module

public import LeapsInBounds.Statements.EquiangularLines
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seven equiangular lines in dimension four

The registry attributes the value to J. Haantjes (1948). Sam Winnick,
*Real equiangular lines and related codes* (2019), Theorem 3.3.3, uses a
normalized Seidel matrix to exclude seven lines. We use the same choice of
representatives and work directly with the Gram matrix.

Every five-vector Gram determinant vanishes. For the fifteen minors containing
the initial vector the determinant has seven possible polynomial forms. After
removing powers of `1 ± a` they have disjoint roots, so all fifteen minors
have the same form. A finite check forces the six remaining vectors to have
constant mutual inner product. Their five differences from one of them
are then independent, contradicting the dimension.
-/

namespace LeapsInBounds.Proofs.EquiangularFour

open RealInnerProductSpace
open scoped BigOperators Matrix

private abbrev V := EuclideanSpace ℝ (Fin 4)

private theorem five_det_zero (v : Fin 5 → V) : (Matrix.gram ℝ v).det = 0 := by
  by_contra hn
  have hc := (Matrix.linearIndependent_of_det_gram_ne_zero hn).fintype_card_le_finrank
  simp at hc

/-- Six unit vectors with constant mutual inner product below one cannot lie in dimension four. -/
public theorem constant_impossible (y : Fin 6 → EuclideanSpace ℝ (Fin 4)) (c : ℝ) (hc : c < 1)
    (self : ∀ i, ⟪y i, y i⟫ = 1) (off : ∀ i j, i ≠ j → ⟪y i, y j⟫ = c) : False := by
  let w (i : Fin 5) := y i.castSucc - y (Fin.last 5)
  have dual (i j : Fin 5) : ⟪w i, y j.castSucc⟫ = if i = j then 1 - c else 0 := by
    rw [show w i = _ from rfl, inner_sub_left, off _ _ (Fin.castSucc_ne_last j).symm]
    split_ifs with h
    · subst j
      rw [self]
    · rw [off _ _ (fun hij => h (Fin.castSucc_injective _ hij)), sub_self]
  have hi : LinearIndependent ℝ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have h := congrArg (fun z : V => ⟪z, y j.castSucc⟫) hg
    simp only [sum_inner, real_inner_smul_left, dual, inner_zero_left, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact (mul_eq_zero.mp h).resolve_right (by linarith)
  simpa using hi.fintype_card_le_finrank

private def model (a p q r s t u : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1,a,a,a,a; a,1,p,q,s; a,p,1,r,t; a,q,r,1,u; a,s,t,u,1]

-- Two steps of Laplace expansion. Keeping precisely the order of the finite
-- sum makes the connection to Mathlib's determinant definitional.
private def cubic (a b c d e f g h i : ℝ) : ℝ :=
  a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g

private def quartic (a b c d e f g h i j k l m n o p : ℝ) : ℝ :=
  (-1)^0 * a * cubic f g h j k l n o p + (
  (-1)^1 * b * cubic e g h i k l m o p + (
  (-1)^2 * c * cubic e f h i j l m n p + (
  (-1)^3 * d * cubic e f g i j k m n o + 0)))

private def expansion (a p q r s t u : ℝ) : ℝ :=
  (-1)^0 * 1 * quartic 1 p q s p 1 r t q r 1 u s t u 1 + (
  (-1)^1 * a * quartic a p q s a 1 r t a r 1 u a t u 1 + (
  (-1)^2 * a * quartic a 1 q s a p r t a q 1 u a s u 1 + (
  (-1)^3 * a * quartic a 1 p s a p 1 t a q r u a s t 1 + (
  (-1)^4 * a * quartic a 1 p q a p 1 r a q r 1 a s t u + 0))))

private theorem det_model (a p q r s t u : ℝ) :
    (model a p q r s t u).det = expansion a p q r s t u := by
  simp only [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
    Matrix.det_fin_three, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl

-- The subscript counts triangles with negative sign product among the ten
-- triangles on five vertices. The six bits below are in column order.
private inductive Shape where
  | t0 | t3 | t4 | t5 | t6 | t7 | t10
  deriving DecidableEq

private def kind : Bool → Bool → Bool → Bool → Bool → Bool → Shape
  | false, false, false, false, false, false => .t0
  | true, false, false, false, false, false => .t3
  | false, true, false, false, false, false => .t3
  | true, true, false, false, false, false => .t4
  | false, false, true, false, false, false => .t3
  | true, false, true, false, false, false => .t4
  | false, true, true, false, false, false => .t4
  | true, true, true, false, false, false => .t7
  | false, false, false, true, false, false => .t3
  | true, false, false, true, false, false => .t4
  | false, true, false, true, false, false => .t4
  | true, true, false, true, false, false => .t3
  | false, false, true, true, false, false => .t6
  | true, false, true, true, false, false => .t5
  | false, true, true, true, false, false => .t5
  | true, true, true, true, false, false => .t6
  | false, false, false, false, true, false => .t3
  | true, false, false, false, true, false => .t4
  | false, true, false, false, true, false => .t6
  | true, true, false, false, true, false => .t5
  | false, false, true, false, true, false => .t4
  | true, false, true, false, true, false => .t3
  | false, true, true, false, true, false => .t5
  | true, true, true, false, true, false => .t6
  | false, false, false, true, true, false => .t4
  | true, false, false, true, true, false => .t7
  | false, true, false, true, true, false => .t5
  | true, true, false, true, true, false => .t6
  | false, false, true, true, true, false => .t5
  | true, false, true, true, true, false => .t6
  | false, true, true, true, true, false => .t4
  | true, true, true, true, true, false => .t7
  | false, false, false, false, false, true => .t3
  | true, false, false, false, false, true => .t6
  | false, true, false, false, false, true => .t4
  | true, true, false, false, false, true => .t5
  | false, false, true, false, false, true => .t4
  | true, false, true, false, false, true => .t5
  | false, true, true, false, false, true => .t3
  | true, true, true, false, false, true => .t6
  | false, false, false, true, false, true => .t4
  | true, false, false, true, false, true => .t5
  | false, true, false, true, false, true => .t7
  | true, true, false, true, false, true => .t6
  | false, false, true, true, false, true => .t5
  | true, false, true, true, false, true => .t4
  | false, true, true, true, false, true => .t6
  | true, true, true, true, false, true => .t7
  | false, false, false, false, true, true => .t4
  | true, false, false, false, true, true => .t5
  | false, true, false, false, true, true => .t5
  | true, true, false, false, true, true => .t4
  | false, false, true, false, true, true => .t7
  | true, false, true, false, true, true => .t6
  | false, true, true, false, true, true => .t6
  | true, true, true, false, true, true => .t7
  | false, false, false, true, true, true => .t3
  | true, false, false, true, true, true => .t6
  | false, true, false, true, true, true => .t6
  | true, true, false, true, true, true => .t7
  | false, false, true, true, true, true => .t6
  | true, false, true, true, true, true => .t7
  | false, true, true, true, true, true => .t7
  | true, true, true, true, true, true => .t10

-- The determinant factors into a core polynomial and powers of `1 ± a`.
private def core : Shape → ℝ → ℝ
  | .t0, a => 1 + 4 * a
  | .t3, a => 1 + a - 8 * a^2
  | .t4, a => 1 + 2 * a - 7 * a^2 - 12 * a^3
  | .t5, a => 1 - 10 * a^2 + 25 * a^4
  | .t6, a => 1 - 2 * a - 7 * a^2 + 12 * a^3
  | .t7, a => 1 - a - 8 * a^2
  | .t10, a => 1 - 4 * a

private def factor : Shape → ℝ → ℝ
  | .t0, a => (1 - a)^4 * (1 + a)^0
  | .t3, a => (1 - a)^2 * (1 + a)^1
  | .t4, a => (1 - a)^2 * (1 + a)^0
  | .t5, a => (1 - a)^0 * (1 + a)^0
  | .t6, a => (1 - a)^0 * (1 + a)^2
  | .t7, a => (1 - a)^1 * (1 + a)^2
  | .t10, a => (1 - a)^0 * (1 + a)^4

private def signed (a : ℝ) (b : Bool) : ℝ := if b then -a else a

private theorem signed_det (a : ℝ) (p q r s t u : Bool) :
    (model a (signed a p) (signed a q) (signed a r) (signed a s) (signed a t) (signed a u)).det =
    factor (kind p q r s t u) a * core (kind p q r s t u) a := by
  rw [det_model]
  cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> cases u <;>
    simp only [expansion, quartic, cubic, signed, kind, core, factor, Bool.false_eq_true, ite_false, ite_true] <;> ring

private theorem core_zero {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1) (k : Shape)
    (h : factor k a * core k a = 0) : core k a = 0 := by
  apply (mul_eq_zero.mp h).resolve_left
  have hm : 0 < 1 - a := by linarith
  have hp : 0 < 1 + a := by linarith
  cases k <;> unfold factor <;> positivity

-- Distinct core polynomials are coprime over the rationals.
private theorem root_unique (a : ℝ) (k l : Shape) (h : core k a = 0) (j : core l a = 0) : k = l := by
  cases k <;> cases l <;> first | rfl | (exfalso; simp only [core] at h j; grobner)

-- Only the fifteen upper-triangular signs on the last six vectors are free.
-- The premise tests the four-subsets in increasing order of their largest vertex.
private def allBits (p : Bool → Bool) : Bool := p false && p true

private theorem allBits_iff {p : Bool → Bool} : allBits p = true ↔ ∀ b, p b = true := by
  constructor
  · intro h b
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    cases b <;> assumption
  · intro h
    exact Bool.and_eq_true_iff.mpr ⟨h false, h true⟩

private def rigidTest (b01 b02 b12 b03 b13 b23 b04 b14 b24 b34 b05 b15 b25 b35 b45 : Bool) : Bool :=
  let firstShape := kind b01 b02 b12 b03 b13 b23
  !(decide (kind b01 b02 b12 b04 b14 b24 = firstShape) &&
    decide (kind b01 b03 b13 b04 b14 b34 = firstShape) &&
    decide (kind b02 b03 b23 b04 b24 b34 = firstShape) &&
    decide (kind b12 b13 b23 b14 b24 b34 = firstShape) &&
    decide (kind b01 b02 b12 b05 b15 b25 = firstShape) &&
    decide (kind b01 b03 b13 b05 b15 b35 = firstShape) &&
    decide (kind b02 b03 b23 b05 b25 b35 = firstShape) &&
    decide (kind b12 b13 b23 b15 b25 b35 = firstShape) &&
    decide (kind b01 b04 b14 b05 b15 b45 = firstShape) &&
    decide (kind b02 b04 b24 b05 b25 b45 = firstShape) &&
    decide (kind b12 b14 b24 b15 b25 b45 = firstShape) &&
    decide (kind b03 b04 b34 b05 b35 b45 = firstShape) &&
    decide (kind b13 b14 b34 b15 b35 b45 = firstShape) &&
    decide (kind b23 b24 b34 b25 b35 b45 = firstShape)) ||
    (decide (b02 = b01) &&
    decide (b12 = b01) &&
    decide (b03 = b01) &&
    decide (b13 = b01) &&
    decide (b23 = b01) &&
    decide (b04 = b01) &&
    decide (b14 = b01) &&
    decide (b24 = b01) &&
    decide (b34 = b01) &&
    decide (b05 = b01) &&
    decide (b15 = b01) &&
    decide (b25 = b01) &&
    decide (b35 = b01) &&
    decide (b45 = b01))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem all_rigid :
    (allBits fun b01 => allBits fun b02 => allBits fun b12 =>
      allBits fun b03 => allBits fun b13 => allBits fun b23 =>
      allBits fun b04 => allBits fun b14 => allBits fun b24 =>
      allBits fun b34 => allBits fun b05 => allBits fun b15 =>
      allBits fun b25 => allBits fun b35 => allBits fun b45 =>
      rigidTest b01 b02 b12 b03 b13 b23 b04 b14 b24 b34 b05 b15 b25 b35 b45) = true := by decide +kernel

private theorem rigid : ∀ b01 b02 b12 b03 b13 b23 b04 b14 b24 b34 b05 b15 b25 b35 b45 : Bool,
    kind b01 b02 b12 b04 b14 b24 = kind b01 b02 b12 b03 b13 b23 →
    kind b01 b03 b13 b04 b14 b34 = kind b01 b02 b12 b03 b13 b23 →
    kind b02 b03 b23 b04 b24 b34 = kind b01 b02 b12 b03 b13 b23 →
    kind b12 b13 b23 b14 b24 b34 = kind b01 b02 b12 b03 b13 b23 →
    kind b01 b02 b12 b05 b15 b25 = kind b01 b02 b12 b03 b13 b23 →
    kind b01 b03 b13 b05 b15 b35 = kind b01 b02 b12 b03 b13 b23 →
    kind b02 b03 b23 b05 b25 b35 = kind b01 b02 b12 b03 b13 b23 →
    kind b12 b13 b23 b15 b25 b35 = kind b01 b02 b12 b03 b13 b23 →
    kind b01 b04 b14 b05 b15 b45 = kind b01 b02 b12 b03 b13 b23 →
    kind b02 b04 b24 b05 b25 b45 = kind b01 b02 b12 b03 b13 b23 →
    kind b12 b14 b24 b15 b25 b45 = kind b01 b02 b12 b03 b13 b23 →
    kind b03 b04 b34 b05 b35 b45 = kind b01 b02 b12 b03 b13 b23 →
    kind b13 b14 b34 b15 b35 b45 = kind b01 b02 b12 b03 b13 b23 →
    kind b23 b24 b34 b25 b35 b45 = kind b01 b02 b12 b03 b13 b23 →
    b02 = b01 ∧ b12 = b01 ∧ b03 = b01 ∧ b13 = b01 ∧ b23 = b01 ∧ b04 = b01 ∧ b14 = b01 ∧
    b24 = b01 ∧ b34 = b01 ∧ b05 = b01 ∧ b15 = b01 ∧ b25 = b01 ∧ b35 = b01 ∧ b45 = b01 := by
  intro b01 b02 b12 b03 b13 b23 b04 b14 b24 b34 b05 b15 b25 b35 b45
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have cert := all_rigid
  simp only [allBits_iff] at cert
  have t := cert b01 b02 b12 b03 b13 b23 b04 b14 b24 b34 b05 b15 b25 b35 b45
  simpa [rigidTest, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, and_assoc] using t

private theorem subset_root {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1)
    (o : V) (y : Fin 6 → V) (sg : Fin 6 → Fin 6 → Bool)
    (ho : ⟪o, o⟫ = 1) (hy : ∀ i, ⟪y i, y i⟫ = 1)
    (hb : ∀ i, ⟪o, y i⟫ = a)
    (hs : ∀ i j, i < j → ⟪y i, y j⟫ = signed a (sg i j))
    (i j k l : Fin 6) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    core (kind (sg i j) (sg i k) (sg j k) (sg i l) (sg j l) (sg k l)) a = 0 := by
  have hik := lt_trans hij hjk
  have hjl := lt_trans hjk hkl
  have hil := lt_trans hik hkl
  let v : Fin 5 → V := ![o, y i, y j, y k, y l]
  have hM : Matrix.gram ℝ v = model a (signed a (sg i j)) (signed a (sg i k))
      (signed a (sg j k)) (signed a (sg i l)) (signed a (sg j l)) (signed a (sg k l)) := by
    ext x z
    fin_cases x <;> fin_cases z
    · exact ho
    · exact hb i
    · exact hb j
    · exact hb k
    · exact hb l
    · exact (real_inner_comm _ _).trans (hb i)
    · exact hy i
    · exact hs i j hij
    · exact hs i k hik
    · exact hs i l hil
    · exact (real_inner_comm _ _).trans (hb j)
    · exact (real_inner_comm _ _).trans (hs i j hij)
    · exact hy j
    · exact hs j k hjk
    · exact hs j l hjl
    · exact (real_inner_comm _ _).trans (hb k)
    · exact (real_inner_comm _ _).trans (hs i k hik)
    · exact (real_inner_comm _ _).trans (hs j k hjk)
    · exact hy k
    · exact hs k l hkl
    · exact (real_inner_comm _ _).trans (hb l)
    · exact (real_inner_comm _ _).trans (hs i l hil)
    · exact (real_inner_comm _ _).trans (hs j l hjl)
    · exact (real_inner_comm _ _).trans (hs k l hkl)
    · exact hy l
  have hd := five_det_zero v
  rw [hM, signed_det] at hd
  exact core_zero ha hlt _ hd

private theorem constant_sign (a : ℝ) (sg : Fin 6 → Fin 6 → Bool)
    (root : ∀ i j k l : Fin 6, i < j → j < k → k < l →
      core (kind (sg i j) (sg i k) (sg j k) (sg i l) (sg j l) (sg k l)) a = 0)
    (i j : Fin 6) (h : i < j) : sg i j = sg 0 1 := by
  have h0123 := root 0 1 2 3 (by decide) (by decide) (by decide)
  have h0124 := root 0 1 2 4 (by decide) (by decide) (by decide)
  have h0134 := root 0 1 3 4 (by decide) (by decide) (by decide)
  have h0234 := root 0 2 3 4 (by decide) (by decide) (by decide)
  have h1234 := root 1 2 3 4 (by decide) (by decide) (by decide)
  have h0125 := root 0 1 2 5 (by decide) (by decide) (by decide)
  have h0135 := root 0 1 3 5 (by decide) (by decide) (by decide)
  have h0235 := root 0 2 3 5 (by decide) (by decide) (by decide)
  have h1235 := root 1 2 3 5 (by decide) (by decide) (by decide)
  have h0145 := root 0 1 4 5 (by decide) (by decide) (by decide)
  have h0245 := root 0 2 4 5 (by decide) (by decide) (by decide)
  have h1245 := root 1 2 4 5 (by decide) (by decide) (by decide)
  have h0345 := root 0 3 4 5 (by decide) (by decide) (by decide)
  have h1345 := root 1 3 4 5 (by decide) (by decide) (by decide)
  have h2345 := root 2 3 4 5 (by decide) (by decide) (by decide)
  obtain ⟨e02, e12, e03, e13, e23, e04, e14, e24, e34, e05, e15, e25, e35, e45⟩ :=
    rigid (sg 0 1) (sg 0 2) (sg 1 2) (sg 0 3) (sg 1 3) (sg 2 3) (sg 0 4) (sg 1 4) (sg 2 4) (sg 3 4) (sg 0 5) (sg 1 5) (sg 2 5) (sg 3 5) (sg 4 5)
      (root_unique a _ _ h0124 h0123)
      (root_unique a _ _ h0134 h0123)
      (root_unique a _ _ h0234 h0123)
      (root_unique a _ _ h1234 h0123)
      (root_unique a _ _ h0125 h0123)
      (root_unique a _ _ h0135 h0123)
      (root_unique a _ _ h0235 h0123)
      (root_unique a _ _ h1235 h0123)
      (root_unique a _ _ h0145 h0123)
      (root_unique a _ _ h0245 h0123)
      (root_unique a _ _ h1245 h0123)
      (root_unique a _ _ h0345 h0123)
      (root_unique a _ _ h1345 h0123)
      (root_unique a _ _ h2345 h0123)
  fin_cases i <;> fin_cases j
  · exact False.elim ((by decide : ¬ (0 : Fin 6) < 0) h)
  · rfl
  · exact e02
  · exact e03
  · exact e04
  · exact e05
  · exact False.elim ((by decide : ¬ (1 : Fin 6) < 0) h)
  · exact False.elim ((by decide : ¬ (1 : Fin 6) < 1) h)
  · exact e12
  · exact e13
  · exact e14
  · exact e15
  · exact False.elim ((by decide : ¬ (2 : Fin 6) < 0) h)
  · exact False.elim ((by decide : ¬ (2 : Fin 6) < 1) h)
  · exact False.elim ((by decide : ¬ (2 : Fin 6) < 2) h)
  · exact e23
  · exact e24
  · exact e25
  · exact False.elim ((by decide : ¬ (3 : Fin 6) < 0) h)
  · exact False.elim ((by decide : ¬ (3 : Fin 6) < 1) h)
  · exact False.elim ((by decide : ¬ (3 : Fin 6) < 2) h)
  · exact False.elim ((by decide : ¬ (3 : Fin 6) < 3) h)
  · exact e34
  · exact e35
  · exact False.elim ((by decide : ¬ (4 : Fin 6) < 0) h)
  · exact False.elim ((by decide : ¬ (4 : Fin 6) < 1) h)
  · exact False.elim ((by decide : ¬ (4 : Fin 6) < 2) h)
  · exact False.elim ((by decide : ¬ (4 : Fin 6) < 3) h)
  · exact False.elim ((by decide : ¬ (4 : Fin 6) < 4) h)
  · exact e45
  · exact False.elim ((by decide : ¬ (5 : Fin 6) < 0) h)
  · exact False.elim ((by decide : ¬ (5 : Fin 6) < 1) h)
  · exact False.elim ((by decide : ¬ (5 : Fin 6) < 2) h)
  · exact False.elim ((by decide : ¬ (5 : Fin 6) < 3) h)
  · exact False.elim ((by decide : ¬ (5 : Fin 6) < 4) h)
  · exact False.elim ((by decide : ¬ (5 : Fin 6) < 5) h)

private theorem exclude_seven (v : Fin 7 → V) (hv : EquiangularLines.IsEquiangular v) : False := by
  obtain ⟨unit, a, hlt, habs⟩ := hv
  let o := v 0
  let y (i : Fin 6) := if 0 ≤ ⟪o, v i.succ⟫ then v i.succ else -v i.succ
  have ha : 0 ≤ a := by rw [← habs 0 1 (by decide)]; exact abs_nonneg _
  have ho : ⟪o, o⟫ = 1 := by simp [o, unit]
  have hy (i : Fin 6) : ⟪y i, y i⟫ = 1 := by
    unfold y
    split <;> simp [unit]
  have hb (i : Fin 6) : ⟪o, y i⟫ = a := by
    have h : |⟪o, v i.succ⟫| = a := habs 0 i.succ (Fin.succ_ne_zero i).symm
    unfold y
    split <;> rename_i hh
    · rwa [abs_of_nonneg hh] at h
    · rw [inner_neg_right]
      rwa [abs_of_neg (lt_of_not_ge hh)] at h
  have hpair (i j : Fin 6) (h : i ≠ j) : |⟪y i, y j⟫| = a := by
    have hp := habs i.succ j.succ (fun e => h (Fin.succ_injective _ e))
    unfold y
    split <;> split <;> simpa only [inner_neg_left, inner_neg_right, neg_neg, abs_neg] using hp
  let sg (i j : Fin 6) := decide (⟪y i, y j⟫ < 0)
  have hs (i j : Fin 6) (h : i < j) : ⟪y i, y j⟫ = signed a (sg i j) := by
    have he := hpair i j h.ne
    by_cases hn : ⟪y i, y j⟫ < 0
    · rw [abs_of_neg hn] at he
      simp [signed, sg, hn, ← he]
    · rw [abs_of_nonneg (le_of_not_gt hn)] at he
      simpa only [signed, sg, decide_eq_false hn, Bool.false_eq_true, ite_false] using he
  have signs := constant_sign a sg (subset_root ha hlt o y sg ho hy hb hs)
  let c := signed a (sg 0 1)
  have hc : c < 1 := by unfold c signed; split <;> linarith
  have hup (i j : Fin 6) (h : i < j) : ⟪y i, y j⟫ = c := by
    rw [hs i j h]
    exact congrArg (signed a) (signs i j h)
  apply constant_impossible y c hc hy
  intro i j h
  rcases lt_or_gt_of_ne h with hh | hh
  · exact hup i j hh
  · rw [real_inner_comm]; exact hup j i hh

/-- At most six pairwise equiangular real lines can lie in dimension four. -/
public theorem upper : EquiangularLines.UpperBound 4 6 := by
  intro m x hx
  by_contra! h
  let e := Fin.castLEEmb (show 7 ≤ m by omega)
  apply exclude_seven (x ∘ e)
  obtain ⟨hn, a, ha, hp⟩ := hx
  exact ⟨fun i => hn (e i), a, ha, fun i j hne => hp _ _ (e.injective.ne hne)⟩

end LeapsInBounds.Proofs.EquiangularFour
