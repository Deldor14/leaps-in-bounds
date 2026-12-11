module

public import LeapsInBounds.Statements.RectilinearCrossing
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic

/-!
# Rectilinear crossing number lower bounds via k-edges and allowable sequences

Proves `LowerBound n (hill n)` for every `n`, where
`hill n = (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) / 4`
is the Harary–Hill bound, following the k-edge / allowable-sequence proof of
Ábrego and Fernández-Merchant (2005) and Lovász, Vesztergombi, Wagner and Welzl (2004).
-/

namespace LeapsInBounds.Proofs.RectilinearCrossingKEdge

open RectilinearCrossing Finset

public abbrev Plane := ℝ × ℝ

/-! ## Section 1: Orientation and the 4-point crossing / separation identity -/

@[expose] public def orient (a b c : Plane) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private theorem orient_ne_zero {a b c : Plane} (hab : a ≠ b)
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set Plane)) : orient a b c ≠ 0 := by
  intro hd
  apply hcol
  have rep : ∃ t : ℝ, c = t • (b - a) + a := by
    unfold orient at hd
    by_cases h : b.1 - a.1 = 0
    · have h' : b.2 - a.2 ≠ 0 := by
        intro hz
        exact hab (Prod.ext (by linarith) (by linarith))
      refine ⟨(c.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
      · change c.1 = _ / _ * (b.1 - a.1) + a.1
        rw [h, mul_zero, zero_add]
        rw [h, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
        linarith [hd.resolve_left h']
      · change c.2 = _ / _ * (b.2 - a.2) + a.2
        field_simp
        ring
    · refine ⟨(c.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
      · change c.1 = _ / _ * (b.1 - a.1) + a.1
        field_simp
        ring
      · change c.2 = _ / _ * (b.2 - a.2) + a.2
        field_simp
        linarith only [hd]
  apply (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set Plane))).mpr
  refine ⟨b - a, fun z hz => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact rep

private theorem orient_ne_zero_gp {n : ℕ} {p : Fin n → Plane} (hp : GeneralPosition p)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    orient (p i) (p j) (p k) ≠ 0 :=
  orient_ne_zero (hp.1.ne hij) (hp.2 i j k hij hik hjk)

private theorem orient_swap_ab (a b c : Plane) : orient b a c = -orient a b c := by
  unfold orient; ring

private theorem orient_cyc (a b c : Plane) : orient b c a = orient a b c := by
  unfold orient; ring

private theorem orient_swap_bc (a b c : Plane) : orient a c b = -orient a b c := by
  unfold orient; ring

private theorem mem_normalized (a b : Plane) {A B : ℝ} (h : 0 < A * B) :
    (A + B)⁻¹ • (A • a + B • b) ∈ segment ℝ a b := by
  have hs : A + B ≠ 0 := by
    rcases mul_pos_iff.mp h with hh | hh <;> linarith
  have hdiv {X Y : ℝ} (hxy : 0 < X * Y) : 0 ≤ X / (X + Y) := by
    rcases mul_pos_iff.mp hxy with hh | hh
    · exact div_nonneg hh.1.le (add_nonneg hh.1.le hh.2.le)
    · exact div_nonneg_of_nonpos hh.1.le (add_nonpos hh.1.le hh.2.le)
  refine ⟨A / (A + B), B / (A + B), hdiv h, ?_, ?_, ?_⟩
  · simpa [add_comm B A] using hdiv (by simpa [mul_comm] using h : 0 < B * A)
  · rw [← add_div, div_self hs]
  · simp [smul_add, smul_smul, div_eq_inv_mul]

private theorem meet {a b c d : Plane} {A B C D : ℝ}
    (hab : 0 < A * B) (hcd : 0 < C * D) (hs : A + B + C + D = 0)
    (hv : A • a + B • b + C • c + D • d = 0) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
  refine ⟨_, mem_normalized a b hab, ?_⟩
  have hsum : C + D = -(A + B) := by linarith
  have hvec : C • c + D • d = -(A • a + B • b) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = A • a + B • b + C • c + D • d := by abel
      _ = 0 := hv
  simpa only [hsum, hvec, inv_neg, neg_smul, smul_neg, neg_neg] using mem_normalized c d hcd

/-- Number of points strictly to the left of the directed line `p u → p v`. -/
@[expose] public noncomputable def leftCount {n : ℕ} (p : Fin n → Plane) (u v : Fin n) : ℕ :=
  (univ.filter (fun w => 0 < orient (p u) (p v) (p w))).card

/-- The set of separating pairs of edges/vertices: `(u, v, x, y)` with `u < v`,
`orient (p u) (p v) (p x) > 0`, and `orient (p u) (p v) (p y) < 0`. -/
private noncomputable def sepTuples {n : ℕ} (p : Fin n → Plane) :
    Finset (Fin n × Fin n × Fin n × Fin n) :=
  univ.filter (fun q => q.1 < q.2.1 ∧
    0 < orient (p q.1) (p q.2.1) (p q.2.2.1) ∧
    orient (p q.1) (p q.2.1) (p q.2.2.2) < 0)

private theorem card_sepTuples {n : ℕ} (p : Fin n → Plane) :
    (sepTuples p).card =
      ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), leftCount p u v * leftCount p v u := by
  classical
  have h1 : (sepTuples p).card =
      ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
        ((univ.filter (fun x => 0 < orient (p u) (p v) (p x))) ×ˢ
         (univ.filter (fun y => orient (p u) (p v) (p y) < 0))).card := by
    rw [Finset.sum_sigma']
    have hcard : (sepTuples p).card =
        ∑ uv ∈ univ.sigma (fun u : Fin n => univ.filter (fun v => u < v)),
          ((sepTuples p).filter (fun q => q.1 = uv.1 ∧ q.2.1 = uv.2)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨u, v, x, y⟩
        simp only [mem_biUnion, mem_sigma, mem_univ, mem_filter, true_and, sepTuples]
        constructor
        · rintro ⟨huv, hx, hy⟩
          exact ⟨⟨u, v⟩, huv, ⟨huv, hx, hy⟩, rfl, rfl⟩
        · rintro ⟨⟨u', v'⟩, _, hmem, rfl, rfl⟩
          exact hmem
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hqa hqb
        simp only [mem_filter] at hqa hqb
        exact hab (Sigma.ext (hqa.2.1.symm.trans hqb.2.1) (heq_of_eq (hqa.2.2.symm.trans hqb.2.2)))
    rw [hcard]
    refine Finset.sum_congr rfl fun uv huv => ?_
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at huv
    refine Finset.card_bij (fun q _ => (q.2.2.1, q.2.2.2)) ?_ ?_ ?_
    · rintro ⟨u, v, x, y⟩ hq
      simp only [mem_filter, sepTuples, mem_univ, true_and] at hq
      rcases hq with ⟨⟨_, hx, hy⟩, rfl, rfl⟩
      simp [hx, hy]
    · rintro ⟨a1, b1, c1, d1⟩ hq1 ⟨a2, b2, c2, d2⟩ hq2 heq
      simp only [mem_filter, sepTuples, mem_univ, true_and] at hq1 hq2
      simp only [Prod.mk.injEq] at heq
      rcases hq1 with ⟨_, rfl, rfl⟩
      rcases hq2 with ⟨_, rfl, rfl⟩
      simp [heq.1, heq.2]
    · intro xy hxy
      simp only [mem_product, mem_filter, mem_univ, true_and] at hxy
      exact ⟨(uv.1, uv.2, xy.1, xy.2), by simp [sepTuples, huv, hxy.1, hxy.2], rfl⟩
  rw [h1]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.card_product]
  congr 1
  unfold leftCount
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  rw [orient_swap_ab]
  exact neg_lt_zero

/-- The 4-element vertex set of a tuple `(a, b, c, d)`. -/
private def qVerts {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

private theorem four_sign_lemma {A B C D : ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hs : A + B + C + D = 0) :
    let s : ℕ :=
      (if 0 < A * B then 1 else 0) + (if 0 < A * C then 1 else 0) +
      (if 0 < A * D then 1 else 0) + (if 0 < B * C then 1 else 0) +
      (if 0 < B * D then 1 else 0) + (if 0 < C * D then 1 else 0)
    (0 < A * B * C * D ∧ s = 2) ∨ (s = 3) := by
  intro s
  have ip {x : ℝ} (h : 0 < x) : (if 0 < x then (1 : ℕ) else 0) = 1 := by simp [h]
  have ineg {x : ℝ} (h : x < 0) : (if 0 < x then (1 : ℕ) else 0) = 0 := by simp [h.not_gt]
  have hA' : 0 < A ∨ A < 0 := hA.lt_or_gt.symm
  have hB' : 0 < B ∨ B < 0 := hB.lt_or_gt.symm
  have hC' : 0 < C ∨ C < 0 := hC.lt_or_gt.symm
  have hD' : 0 < D ∨ D < 0 := hD.lt_or_gt.symm
  rcases hA' with hA' | hA' <;> rcases hB' with hB' | hB' <;>
    rcases hC' with hC' | hC' <;> rcases hD' with hD' | hD'
  · linarith
  · right; dsimp only [s]
    rw [ip (mul_pos hA' hB'), ip (mul_pos hA' hC'), ineg (mul_neg_of_pos_of_neg hA' hD'),
        ip (mul_pos hB' hC'), ineg (mul_neg_of_pos_of_neg hB' hD'),
        ineg (mul_neg_of_pos_of_neg hC' hD')]
  · right; dsimp only [s]
    rw [ip (mul_pos hA' hB'), ineg (mul_neg_of_pos_of_neg hA' hC'), ip (mul_pos hA' hD'),
        ineg (mul_neg_of_pos_of_neg hB' hC'), ip (mul_pos hB' hD'),
        ineg (mul_neg_of_neg_of_pos hC' hD')]
  · left; refine ⟨by nlinarith [mul_pos hA' hB', mul_pos_of_neg_of_neg hC' hD'], ?_⟩
    dsimp only [s]
    rw [ip (mul_pos hA' hB'), ineg (mul_neg_of_pos_of_neg hA' hC'),
        ineg (mul_neg_of_pos_of_neg hA' hD'), ineg (mul_neg_of_pos_of_neg hB' hC'),
        ineg (mul_neg_of_pos_of_neg hB' hD'), ip (mul_pos_of_neg_of_neg hC' hD')]
  · right; dsimp only [s]
    rw [ineg (mul_neg_of_pos_of_neg hA' hB'), ip (mul_pos hA' hC'), ip (mul_pos hA' hD'),
        ineg (mul_neg_of_neg_of_pos hB' hC'), ineg (mul_neg_of_neg_of_pos hB' hD'),
        ip (mul_pos hC' hD')]
  · left; refine ⟨by nlinarith [mul_pos hA' hC', mul_pos_of_neg_of_neg hB' hD'], ?_⟩
    dsimp only [s]
    rw [ineg (mul_neg_of_pos_of_neg hA' hB'), ip (mul_pos hA' hC'),
        ineg (mul_neg_of_pos_of_neg hA' hD'), ineg (mul_neg_of_neg_of_pos hB' hC'),
        ip (mul_pos_of_neg_of_neg hB' hD'), ineg (mul_neg_of_pos_of_neg hC' hD')]
  · left; refine ⟨by nlinarith [mul_pos hA' hD', mul_pos_of_neg_of_neg hB' hC'], ?_⟩
    dsimp only [s]
    rw [ineg (mul_neg_of_pos_of_neg hA' hB'), ineg (mul_neg_of_pos_of_neg hA' hC'),
        ip (mul_pos hA' hD'), ip (mul_pos_of_neg_of_neg hB' hC'),
        ineg (mul_neg_of_neg_of_pos hB' hD'), ineg (mul_neg_of_neg_of_pos hC' hD')]
  · right; dsimp only [s]
    rw [ineg (mul_neg_of_pos_of_neg hA' hB'), ineg (mul_neg_of_pos_of_neg hA' hC'),
        ineg (mul_neg_of_pos_of_neg hA' hD'), ip (mul_pos_of_neg_of_neg hB' hC'),
        ip (mul_pos_of_neg_of_neg hB' hD'), ip (mul_pos_of_neg_of_neg hC' hD')]
  · right; dsimp only [s]
    rw [ineg (mul_neg_of_neg_of_pos hA' hB'), ineg (mul_neg_of_neg_of_pos hA' hC'),
        ineg (mul_neg_of_neg_of_pos hA' hD'), ip (mul_pos hB' hC'),
        ip (mul_pos hB' hD'), ip (mul_pos hC' hD')]
  · left; refine ⟨by nlinarith [mul_pos_of_neg_of_neg hA' hD', mul_pos hB' hC'], ?_⟩
    dsimp only [s]
    rw [ineg (mul_neg_of_neg_of_pos hA' hB'), ineg (mul_neg_of_neg_of_pos hA' hC'),
        ip (mul_pos_of_neg_of_neg hA' hD'), ip (mul_pos hB' hC'),
        ineg (mul_neg_of_pos_of_neg hB' hD'), ineg (mul_neg_of_pos_of_neg hC' hD')]
  · left; refine ⟨by nlinarith [mul_pos_of_neg_of_neg hA' hC', mul_pos hB' hD'], ?_⟩
    dsimp only [s]
    rw [ineg (mul_neg_of_neg_of_pos hA' hB'), ip (mul_pos_of_neg_of_neg hA' hC'),
        ineg (mul_neg_of_neg_of_pos hA' hD'), ineg (mul_neg_of_pos_of_neg hB' hC'),
        ip (mul_pos hB' hD'), ineg (mul_neg_of_neg_of_pos hC' hD')]
  · right; dsimp only [s]
    rw [ineg (mul_neg_of_neg_of_pos hA' hB'), ip (mul_pos_of_neg_of_neg hA' hC'),
        ip (mul_pos_of_neg_of_neg hA' hD'), ineg (mul_neg_of_pos_of_neg hB' hC'),
        ineg (mul_neg_of_pos_of_neg hB' hD'), ip (mul_pos_of_neg_of_neg hC' hD')]
  · left; refine ⟨by nlinarith [mul_pos_of_neg_of_neg hA' hB', mul_pos hC' hD'], ?_⟩
    dsimp only [s]
    rw [ip (mul_pos_of_neg_of_neg hA' hB'), ineg (mul_neg_of_neg_of_pos hA' hC'),
        ineg (mul_neg_of_neg_of_pos hA' hD'), ineg (mul_neg_of_neg_of_pos hB' hC'),
        ineg (mul_neg_of_neg_of_pos hB' hD'), ip (mul_pos hC' hD')]
  · right; dsimp only [s]
    rw [ip (mul_pos_of_neg_of_neg hA' hB'), ineg (mul_neg_of_neg_of_pos hA' hC'),
        ip (mul_pos_of_neg_of_neg hA' hD'), ineg (mul_neg_of_neg_of_pos hB' hC'),
        ip (mul_pos_of_neg_of_neg hB' hD'), ineg (mul_neg_of_pos_of_neg hC' hD')]
  · right; dsimp only [s]
    rw [ip (mul_pos_of_neg_of_neg hA' hB'), ip (mul_pos_of_neg_of_neg hA' hC'),
        ineg (mul_neg_of_neg_of_pos hA' hD'), ip (mul_pos_of_neg_of_neg hB' hC'),
        ineg (mul_neg_of_neg_of_pos hB' hD'), ineg (mul_neg_of_neg_of_pos hC' hD')]
  · linarith

private theorem card_six_pairs {α : Type*} [DecidableEq α] {I : Finset (α × α)}
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {P1 P2 P3 P4 P5 P6 : Prop} [Decidable P1] [Decidable P2] [Decidable P3]
    [Decidable P4] [Decidable P5] [Decidable P6]
    (h1 : P1 → (c, d) ∈ I) (h2 : P2 → (b, d) ∈ I) (h3 : P3 → (b, c) ∈ I)
    (h4 : P4 → (a, d) ∈ I) (h5 : P5 → (a, c) ∈ I) (h6 : P6 → (a, b) ∈ I) :
    (if P1 then 1 else 0) + (if P2 then 1 else 0) + (if P3 then 1 else 0) +
    (if P4 then 1 else 0) + (if P5 then 1 else 0) + (if P6 then 1 else 0) ≤ I.card := by
  let S6 : Finset (α × α) := {(c, d), (b, d), (b, c), (a, d), (a, c), (a, b)}
  have hsub : (S6.filter (· ∈ I)).card ≤ I.card :=
    Finset.card_le_card (fun uv huv => (mem_filter.mp huv).2)
  refine le_trans ?_ hsub
  rw [Finset.card_filter]
  have hne1 : (c, d) ∉ ({(b, d), (b, c), (a, d), (a, c), (a, b)} : Finset (α × α)) := by
    simp [hbc.symm, hac.symm]
  have hne2 : (b, d) ∉ ({(b, c), (a, d), (a, c), (a, b)} : Finset (α × α)) := by
    simp [hcd.symm, hab.symm]
  have hne3 : (b, c) ∉ ({(a, d), (a, c), (a, b)} : Finset (α × α)) := by
    simp [hab.symm]
  have hne4 : (a, d) ∉ ({(a, c), (a, b)} : Finset (α × α)) := by
    simp [hcd.symm, hbd.symm]
  have hne5 : (a, c) ∉ ({(a, b)} : Finset (α × α)) := by
    simp [hbc.symm]
  change _ ≤ ∑ uv ∈ ({(c, d), (b, d), (b, c), (a, d), (a, c), (a, b)} : Finset (α × α)),
    if uv ∈ I then 1 else 0
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
      Finset.sum_insert hne4, Finset.sum_insert hne5, Finset.sum_singleton]
  have hi {P Q' : Prop} [Decidable P] [Decidable Q'] (h : P → Q') :
      (if P then 1 else 0) ≤ (if Q' then 1 else 0) := by split_ifs with hp hq <;> first | omega | exact (hq (h hp)).elim
  have := hi h1; have := hi h2; have := hi h3; have := hi h4; have := hi h5; have := hi h6
  omega

open Classical in
private theorem quad_bound {n : ℕ} (p : Fin n → Plane) (hp : GeneralPosition p)
    (Q : Finset (Fin n)) (hQ : Q.card = 4) :
    3 ≤ ((crossingPairs p).toFinset.filter (fun q => qVerts q = Q)).card +
        ((sepTuples p).filter (fun q => qVerts q = Q)).card := by
  let e := Q.orderEmbOfFin hQ
  have hQeq' : ({e 0, e 1, e 2, e 3} : Finset (Fin n)) = Q := by
    have hab : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 4) < 1)
    have hbc : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 4) < 2)
    have hcd : e 2 < e 3 := e.strictMono (by decide : (2 : Fin 4) < 3)
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact orderEmbOfFin_mem Q hQ _
    · rw [hQ, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hcd.ne]
      · simp [hbc.ne, (hbc.trans hcd).ne]
      · simp [hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne]
  have hab : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 4) < 1)
  have hbc : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 4) < 2)
  have hcd : e 2 < e 3 := e.strictMono (by decide : (2 : Fin 4) < 3)
  generalize e 0 = a, e 1 = b, e 2 = c, e 3 = d at hab hbc hcd hQeq'
  rename' hQeq' => hQeq
  have hac : a < c := hab.trans hbc
  have had : a < d := hac.trans hcd
  have hbd : b < d := hbc.trans hcd
  let A := orient (p b) (p c) (p d)
  let B := -orient (p a) (p c) (p d)
  let C := orient (p a) (p b) (p d)
  let D := -orient (p a) (p b) (p c)
  have hs : A + B + C + D = 0 := by simp only [A, B, C, D, orient]; ring
  have hv : A • p a + B • p b + C • p c + D • p d = 0 := by
    apply Prod.ext <;> simp [A, B, C, D, orient] <;> ring
  have hA : A ≠ 0 := orient_ne_zero_gp hp hbc.ne hbd.ne hcd.ne
  have hB : B ≠ 0 := neg_ne_zero.mpr (orient_ne_zero_gp hp hac.ne had.ne hcd.ne)
  have hC : C ≠ 0 := orient_ne_zero_gp hp hab.ne had.ne hbd.ne
  have hD : D ≠ 0 := neg_ne_zero.mpr (orient_ne_zero_gp hp hab.ne hac.ne hbc.ne)
  have sep_ge :
      (if 0 < A * B then 1 else 0) + (if 0 < A * C then 1 else 0) +
      (if 0 < A * D then 1 else 0) + (if 0 < B * C then 1 else 0) +
      (if 0 < B * D then 1 else 0) + (if 0 < C * D then 1 else 0) ≤
      ((sepTuples p).filter (fun q => qVerts q = Q)).card := by
    let S := (sepTuples p).filter (fun q => qVerts q = Q)
    let I := S.image (fun q => (q.1, q.2.1))
    have hpair (u v x y : Fin n) (huv : u < v) (hvert : ({u, v, x, y} : Finset (Fin n)) = Q)
        (hsep : orient (p u) (p v) (p x) * orient (p u) (p v) (p y) < 0) :
        (u, v) ∈ I := by
      rcases mul_neg_iff.mp hsep with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine mem_image.mpr ⟨(u, v, x, y), ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huv, hx, hy⟩, hvert⟩
      · refine mem_image.mpr ⟨(u, v, y, x), ?_, rfl⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huv, hy, hx⟩, ?_⟩
        rw [← hvert]; ext z; simp only [qVerts, mem_insert, mem_singleton]; tauto
    have h1 : 0 < A * B → (c, d) ∈ I := fun h =>
      hpair c d a b hcd (by rw [← hQeq]; ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp, fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp⟩) (by
        have h1' : orient (p c) (p d) (p a) = -B := by
          dsimp only [B]; rw [neg_neg, orient_cyc, orient_cyc]
        have h2' : orient (p c) (p d) (p b) = A := by dsimp only [A]; rw [orient_cyc, orient_cyc]
        rw [h1', h2']; nlinarith only [h])
    have h2 : 0 < A * C → (b, d) ∈ I := fun h =>
      hpair b d a c hbd (by rw [← hQeq]; ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp, fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp⟩) (by
        have h1' : orient (p b) (p d) (p a) = C := by dsimp only [C]; rw [orient_cyc, orient_cyc]
        have h2' : orient (p b) (p d) (p c) = -A := by dsimp only [A]; rw [orient_swap_bc]
        rw [h1', h2']; nlinarith only [h])
    have h3 : 0 < A * D → (b, c) ∈ I := fun h =>
      hpair b c a d hbc (by rw [← hQeq]; ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp, fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp⟩) (by
        have h1' : orient (p b) (p c) (p a) = -D := by dsimp only [D]; rw [neg_neg, orient_cyc]
        have h2' : orient (p b) (p c) (p d) = A := rfl
        rw [h1', h2']; nlinarith only [h])
    have h4 : 0 < B * C → (a, d) ∈ I := fun h =>
      hpair a d b c had (by rw [← hQeq]; ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp, fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp⟩) (by
        have h1' : orient (p a) (p d) (p b) = -C := by dsimp only [C]; rw [orient_swap_bc]
        have h2' : orient (p a) (p d) (p c) = B := by dsimp only [B]; rw [orient_swap_bc]
        rw [h1', h2']; nlinarith only [h])
    have h5 : 0 < B * D → (a, c) ∈ I := fun h =>
      hpair a c b d hac (by rw [← hQeq]; ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp, fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp⟩) (by
        have h1' : orient (p a) (p c) (p b) = D := by dsimp only [D]; rw [orient_swap_bc]
        have h2' : orient (p a) (p c) (p d) = -B := by dsimp only [B]; rw [neg_neg]
        rw [h1', h2']; nlinarith only [h])
    have h6 : 0 < C * D → (a, b) ∈ I := fun h =>
      hpair a b c d hab hQeq (by
        have h1' : orient (p a) (p b) (p c) = -D := by dsimp only [D]; rw [neg_neg]
        have h2' : orient (p a) (p b) (p d) = C := rfl
        rw [h1', h2']; nlinarith only [h])
    exact (card_six_pairs hab.ne hac.ne had.ne hbc.ne hbd.ne hcd.ne h1 h2 h3 h4 h5 h6).trans
      Finset.card_image_le
  rcases four_sign_lemma hA hB hC hD hs with ⟨hprod, hs2⟩ | hs3
  · have hcr : 1 ≤ ((crossingPairs p).toFinset.filter (fun q => qVerts q = Q)).card := by
      have pairs : (0 < A * B ∧ 0 < C * D) ∨ (0 < A * C ∧ 0 < B * D) ∨
          (0 < A * D ∧ 0 < B * C) := by
        rcases hA.lt_or_gt with hA' | hA' <;> rcases hB.lt_or_gt with hB' | hB' <;>
          rcases hC.lt_or_gt with hC' | hC' <;> rcases hD.lt_or_gt with hD' | hD'
        · linarith
        · exfalso; have hneg : A * B * C * D < 0 := by nlinarith [mul_pos_of_neg_of_neg hA' hB', mul_neg_of_neg_of_pos hC' hD']
          linarith
        · exfalso; have hneg : A * B * C * D < 0 := by nlinarith [mul_pos_of_neg_of_neg hA' hB', mul_neg_of_pos_of_neg hC' hD']
          linarith
        · exact Or.inl ⟨mul_pos_of_neg_of_neg hA' hB', mul_pos hC' hD'⟩
        · exfalso; have hneg : A * B * C * D < 0 := by nlinarith [mul_neg_of_neg_of_pos hA' hB', mul_pos_of_neg_of_neg hC' hD']
          linarith
        · exact Or.inr (Or.inl ⟨mul_pos_of_neg_of_neg hA' hC', mul_pos hB' hD'⟩)
        · exact Or.inr (Or.inr ⟨mul_pos_of_neg_of_neg hA' hD', mul_pos hB' hC'⟩)
        · exfalso; have hneg : A * B * C * D < 0 := by nlinarith [mul_neg_of_neg_of_pos hA' hB', mul_pos hC' hD']
          linarith
        · exfalso; have hneg : A * B * C * D < 0 := by nlinarith [mul_neg_of_pos_of_neg hA' hB', mul_pos_of_neg_of_neg hC' hD']
          linarith
        · exact Or.inr (Or.inr ⟨mul_pos hA' hD', mul_pos_of_neg_of_neg hB' hC'⟩)
        · exact Or.inr (Or.inl ⟨mul_pos hA' hC', mul_pos_of_neg_of_neg hB' hD'⟩)
        · exfalso; have hneg : A * B * C * D < 0 := by nlinarith [mul_neg_of_pos_of_neg hA' hB', mul_pos hC' hD']
          linarith
        · exact Or.inl ⟨mul_pos hA' hB', mul_pos_of_neg_of_neg hC' hD'⟩
        · exfalso; have hneg : A * B * C * D < 0 := by nlinarith [mul_pos hA' hB', mul_neg_of_neg_of_pos hC' hD']
          linarith
        · exfalso; have hneg : A * B * C * D < 0 := by nlinarith [mul_pos hA' hB', mul_neg_of_pos_of_neg hC' hD']
          linarith
        · linarith
      refine Finset.card_pos.mpr ?_
      rcases pairs with h | h | h
      · refine ⟨(a, b, c, d), mem_filter.mpr ⟨Set.mem_toFinset.mpr ?_, hQeq⟩⟩
        exact ⟨hab, hcd, hac, hbc.ne, hbd.ne, meet h.1 h.2 hs hv⟩
      · refine ⟨(a, c, b, d), mem_filter.mpr ⟨Set.mem_toFinset.mpr ?_, ?_⟩⟩
        · refine ⟨hac, hbd, hab, hbc.ne', hcd.ne, meet h.1 h.2 (by linarith) ?_⟩
          convert hv using 1; abel
        · rw [← hQeq]; ext z; simp only [qVerts, mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp, fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp⟩
      · refine ⟨(a, d, b, c), mem_filter.mpr ⟨Set.mem_toFinset.mpr ?_, ?_⟩⟩
        · refine ⟨had, hbc, hab, hbd.ne', hcd.ne', meet h.1 h.2 (by linarith) ?_⟩
          convert hv using 1; abel
        · rw [← hQeq]; ext z; simp only [qVerts, mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp, fun h => by rcases h with rfl|rfl|rfl|rfl <;> simp⟩
    omega
  · omega

open Classical in
public theorem crossings_add_sep_ge {n : ℕ} (p : Fin n → Plane) (hp : GeneralPosition p) :
    3 * n.choose 4 ≤ crossings p +
      ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), leftCount p u v * leftCount p v u := by
  rw [← card_sepTuples p]
  have hsum : ∑ Q ∈ (univ : Finset (Fin n)).powersetCard 4, 3 ≤
      ∑ Q ∈ (univ : Finset (Fin n)).powersetCard 4,
        (((crossingPairs p).toFinset.filter (fun q => qVerts q = Q)).card +
         ((sepTuples p).filter (fun q => qVerts q = Q)).card) := by
    refine Finset.sum_le_sum fun Q hQ => ?_
    exact quad_bound p hp Q (Finset.mem_powersetCard.mp hQ).2
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm, Finset.sum_add_distrib] at hsum
  have hcr : ∑ Q ∈ (univ : Finset (Fin n)).powersetCard 4,
      ((crossingPairs p).toFinset.filter (fun q => qVerts q = Q)).card ≤ crossings p := by
    rw [crossings, Set.ncard_eq_toFinset_card']
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (fun q hq => by
        obtain ⟨Q, _, hq'⟩ := mem_biUnion.mp hq
        exact (mem_filter.mp hq').1)
    · intro Q1 _ Q2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hsep : ∑ Q ∈ (univ : Finset (Fin n)).powersetCard 4,
      ((sepTuples p).filter (fun q => qVerts q = Q)).card ≤ (sepTuples p).card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (fun q hq => by
        obtain ⟨Q, _, hq'⟩ := mem_biUnion.mp hq
        exact (mem_filter.mp hq').1)
    · intro Q1 _ Q2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  omega


/-! ## Section 2: Allowable-sequence half-periods and the Ábrego–Fernández-Merchant bound -/

public structure HalfPeriod (n : ℕ) where
  N : ℕ
  perm : Fin (N + 1) → Equiv.Perm (Fin n)
  col : Fin N → ℕ
  hcol : ∀ t : Fin N, col t + 1 < n
  hstart : perm ⟨0, by omega⟩ = Equiv.refl (Fin n)
  hend : ∀ i : Fin n, perm ⟨N, by omega⟩ i = Fin.rev i
  hstep : ∀ t : Fin N,
    let c : Fin n := ⟨col t, by have := hcol t; omega⟩
    let c1 : Fin n := ⟨col t + 1, hcol t⟩
    perm t.castSucc c < perm t.castSucc c1 ∧
    perm t.succ = (Equiv.swap c c1).trans (perm t.castSucc)

namespace HalfPeriod

/-- Position of element `x` at time `t`. -/
@[expose] public def pos {n : ℕ} (S : HalfPeriod n) (t : Fin (S.N + 1)) (x : Fin n) : Fin n :=
  (S.perm t).symm x

public theorem pos_start {n : ℕ} (S : HalfPeriod n) (x : Fin n) :
    S.pos ⟨0, by omega⟩ x = x := by
  unfold pos
  rw [S.hstart]
  rfl

public theorem pos_end {n : ℕ} (S : HalfPeriod n) (x : Fin n) :
    S.pos ⟨S.N, by omega⟩ x = Fin.rev x := by
  unfold pos
  rw [Equiv.symm_apply_eq, S.hend, Fin.rev_rev]

public theorem pos_step {n : ℕ} (S : HalfPeriod n) (t : Fin S.N) (x : Fin n) :
    let c : Fin n := ⟨S.col t, by have := S.hcol t; omega⟩
    let c1 : Fin n := ⟨S.col t + 1, S.hcol t⟩
    S.pos t.succ x = Equiv.swap c c1 (S.pos t.castSucc x) := by
  intro c c1
  have h := (S.hstep t).2
  unfold pos
  rw [h, Equiv.symm_trans_apply, Equiv.symm_swap]

/-- Number of swaps in column `c`. -/
@[expose] public def ch {n : ℕ} (S : HalfPeriod n) (c : ℕ) : ℕ :=
  (univ.filter (fun t : Fin S.N => S.col t = c)).card

/-- Discrete intermediate value theorem for a function `f : Fin (N + 1) → ℕ`
that increases by at most 1 at each step. -/
public theorem first_crossing_up {N : ℕ} (f : Fin (N + 1) → ℕ)
    (hstep : ∀ t : Fin N, f t.succ ≤ f t.castSucc + 1)
    {k : ℕ} (h0 : f ⟨0, by omega⟩ ≤ k) (hN : k < f ⟨N, by omega⟩) :
    ∃ t : Fin N, f t.castSucc = k ∧ f t.succ = k + 1 ∧
      ∀ s : Fin (N + 1), s.val ≤ t.val → f s ≤ k := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m ≤ N, k < f ⟨m, by omega⟩ := ⟨N, le_rfl, hN⟩
  set m := Nat.find hex with hm_def
  have hspec := Nat.find_spec hex
  rw [← hm_def] at hspec
  rcases hspec with ⟨hm_le, hm_gt⟩
  have hm_pos : 0 < m := by
    by_contra h0'
    have hm0 : m = 0 := by omega
    have hfin : (⟨m, by omega⟩ : Fin (N + 1)) = ⟨0, by omega⟩ := by ext; simp [hm0]
    rw [hfin] at hm_gt
    omega
  have hprev : ∀ s : Fin (N + 1), s.val < m → f s ≤ k := by
    intro s hs
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex (hm_def ▸ hs) ⟨by omega, hgt⟩
  refine ⟨⟨m - 1, by omega⟩, ?_, ?_, ?_⟩
  · have h1 := hprev ⟨m - 1, by omega⟩ (by simp; omega)
    have h2 := hstep ⟨m - 1, by omega⟩
    have hsucc : (⟨m - 1, by omega⟩ : Fin N).succ = ⟨m, by omega⟩ := by ext; simp; omega
    have hcast : (⟨m - 1, by omega⟩ : Fin N).castSucc = ⟨m - 1, by omega⟩ := rfl
    rw [hsucc, hcast] at h2
    rw [hcast]
    omega
  · have h1 := hprev ⟨m - 1, by omega⟩ (by simp; omega)
    have h2 := hstep ⟨m - 1, by omega⟩
    have hsucc : (⟨m - 1, by omega⟩ : Fin N).succ = ⟨m, by omega⟩ := by ext; simp; omega
    have hcast : (⟨m - 1, by omega⟩ : Fin N).castSucc = ⟨m - 1, by omega⟩ := rfl
    rw [hsucc, hcast] at h2
    rw [hsucc]
    omega
  · intro s hs
    exact hprev s (by simp at hs; omega)

/-- Discrete IVT going down by at most 1 at each step. -/
public theorem first_crossing_down {N : ℕ} (f : Fin (N + 1) → ℕ)
    (hstep : ∀ t : Fin N, f t.castSucc ≤ f t.succ + 1)
    {k : ℕ} (h0 : k < f ⟨0, by omega⟩) (hN : f ⟨N, by omega⟩ ≤ k) :
    ∃ t : Fin N, f t.castSucc = k + 1 ∧ f t.succ = k := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m ≤ N, f ⟨m, by omega⟩ ≤ k := ⟨N, le_rfl, hN⟩
  set m := Nat.find hex with hm_def
  have hspec := Nat.find_spec hex
  rw [← hm_def] at hspec
  rcases hspec with ⟨hm_le, hm_le_k⟩
  have hm_pos : 0 < m := by
    by_contra h0'
    have hm0 : m = 0 := by omega
    have hfin : (⟨m, by omega⟩ : Fin (N + 1)) = ⟨0, by omega⟩ := by ext; simp [hm0]
    rw [hfin] at hm_le_k
    omega
  have hprev : k < f ⟨m - 1, by omega⟩ := by
    by_contra hle
    push Not at hle
    exact Nat.find_min hex (hm_def ▸ show m - 1 < m by omega) ⟨by omega, hle⟩
  refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
  · have h2 := hstep ⟨m - 1, by omega⟩
    have hsucc : (⟨m - 1, by omega⟩ : Fin N).succ = ⟨m, by omega⟩ := by ext; simp; omega
    have hcast : (⟨m - 1, by omega⟩ : Fin N).castSucc = ⟨m - 1, by omega⟩ := rfl
    rw [hsucc, hcast] at h2
    rw [hcast]
    omega
  · have h2 := hstep ⟨m - 1, by omega⟩
    have hsucc : (⟨m - 1, by omega⟩ : Fin N).succ = ⟨m, by omega⟩ := by ext; simp; omega
    have hcast : (⟨m - 1, by omega⟩ : Fin N).castSucc = ⟨m - 1, by omega⟩ := rfl
    rw [hsucc, hcast] at h2
    rw [hsucc]
    omega

/-- In `HalfPeriod (n + 1)`, `Fin.last n` is never the left element of a swap. -/
private theorem last_ne_left {n : ℕ} (S : HalfPeriod (n + 1)) (t : Fin S.N) :
    S.perm t.castSucc ⟨S.col t, by have := S.hcol t; omega⟩ ≠ Fin.last n := by
  intro heq
  have hlt := (S.hstep t).1
  rw [heq] at hlt
  exact (Fin.le_last _).not_gt hlt

/-- Position of `Fin.last n` is non-increasing, dropping by 1 iff it is the right element of swap `t`. -/
private theorem pos_last_step {n : ℕ} (S : HalfPeriod (n + 1)) (t : Fin S.N) :
    (S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last n ∧
      (S.pos t.castSucc (Fin.last n)).val = S.col t + 1 ∧
      (S.pos t.succ (Fin.last n)).val = S.col t) ∨
    (S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ ≠ Fin.last n ∧
      S.pos t.succ (Fin.last n) = S.pos t.castSucc (Fin.last n)) := by
  let c : Fin (n + 1) := ⟨S.col t, by have := S.hcol t; omega⟩
  let c1 : Fin (n + 1) := ⟨S.col t + 1, S.hcol t⟩
  have hne : S.pos t.castSucc (Fin.last n) ≠ c := by
    intro h
    apply S.last_ne_left t
    change S.perm t.castSucc c = Fin.last n
    rw [← h, pos, Equiv.apply_symm_apply]
  by_cases h : S.perm t.castSucc c1 = Fin.last n
  · left
    have hp : S.pos t.castSucc (Fin.last n) = c1 := by
      unfold pos; rw [Equiv.symm_apply_eq]; exact h.symm
    refine ⟨h, by simp [hp, c1], ?_⟩
    rw [S.pos_step t, hp, Equiv.swap_apply_right]
  · right
    have hne1 : S.pos t.castSucc (Fin.last n) ≠ c1 := by
      intro hp
      apply h
      rw [← hp, pos, Equiv.apply_symm_apply]
    refine ⟨h, ?_⟩
    rw [S.pos_step t, Equiv.swap_apply_of_ne_of_ne hne hne1]

private theorem pos_last_antitone {n : ℕ} (S : HalfPeriod (n + 1))
    {s t : Fin (S.N + 1)} (hst : s ≤ t) :
    (S.pos t (Fin.last n)).val ≤ (S.pos s (Fin.last n)).val := by
  suffices ∀ d : ℕ, ∀ s : Fin (S.N + 1), (h : s.val + d ≤ S.N) →
      (S.pos ⟨s.val + d, by omega⟩ (Fin.last n)).val ≤ (S.pos s (Fin.last n)).val by
    have := this (t.val - s.val) s (by omega)
    have heq : (⟨s.val + (t.val - s.val), by omega⟩ : Fin (S.N + 1)) = t := by ext; simp; omega
    rwa [heq] at this
  intro d
  induction d with
  | zero => intro s _; simp
  | succ d ih =>
    intro s h
    have h1 := ih s (by omega)
    let u : Fin S.N := ⟨s.val + d, by omega⟩
    have hu_cast : u.castSucc = ⟨s.val + d, by omega⟩ := by ext; simp [u]
    have hu_succ : u.succ = ⟨s.val + (d + 1), by omega⟩ := by ext; simp [u]; omega
    rcases S.pos_last_step u with ⟨_, hpre, hpost⟩ | ⟨_, heq⟩
    · rw [← hu_succ, hpost]
      rw [← hu_cast] at h1
      omega
    · rw [← hu_succ, heq, hu_cast]
      exact h1

/-- Unique step `R c` where `Fin.last n` moves from column `c + 1` to column `c`. -/
private theorem exists_unique_R {n : ℕ} (S : HalfPeriod (n + 1)) {c : ℕ} (hc : c < n) :
    ∃! t : Fin S.N, S.col t = c ∧ S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last n := by
  have hstep_down : ∀ t : Fin S.N,
      (S.pos t.castSucc (Fin.last n)).val ≤ (S.pos t.succ (Fin.last n)).val + 1 := by
    intro t
    rcases S.pos_last_step t with ⟨_, h1, h2⟩ | ⟨_, h1⟩
    · omega
    · rw [h1]; omega
  have h0 : c < (S.pos ⟨0, by omega⟩ (Fin.last n)).val := by
    rw [S.pos_start]; simp [Fin.last]; omega
  have hN : (S.pos ⟨S.N, by omega⟩ (Fin.last n)).val ≤ c := by
    rw [S.pos_end]; simp [Fin.rev, Fin.last]
  obtain ⟨t, ht1, ht2⟩ := first_crossing_down (fun i => (S.pos i (Fin.last n)).val) hstep_down h0 hN
  refine ⟨t, ?_, ?_⟩
  · rcases S.pos_last_step t with ⟨hp, h1, h2⟩ | ⟨_, heq⟩
    · exact ⟨by omega, hp⟩
    · rw [heq] at ht2; omega
  · intro t' ⟨hc', hp'⟩
    have hlt1 : (S.pos t.castSucc (Fin.last n)).val = c + 1 := ht1
    have hlt2 : (S.pos t.succ (Fin.last n)).val = c := ht2
    rcases S.pos_last_step t' with ⟨_, h1', h2'⟩ | ⟨hne', _⟩
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t'.succ ≤ t.castSucc := by
          change t'.val + 1 ≤ t.val; exact hlt
        have := S.pos_last_antitone hle
        omega
      · have hle : t.succ ≤ t'.castSucc := by
          change t.val + 1 ≤ t'.val; exact hgt
        have := S.pos_last_antitone hle
        omega
    · exact (hne' hp').elim

private noncomputable def R {n : ℕ} (S : HalfPeriod (n + 1)) (c : ℕ) (hc : c < n) : Fin S.N :=
  (S.exists_unique_R hc).choose

private theorem R_spec {n : ℕ} (S : HalfPeriod (n + 1)) {c : ℕ} (hc : c < n) :
    S.col (S.R c hc) = c ∧
    S.perm (S.R c hc).castSucc ⟨S.col (S.R c hc) + 1, S.hcol (S.R c hc)⟩ = Fin.last n :=
  (S.exists_unique_R hc).choose_spec.1

private theorem R_unique {n : ℕ} (S : HalfPeriod (n + 1)) {c : ℕ} (hc : c < n)
    {t : Fin S.N} (hcol : S.col t = c)
    (hp : S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last n) :
    t = S.R c hc :=
  (S.exists_unique_R hc).choose_spec.2 t ⟨hcol, hp⟩

private theorem R_pos_pre {n : ℕ} (S : HalfPeriod (n + 1)) {c : ℕ} (hc : c < n) :
    (S.pos (S.R c hc).castSucc (Fin.last n)).val = c + 1 := by
  have hs := S.R_spec hc
  rcases S.pos_last_step (S.R c hc) with ⟨_, h1, _⟩ | ⟨hne, _⟩
  · omega
  · exact (hne hs.2).elim

private theorem R_pos_post {n : ℕ} (S : HalfPeriod (n + 1)) {c : ℕ} (hc : c < n) :
    (S.pos (S.R c hc).succ (Fin.last n)).val = c := by
  have hs := S.R_spec hc
  rcases S.pos_last_step (S.R c hc) with ⟨_, _, h2⟩ | ⟨hne, _⟩
  · omega
  · exact (hne hs.2).elim

private theorem R_anti {n : ℕ} (S : HalfPeriod (n + 1)) {c1 c2 : ℕ}
    (hc1 : c1 < n) (hc2 : c2 < n) (hlt : c1 < c2) :
    S.R c2 hc2 < S.R c1 hc1 := by
  by_contra hle
  push Not at hle
  have hne : S.R c1 hc1 ≠ S.R c2 hc2 := by
    intro heq
    have h1 := (S.R_spec hc1).1
    have h2 := (S.R_spec hc2).1
    rw [heq] at h1; omega
  have hlt' : S.R c1 hc1 < S.R c2 hc2 := lt_of_le_of_ne hle hne
  have hle' : (S.R c1 hc1).succ ≤ (S.R c2 hc2).castSucc := by
    change (S.R c1 hc1).val + 1 ≤ (S.R c2 hc2).val; exact hlt'
  have := S.pos_last_antitone hle'
  rw [S.R_pos_post hc1, S.R_pos_pre hc2] at this
  omega

/-- Swaps in column `c` strictly before `R c`. -/
private noncomputable def Aset {n : ℕ} (S : HalfPeriod (n + 1)) (c : ℕ) (hc : c < n) :
    Finset (Fin S.N) :=
  univ.filter (fun t => S.col t = c ∧ t < S.R c hc)

/-- Swaps in column `c` strictly after `R c`. -/
private noncomputable def Bset {n : ℕ} (S : HalfPeriod (n + 1)) (c : ℕ) (hc : c < n) :
    Finset (Fin S.N) :=
  univ.filter (fun t => S.col t = c ∧ S.R c hc < t)

/-- Totalized cardinalities of `Aset` and `Bset` for clean sums without dependent proofs. -/
private noncomputable def Acard {n : ℕ} (S : HalfPeriod (n + 1)) (c : ℕ) : ℕ :=
  if hc : c < n then (S.Aset c hc).card else 0

private noncomputable def Bcard {n : ℕ} (S : HalfPeriod (n + 1)) (c : ℕ) : ℕ :=
  if hc : c < n then (S.Bset c hc).card else 0

private theorem Acard_eq {n : ℕ} (S : HalfPeriod (n + 1)) {c : ℕ} (hc : c < n) :
    S.Acard c = (S.Aset c hc).card := by simp [Acard, hc]

private theorem Bcard_eq {n : ℕ} (S : HalfPeriod (n + 1)) {c : ℕ} (hc : c < n) :
    S.Bcard c = (S.Bset c hc).card := by simp [Bcard, hc]

private theorem ch_eq_A_add_B_add_one {n : ℕ} (S : HalfPeriod (n + 1)) {c : ℕ} (hc : c < n) :
    S.ch c = S.Acard c + S.Bcard c + 1 := by
  rw [S.Acard_eq hc, S.Bcard_eq hc]
  unfold ch Aset Bset
  have hdisj1 : Disjoint
      (univ.filter (fun t : Fin S.N => S.col t = c ∧ t < S.R c hc))
      (univ.filter (fun t : Fin S.N => S.col t = c ∧ S.R c hc < t)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [mem_filter] at h1 h2
    exact (h1.2.2.trans h2.2.2).false
  have hmem : S.R c hc ∉
      (univ.filter (fun t : Fin S.N => S.col t = c ∧ t < S.R c hc)) ∪
      (univ.filter (fun t : Fin S.N => S.col t = c ∧ S.R c hc < t)) := by
    simp
  have hunion : univ.filter (fun t : Fin S.N => S.col t = c) =
      insert (S.R c hc)
        ((univ.filter (fun t : Fin S.N => S.col t = c ∧ t < S.R c hc)) ∪
         (univ.filter (fun t : Fin S.N => S.col t = c ∧ S.R c hc < t))) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union]
    constructor
    · intro hcol
      rcases lt_trichotomy t (S.R c hc) with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨hcol, hlt⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hcol, hgt⟩)
    · rintro (rfl | ⟨hcol, _⟩ | ⟨hcol, _⟩)
      · exact (S.R_spec hc).1
      · exact hcol
      · exact hcol
  rw [hunion, card_insert_of_notMem hmem, card_union_of_disjoint hdisj1]

private theorem Bcard_zero {n : ℕ} (S : HalfPeriod (n + 1)) (h0 : 0 < n) :
    S.Bcard 0 = 0 := by
  rw [S.Bcard_eq h0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  simp only [Bset, mem_filter, mem_univ, true_and] at ht
  have hle : (S.R 0 h0).succ ≤ t.castSucc := by
    change (S.R 0 h0).val + 1 ≤ t.val; exact ht.2
  have hpos := S.pos_last_antitone hle
  rw [S.R_pos_post h0] at hpos
  have hpos0 : S.pos t.castSucc (Fin.last n) = ⟨0, by omega⟩ := by
    ext; exact Nat.eq_zero_of_le_zero hpos
  apply S.last_ne_left t
  have : (⟨S.col t, by have := S.hcol t; omega⟩ : Fin (n + 1)) = S.pos t.castSucc (Fin.last n) := by
    rw [hpos0]; ext; exact ht.1
  rw [this, pos, Equiv.apply_symm_apply]

private theorem Acard_last {n : ℕ} (S : HalfPeriod (n + 1)) (hn : 0 < n) :
    S.Acard (n - 1) = 0 := by
  rw [S.Acard_eq (by omega), Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  simp only [Aset, mem_filter, mem_univ, true_and] at ht
  have hle : t.castSucc ≤ (S.R (n - 1) (by omega)).castSucc := by
    change t.val ≤ (S.R (n - 1) (by omega)).val; omega
  have hpos := S.pos_last_antitone hle
  rw [S.R_pos_pre (by omega)] at hpos
  have hposn : (S.pos t.castSucc (Fin.last n)).val = n := by
    have := (S.pos t.castSucc (Fin.last n)).isLt
    omega
  have hp : S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last n := by
    have : (⟨S.col t + 1, S.hcol t⟩ : Fin (n + 1)) = S.pos t.castSucc (Fin.last n) := by
      ext; simp [ht.1, hposn]; omega
    rw [this, pos, Equiv.apply_symm_apply]
  exact ht.2.ne (S.R_unique (by omega : n - 1 < n) ht.1 hp)

private theorem pos_last_gt_of_mem_Aset {n : ℕ} (S : HalfPeriod (n + 1)) {c : ℕ} (hc : c < n)
    {t : Fin S.N} (ht : t ∈ S.Aset c hc) :
    c + 1 < (S.pos t.castSucc (Fin.last n)).val := by
  simp only [Aset, mem_filter, mem_univ, true_and] at ht
  have hle : t.castSucc ≤ (S.R c hc).castSucc := by
    change t.val ≤ (S.R c hc).val; omega
  have hge := S.pos_last_antitone hle
  rw [S.R_pos_pre hc] at hge
  by_contra hnot
  have heq_val : (S.pos t.castSucc (Fin.last n)).val = c + 1 := by omega
  have hp : S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ = Fin.last n := by
    have : (⟨S.col t + 1, S.hcol t⟩ : Fin (n + 1)) = S.pos t.castSucc (Fin.last n) := by
      ext; simp [ht.1, heq_val]
    rw [this, pos, Equiv.apply_symm_apply]
  exact ht.2.ne (S.R_unique hc ht.1 hp)

private theorem pos_last_lt_of_mem_Bset {n : ℕ} (S : HalfPeriod (n + 1)) {c : ℕ} (hc : c < n)
    {t : Fin S.N} (ht : t ∈ S.Bset c hc) :
    (S.pos t.castSucc (Fin.last n)).val < c := by
  simp only [Bset, mem_filter, mem_univ, true_and] at ht
  have hle : (S.R c hc).succ ≤ t.castSucc := by
    change (S.R c hc).val + 1 ≤ t.val; exact ht.2
  have hle_pos := S.pos_last_antitone hle
  rw [S.R_pos_post hc] at hle_pos
  by_contra hnot
  have heq_val : (S.pos t.castSucc (Fin.last n)).val = c := by omega
  apply S.last_ne_left t
  have : (⟨S.col t, by have := S.hcol t; omega⟩ : Fin (n + 1)) = S.pos t.castSucc (Fin.last n) := by
    ext; simp [ht.1, heq_val]
  rw [this, pos, Equiv.apply_symm_apply]

/-- Lemma 5 of Ábrego & Fernández-Merchant (2005):
for `2 * k + 1 < n`, `Acard k + Bcard (n - 1 - k) ≥ k + 1`. -/
private theorem card_A_add_card_B_ge {n : ℕ} (S : HalfPeriod (n + 1)) {k : ℕ} (hk : 2 * k + 1 < n) :
    k + 1 ≤ S.Acard k + S.Bcard (n - 1 - k) := by
  classical
  have hk_lt : k < n := by omega
  have hnk_lt : n - 1 - k < n := by omega
  rw [S.Acard_eq hk_lt, S.Bcard_eq hnk_lt]
  have hstep_up (x : Fin (n + 1)) : ∀ t : Fin S.N,
      (S.pos t.succ x).val ≤ (S.pos t.castSucc x).val + 1 := by
    intro t
    rw [S.pos_step t]
    let c : Fin (n + 1) := ⟨S.col t, by have := S.hcol t; omega⟩
    let c1 : Fin (n + 1) := ⟨S.col t + 1, S.hcol t⟩
    by_cases h1 : S.pos t.castSucc x = c
    · rw [h1, Equiv.swap_apply_left]
    · by_cases h2 : S.pos t.castSucc x = c1
      · rw [h2, Equiv.swap_apply_right]; simp [c1]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; omega
  have hmove_right {x : Fin (n + 1)} {t : Fin S.N} {r : ℕ}
      (h1 : (S.pos t.castSucc x).val = r) (h2 : (S.pos t.succ x).val = r + 1) :
      S.col t = r ∧ S.perm t.castSucc ⟨r, by omega⟩ = x := by
    let c : Fin (n + 1) := ⟨S.col t, by have := S.hcol t; omega⟩
    let c1 : Fin (n + 1) := ⟨S.col t + 1, S.hcol t⟩
    have hst := S.pos_step t x
    dsimp only at hst
    by_cases heq1 : S.pos t.castSucc x = c
    · have hcol : S.col t = r := by
        have := congrArg Fin.val heq1; simp [c, h1] at this; exact this.symm
      refine ⟨hcol, ?_⟩
      have : (⟨r, by omega⟩ : Fin (n + 1)) = S.pos t.castSucc x := by ext; exact h1.symm
      rw [this, pos, Equiv.apply_symm_apply]
    · by_cases heq2 : S.pos t.castSucc x = c1
      · rw [heq2, Equiv.swap_apply_right] at hst
        have : (S.pos t.succ x).val = S.col t := by rw [hst]
        have : (S.pos t.castSucc x).val = S.col t + 1 := by rw [heq2]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne heq1 heq2] at hst
        rw [hst] at h2; omega
  have hgh : ∀ j : Fin (k + 1),
      ∃ g h : Fin S.N, g < h ∧
        S.col g = k ∧ S.perm g.castSucc ⟨k, by omega⟩ = ⟨j.val, by omega⟩ ∧
        S.col h = n - 1 - k ∧ S.perm h.castSucc ⟨n - 1 - k, by omega⟩ = ⟨j.val, by omega⟩ := by
    intro j
    let x : Fin (n + 1) := ⟨j.val, by omega⟩
    have h0k : (S.pos ⟨0, by omega⟩ x).val ≤ k := by rw [S.pos_start]; simp [x]; omega
    have hNk : k < (S.pos ⟨S.N, by omega⟩ x).val := by
      rw [S.pos_end]; simp [Fin.rev, x]; omega
    have h0nk : (S.pos ⟨0, by omega⟩ x).val ≤ n - 1 - k := by rw [S.pos_start]; simp [x]; omega
    have hNnk : n - 1 - k < (S.pos ⟨S.N, by omega⟩ x).val := by
      rw [S.pos_end]; simp [Fin.rev, x]; omega
    obtain ⟨g, hg1, hg2, hgmin⟩ := first_crossing_up (fun i => (S.pos i x).val) (hstep_up x) h0k hNk
    obtain ⟨h, hh1, hh2, _⟩ := first_crossing_up (fun i => (S.pos i x).val) (hstep_up x) h0nk hNnk
    have hglth : g < h := by
      by_contra hle
      push Not at hle
      have := hgmin h.castSucc (by simp; omega)
      omega
    obtain ⟨hcg, hpg⟩ := hmove_right hg1 hg2
    obtain ⟨hch, hph⟩ := hmove_right hh1 hh2
    exact ⟨g, h, hglth, hcg, hpg, hch, hph⟩
  choose g h hglth hcg hpg hch hph using hgh
  let J1 := (univ : Finset (Fin (k + 1))).filter (fun j => S.R (n - 1 - k) hnk_lt < h j)
  let J2 := (univ : Finset (Fin (k + 1))).filter (fun j => ¬ (S.R (n - 1 - k) hnk_lt < h j))
  have hpart : k + 1 = J1.card + J2.card := by
    have : J1.card + J2.card = (univ : Finset (Fin (k + 1))).card :=
      Finset.card_filter_add_card_filter_not (fun j => S.R (n - 1 - k) hnk_lt < h j)
    simpa using this.symm
  have hJ1 : J1.card ≤ (S.Bset (n - 1 - k) hnk_lt).card := by
    refine Finset.card_le_card_of_injOn h ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, mem_filter] at hj
      rw [Finset.mem_coe, Bset, mem_filter]
      exact ⟨mem_univ _, hch j, hj.2⟩
    · intro j1 _ j2 _ heq
      have h1 := hph j1
      have h2 := hph j2
      rw [heq] at h1
      have hv : (⟨j1.val, by omega⟩ : Fin (n + 1)) = ⟨j2.val, by omega⟩ := h1.symm.trans h2
      exact Fin.ext (show j1.val = j2.val from congrArg (Fin.val : Fin (n + 1) → ℕ) hv)
  have hJ2 : J2.card ≤ (S.Aset k hk_lt).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, mem_filter] at hj
      rw [Finset.mem_coe, Aset, mem_filter]
      refine ⟨mem_univ _, hcg j, ?_⟩
      have hjle : h j ≤ S.R (n - 1 - k) hnk_lt := not_lt.mp hj.2
      have hR := S.R_anti hk_lt hnk_lt (by omega)
      exact lt_trans (lt_of_lt_of_le (hglth j) hjle) hR
    · intro j1 _ j2 _ heq
      have h1 := hpg j1
      have h2 := hpg j2
      rw [heq] at h1
      have hv : (⟨j1.val, by omega⟩ : Fin (n + 1)) = ⟨j2.val, by omega⟩ := h1.symm.trans h2
      exact Fin.ext (show j1.val = j2.val from congrArg (Fin.val : Fin (n + 1) → ℕ) hv)
  omega

/-- Delete `Fin.last n` from a permutation `π : Equiv.Perm (Fin (n + 1))`. -/
private noncomputable def delLastPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  let p := π.symm (Fin.last n)
  have hne : ∀ i : Fin n, π (p.succAbove i) ≠ Fin.last n := by
    intro i heq
    have : p.succAbove i = p := by
      apply π.injective
      rw [heq, Equiv.apply_symm_apply]
    exact Fin.succAbove_ne p i this
  let f : Fin n → Fin n := fun i => ⟨(π (p.succAbove i)).val, by
    have hlt := (π (p.succAbove i)).isLt
    have hval : (π (p.succAbove i)).val ≠ n := fun hv => hne i (Fin.ext hv)
    omega⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j hij => by
    have hv : (f i).val = (f j).val := congrArg Fin.val hij
    exact Fin.succAbove_right_injective (π.injective (Fin.ext hv)))

private theorem delLastPerm_apply_val {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    (delLastPerm π i).val = (π ((π.symm (Fin.last n)).succAbove i)).val := rfl

private theorem delLastPerm_refl (n : ℕ) :
    delLastPerm (Equiv.refl (Fin (n + 1))) = Equiv.refl (Fin n) := by
  ext i
  rw [delLastPerm_apply_val]
  simp [Fin.succAbove, Fin.lt_def, Fin.last]

private theorem delLastPerm_rev {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i : Fin (n + 1), π i = Fin.rev i) (i : Fin n) :
    delLastPerm π i = Fin.rev i := by
  ext
  rw [delLastPerm_apply_val]
  have hsymm : π.symm (Fin.last n) = ⟨0, by omega⟩ := by
    rw [Equiv.symm_apply_eq, h]
    ext; simp [Fin.rev, Fin.last]
  rw [hsymm, h]
  simp [Fin.succAbove, Fin.rev]

private theorem delLastPerm_swap_last {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    {c : ℕ} (hc : c + 1 < n + 1)
    (hlast : π ⟨c + 1, hc⟩ = Fin.last n) :
    delLastPerm ((Equiv.swap ⟨c, by omega⟩ ⟨c + 1, hc⟩).trans π) = delLastPerm π := by
  ext i
  rw [delLastPerm_apply_val, delLastPerm_apply_val]
  let c0 : Fin (n + 1) := ⟨c, by omega⟩
  let c1 : Fin (n + 1) := ⟨c + 1, hc⟩
  have hp1 : π.symm (Fin.last n) = c1 := by
    rw [Equiv.symm_apply_eq]; exact hlast.symm
  have hp2 : ((Equiv.swap c0 c1).trans π).symm (Fin.last n) = c0 := by
    rw [Equiv.symm_trans_apply, hp1, Equiv.symm_swap, Equiv.swap_apply_right]
  rw [hp1, hp2]
  simp only [Equiv.trans_apply]
  congr 1
  by_cases hi : i.val < c
  · have h1 : c0.succAbove i = ⟨i.val, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt]; rfl; simp [Fin.lt_def, c0, hi]
    have h2 : c1.succAbove i = ⟨i.val, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt]; rfl; simp [Fin.lt_def, c1]; omega
    rw [h1, h2, Equiv.swap_apply_of_ne_of_ne] <;>
      (intro heq; have := congrArg Fin.val heq; simp at this; omega)
  · have h1 : c0.succAbove i = ⟨i.val + 1, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc]; rfl; simp [Fin.le_def, c0]; omega
    by_cases hi2 : i.val = c
    · have h2 : c1.succAbove i = c0 := by
        rw [Fin.succAbove_of_castSucc_lt]
        · ext; simp [c0, hi2]
        · simp [Fin.lt_def, c1, hi2]
      have h1' : c0.succAbove i = c1 := by ext; simp [h1, c1, hi2]
      rw [h1', h2, Equiv.swap_apply_right]
    · have h2 : c1.succAbove i = ⟨i.val + 1, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc]; rfl; simp [Fin.le_def, c1]; omega
      rw [h1, h2, Equiv.swap_apply_of_ne_of_ne] <;>
        (intro heq; have := congrArg Fin.val heq; simp at this; omega)

private theorem delLastPerm_swap_before {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    {c : ℕ} (hc : c + 1 < n)
    (hgt : c + 1 < (π.symm (Fin.last n)).val) :
    delLastPerm ((Equiv.swap ⟨c, by omega⟩ ⟨c + 1, by omega⟩).trans π) =
      (Equiv.swap ⟨c, by omega⟩ ⟨c + 1, hc⟩).trans (delLastPerm π) := by
  let p := π.symm (Fin.last n)
  let c0 : Fin (n + 1) := ⟨c, by omega⟩
  let c1 : Fin (n + 1) := ⟨c + 1, by omega⟩
  have hp_ne0 : p ≠ c0 := fun h => by have := congrArg Fin.val h; simp [c0] at this; omega
  have hp_ne1 : p ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c1] at this; omega
  have hp2 : ((Equiv.swap c0 c1).trans π).symm (Fin.last n) = p := by
    rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hp_ne0 hp_ne1]
  ext i
  rw [Equiv.trans_apply, delLastPerm_apply_val, delLastPerm_apply_val, hp2]
  simp only [Equiv.trans_apply]
  congr 1
  by_cases hi0 : i = ⟨c, by omega⟩
  · subst hi0
    have ha : p.succAbove ⟨c, by omega⟩ = c0 := by
      rw [Fin.succAbove_of_castSucc_lt]; rfl; simp [Fin.lt_def, p]; omega
    have hb : p.succAbove ⟨c + 1, hc⟩ = c1 := by
      rw [Fin.succAbove_of_castSucc_lt]; rfl; simp [Fin.lt_def, p]; omega
    rw [Equiv.swap_apply_left, ha, hb, Equiv.swap_apply_left]
  · by_cases hi1 : i = ⟨c + 1, hc⟩
    · subst hi1
      have ha : p.succAbove ⟨c, by omega⟩ = c0 := by
        rw [Fin.succAbove_of_castSucc_lt]; rfl; simp [Fin.lt_def, p]; omega
      have hb : p.succAbove ⟨c + 1, hc⟩ = c1 := by
        rw [Fin.succAbove_of_castSucc_lt]; rfl; simp [Fin.lt_def, p]; omega
      rw [Equiv.swap_apply_right, ha, hb, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
      have hne0 : p.succAbove i ≠ c0 := by
        intro h
        apply hi0
        have ha : p.succAbove ⟨c, by omega⟩ = c0 := by
          rw [Fin.succAbove_of_castSucc_lt]; rfl; simp [Fin.lt_def, p]; omega
        exact Fin.succAbove_right_injective (h.trans ha.symm)
      have hne1 : p.succAbove i ≠ c1 := by
        intro h
        apply hi1
        have hb : p.succAbove ⟨c + 1, hc⟩ = c1 := by
          rw [Fin.succAbove_of_castSucc_lt]; rfl; simp [Fin.lt_def, p]; omega
        exact Fin.succAbove_right_injective (h.trans hb.symm)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]

private theorem delLastPerm_swap_after {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    {c : ℕ} (hc : c + 1 < n)
    (hlt : (π.symm (Fin.last n)).val < c + 1) :
    delLastPerm ((Equiv.swap ⟨c + 1, by omega⟩ ⟨c + 2, by omega⟩).trans π) =
      (Equiv.swap ⟨c, by omega⟩ ⟨c + 1, hc⟩).trans (delLastPerm π) := by
  let p := π.symm (Fin.last n)
  let c1 : Fin (n + 1) := ⟨c + 1, by omega⟩
  let c2 : Fin (n + 1) := ⟨c + 2, by omega⟩
  have hp_ne1 : p ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c1] at this; omega
  have hp_ne2 : p ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c2] at this; omega
  have hp2 : ((Equiv.swap c1 c2).trans π).symm (Fin.last n) = p := by
    rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hp_ne1 hp_ne2]
  ext i
  rw [Equiv.trans_apply, delLastPerm_apply_val, delLastPerm_apply_val, hp2]
  simp only [Equiv.trans_apply]
  congr 1
  by_cases hi0 : i = ⟨c, by omega⟩
  · subst hi0
    have ha : p.succAbove ⟨c, by omega⟩ = c1 := by
      rw [Fin.succAbove_of_le_castSucc]; rfl; simp [Fin.le_def, p]; omega
    have hb : p.succAbove ⟨c + 1, hc⟩ = c2 := by
      rw [Fin.succAbove_of_le_castSucc]; rfl; simp [Fin.le_def, p]; omega
    rw [Equiv.swap_apply_left, ha, hb, Equiv.swap_apply_left]
  · by_cases hi1 : i = ⟨c + 1, hc⟩
    · subst hi1
      have ha : p.succAbove ⟨c, by omega⟩ = c1 := by
        rw [Fin.succAbove_of_le_castSucc]; rfl; simp [Fin.le_def, p]; omega
      have hb : p.succAbove ⟨c + 1, hc⟩ = c2 := by
        rw [Fin.succAbove_of_le_castSucc]; rfl; simp [Fin.le_def, p]; omega
      rw [Equiv.swap_apply_right, ha, hb, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
      have hne1 : p.succAbove i ≠ c1 := by
        intro h
        apply hi0
        have ha : p.succAbove ⟨c, by omega⟩ = c1 := by
          rw [Fin.succAbove_of_le_castSucc]; rfl; simp [Fin.le_def, p]; omega
        exact Fin.succAbove_right_injective (h.trans ha.symm)
      have hne2 : p.succAbove i ≠ c2 := by
        intro h
        apply hi1
        have hb : p.succAbove ⟨c + 1, hc⟩ = c2 := by
          rw [Fin.succAbove_of_le_castSucc]; rfl; simp [Fin.le_def, p]; omega
        exact Fin.succAbove_right_injective (h.trans hb.symm)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Delete `Fin.last n` from `S : HalfPeriod (n + 1)` to obtain `S' : HalfPeriod n`
with `S'.ch c = S.Acard c + S.Bcard (c + 1)` for all `c + 1 < n`. -/
private noncomputable def deleteLast {n : ℕ} (S : HalfPeriod (n + 1)) :
    { S' : HalfPeriod n // ∀ c, c + 1 < n → S'.ch c = S.Acard c + S.Bcard (c + 1) } := by
  classical
  let keep : Finset (Fin S.N) :=
    univ.filter (fun t => S.perm t.castSucc ⟨S.col t + 1, S.hcol t⟩ ≠ Fin.last n)
  let N' := keep.card
  let emb : Fin N' ↪o Fin S.N := keep.orderEmbOfFin rfl
  let idx : Fin (N' + 1) → Fin (S.N + 1) := fun u =>
    if h : u.val < N' then (emb ⟨u.val, h⟩).castSucc else ⟨S.N, by omega⟩
  have hconst : ∀ s t : Fin (S.N + 1), s ≤ t →
      (∀ r : Fin S.N, s.val ≤ r.val → r.val < t.val → r ∉ keep) →
      delLastPerm (S.perm t) = delLastPerm (S.perm s) := by
    intro s t hst hno
    suffices ∀ d : ℕ, ∀ s : Fin (S.N + 1), (hd : s.val + d ≤ S.N) →
        (∀ r : Fin S.N, s.val ≤ r.val → r.val < s.val + d → r ∉ keep) →
        delLastPerm (S.perm ⟨s.val + d, by omega⟩) = delLastPerm (S.perm s) by
      have := this (t.val - s.val) s (by omega) (fun r hr1 hr2 => hno r hr1 (by omega))
      have heq : (⟨s.val + (t.val - s.val), by omega⟩ : Fin (S.N + 1)) = t := by ext; simp; omega
      rwa [heq] at this
    intro d
    induction d with
    | zero => intro s _ _; simp
    | succ d ih =>
      intro s hd hno'
      have hprev := ih s (by omega) (fun r hr1 hr2 => hno' r hr1 (by omega))
      let r : Fin S.N := ⟨s.val + d, by omega⟩
      have hr_not : r ∉ keep := hno' r (by simp [r]) (by simp [r])
      simp only [keep, mem_filter, mem_univ, true_and, not_not] at hr_not
      have hcast : r.castSucc = ⟨s.val + d, by omega⟩ := by ext; simp [r]
      have hsucc : r.succ = ⟨s.val + (d + 1), by omega⟩ := by ext; simp [r]; omega
      rw [← hsucc, (S.hstep r).2, delLastPerm_swap_last _ (S.hcol r) hr_not, hcast, hprev]
  let col' : Fin N' → ℕ := fun u =>
    let t := emb u
    if S.col t + 1 < (S.pos t.castSucc (Fin.last n)).val then S.col t else S.col t - 1
  have hkeep_dichot : ∀ t ∈ keep,
      S.col t + 1 < (S.pos t.castSucc (Fin.last n)).val ∨
      (S.pos t.castSucc (Fin.last n)).val < S.col t := by
    intro t ht
    simp only [keep, mem_filter, mem_univ, true_and] at ht
    have hlt : S.col t < n := by have := S.hcol t; omega
    rcases lt_trichotomy t (S.R (S.col t) hlt) with h1 | h2 | h3
    · left; exact S.pos_last_gt_of_mem_Aset hlt (mem_filter.mpr ⟨mem_univ _, rfl, h1⟩)
    · exfalso; rw [h2] at ht; exact ht (S.R_spec hlt).2
    · right; exact S.pos_last_lt_of_mem_Bset hlt (mem_filter.mpr ⟨mem_univ _, rfl, h3⟩)
  have hcol' : ∀ u : Fin N', col' u + 1 < n := by
    intro u
    have ht : emb u ∈ keep := orderEmbOfFin_mem keep rfl u
    dsimp only [col']
    split_ifs with h
    · have := (S.pos (emb u).castSucc (Fin.last n)).isLt; omega
    · have hlt := S.hcol (emb u)
      rcases hkeep_dichot (emb u) ht with h1 | h2 <;> omega
  have hno_between : ∀ u : Fin N', ∀ r : Fin S.N,
      (emb u).succ.val ≤ r.val → r.val < (idx u.succ).val → r ∉ keep := by
    intro u r hr1 hr2 hrk
    obtain ⟨v, hv⟩ : ∃ v : Fin N', emb v = r := by
      have : r ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hrk
      exact this
    have huv : u < v := by
      by_contra hle; push Not at hle
      have := emb.monotone hle
      rw [hv] at this
      simp at hr1
      have : r.val ≤ (emb u).val := this
      omega
    dsimp only [idx] at hr2
    split_ifs at hr2 with hu1
    · have hvle : (⟨u.val + 1, hu1⟩ : Fin N') ≤ v := by
        change u.val + 1 ≤ v.val; exact huv
      have := emb.monotone hvle
      rw [hv] at this
      have : (emb ⟨u.val + 1, hu1⟩).val ≤ r.val := this
      simp at hr2
      omega
    · have h1 : u.val + 1 ≤ v.val := huv
      have h2 : u.succ.val = u.val + 1 := Fin.val_succ u
      have h3 := v.isLt
      omega
  have hperm_start : delLastPerm (S.perm (idx ⟨0, by omega⟩)) = Equiv.refl (Fin n) := by
    have h0 := hconst ⟨0, by omega⟩ (idx ⟨0, by omega⟩) (Nat.zero_le _) (by
      intro r _ hr2 hrk
      have : r ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hrk
      obtain ⟨v, hv⟩ := this
      dsimp only [idx] at hr2
      split_ifs at hr2 with hN'
      · have hle : (⟨0, hN'⟩ : Fin N') ≤ v := Nat.zero_le _
        have := emb.monotone hle
        rw [hv] at this
        have : (emb ⟨0, hN'⟩).val ≤ r.val := this
        simp at hr2; omega
      · have := v.isLt; omega)
    rw [h0, S.hstart, delLastPerm_refl]
  have hperm_end : ∀ i : Fin n, delLastPerm (S.perm (idx ⟨N', by omega⟩)) i = Fin.rev i := by
    intro i
    have hidx : idx ⟨N', by omega⟩ = ⟨S.N, by omega⟩ := by simp [idx]
    rw [hidx]
    exact delLastPerm_rev _ S.hend i
  have hperm_step : ∀ u : Fin N',
      let c : Fin n := ⟨col' u, by have := hcol' u; omega⟩
      let c1 : Fin n := ⟨col' u + 1, hcol' u⟩
      delLastPerm (S.perm (idx u.castSucc)) c < delLastPerm (S.perm (idx u.castSucc)) c1 ∧
      delLastPerm (S.perm (idx u.succ)) =
        (Equiv.swap c c1).trans (delLastPerm (S.perm (idx u.castSucc))) := by
    intro u c c1
    have ht : emb u ∈ keep := orderEmbOfFin_mem keep rfl u
    have hidx_u : idx u.castSucc = (emb u).castSucc := by simp [idx, u.isLt]
    have hle_succ : (emb u).succ ≤ idx u.succ := by
      dsimp only [idx]
      split_ifs with hu1
      · have hlt : emb u < emb ⟨u.val + 1, hu1⟩ := emb.strictMono (by simp [Fin.lt_def])
        change (emb u).val + 1 ≤ (emb ⟨u.val + 1, hu1⟩).val
        exact hlt
      · change (emb u).val + 1 ≤ S.N; exact (emb u).isLt
    have hconst_u := hconst (emb u).succ (idx u.succ) hle_succ (hno_between u)
    rw [hidx_u, hconst_u, (S.hstep (emb u)).2]
    let t := emb u
    let p := (S.perm t.castSucc).symm (Fin.last n)
    have hstep_lt := (S.hstep t).1
    rcases hkeep_dichot t ht with hgt | hlt
    · have hcu : col' u = S.col t := by simp [col', t, hgt]
      have hca : p.succAbove c = ⟨S.col t, by have := S.hcol t; omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]
        · ext; simp [c, hcu]
        · simp [Fin.lt_def, p, c, hcu]; exact lt_trans (by omega) hgt
      have hcb : p.succAbove c1 = ⟨S.col t + 1, S.hcol t⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]
        · ext; simp [c1, hcu]
        · simp [Fin.lt_def, p, c1, hcu]; exact hgt
      constructor
      · change (delLastPerm (S.perm t.castSucc) c).val < (delLastPerm (S.perm t.castSucc) c1).val
        rw [delLastPerm_apply_val, delLastPerm_apply_val, hca, hcb]
        exact hstep_lt
      · have hsw := delLastPerm_swap_before (S.perm t.castSucc)
          (by have := hcol' u; omega : S.col t + 1 < n) hgt
        have hc_eq : c = ⟨S.col t, by have := hcol' u; omega⟩ := by ext; simp [c, hcu]
        have hc1_eq : c1 = ⟨S.col t + 1, by have := hcol' u; omega⟩ := by ext; simp [c1, hcu]
        rw [hc_eq, hc1_eq]
        exact hsw
    · have hp_lt : p.val < S.col t := hlt
      have hcu : col' u = S.col t - 1 := by
        have hnot : ¬ (S.col t + 1 < (S.pos t.castSucc (Fin.last n)).val) := by omega
        simp [col', t, hnot]
      have hca : p.succAbove c = ⟨S.col t, by have := S.hcol t; omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc]
        · ext; simp [c, hcu]; omega
        · simp [Fin.le_def, c, hcu]; omega
      have hcb : p.succAbove c1 = ⟨S.col t + 1, S.hcol t⟩ := by
        rw [Fin.succAbove_of_le_castSucc]
        · ext; simp [c1, hcu]; omega
        · simp [Fin.le_def, c1, hcu]; omega
      constructor
      · change (delLastPerm (S.perm t.castSucc) c).val < (delLastPerm (S.perm t.castSucc) c1).val
        rw [delLastPerm_apply_val, delLastPerm_apply_val, hca, hcb]
        exact hstep_lt
      · have hsw := delLastPerm_swap_after (S.perm t.castSucc)
          (c := S.col t - 1) (by have := hcol' u; omega)
          (by show p.val < S.col t - 1 + 1; omega)
        have heq1 : (⟨S.col t - 1 + 1, by have := S.hcol t; omega⟩ : Fin (n + 1)) =
            ⟨S.col t, by have := S.hcol t; omega⟩ := by ext; simp; omega
        have heq2 : (⟨S.col t - 1 + 2, by have := S.hcol t; omega⟩ : Fin (n + 1)) =
            ⟨S.col t + 1, S.hcol t⟩ := by ext; simp; omega
        rw [heq1, heq2] at hsw
        have hc_eq : c = ⟨S.col t - 1, by have := hcol' u; omega⟩ := by ext; simp [c, hcu]
        have hc1_eq : c1 = ⟨S.col t - 1 + 1, by have := hcol' u; omega⟩ := by ext; simp [c1, hcu]
        rw [hc_eq, hc1_eq]
        exact hsw
  let S' : HalfPeriod n :=
    { N := N'
      perm := fun u => delLastPerm (S.perm (idx u))
      col := col'
      hcol := hcol'
      hstart := hperm_start
      hend := hperm_end
      hstep := hperm_step }
  refine ⟨S', fun c hc => ?_⟩
  rw [S.Acard_eq (by omega), S.Bcard_eq hc]
  have hdisj : Disjoint (S.Aset c (by omega)) (S.Bset (c + 1) hc) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Aset, Bset, mem_filter] at h1 h2
    omega
  rw [← card_union_of_disjoint hdisj]
  unfold ch
  refine Finset.card_bij (fun u _ => emb u) ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_univ, true_and, S'] at hu
    have ht : emb u ∈ keep := orderEmbOfFin_mem keep rfl u
    dsimp only [col'] at hu
    rcases hkeep_dichot (emb u) ht with hgt | hlt
    · simp [hgt] at hu
      refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hu, ?_⟩)
      by_contra hge; push Not at hge
      have hne : emb u ≠ S.R c (by omega) := by
        intro heq
        simp only [keep, mem_filter, mem_univ, true_and] at ht
        rw [heq] at ht
        exact ht (S.R_spec (by omega)).2
      have hgt' : S.R c (by omega) < emb u := lt_of_le_of_ne hge hne.symm
      have hlt' := S.pos_last_lt_of_mem_Bset (by omega : c < n)
        (mem_filter.mpr ⟨mem_univ _, hu, hgt'⟩)
      omega
    · have hnot : ¬ (S.col (emb u) + 1 < (S.pos (emb u).castSucc (Fin.last n)).val) := by omega
      simp [hnot] at hu
      have hcol_eq : S.col (emb u) = c + 1 := by omega
      refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hcol_eq, ?_⟩)
      by_contra hle; push Not at hle
      have hne : emb u ≠ S.R (c + 1) hc := by
        intro heq
        simp only [keep, mem_filter, mem_univ, true_and] at ht
        rw [heq] at ht
        exact ht (S.R_spec hc).2
      have hlt' : emb u < S.R (c + 1) hc := lt_of_le_of_ne hle hne
      have hgt' := S.pos_last_gt_of_mem_Aset hc (mem_filter.mpr ⟨mem_univ _, hcol_eq, hlt'⟩)
      omega
  · intro u1 _ u2 _ heq
    exact emb.injective heq
  · intro t ht
    have ht_keep : t ∈ keep := by
      simp only [keep, mem_filter, mem_univ, true_and]
      rcases mem_union.mp ht with hA | hB
      · intro hp
        simp only [Aset, mem_filter, mem_univ, true_and] at hA
        exact hA.2.ne (S.R_unique (by omega) hA.1 hp)
      · intro hp
        simp only [Bset, mem_filter, mem_univ, true_and] at hB
        exact hB.2.ne' (S.R_unique hc hB.1 hp)
    have hr : t ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact ht_keep
    obtain ⟨u, hu⟩ := hr
    refine ⟨u, ?_, hu⟩
    simp only [mem_filter, mem_univ, true_and, S']
    dsimp only [col']
    rw [hu]
    rcases mem_union.mp ht with hA | hB
    · have hgt := S.pos_last_gt_of_mem_Aset (by omega) hA
      simp only [Aset, mem_filter, mem_univ, true_and] at hA
      rw [hA.1]
      simp [hgt]
    · have hlt := S.pos_last_lt_of_mem_Bset hc hB
      simp only [Bset, mem_filter, mem_univ, true_and] at hB
      simp [hB.1]; omega

/-- Lemma 6 of Ábrego & Fernández-Merchant (2005):
for any `HalfPeriod n` and `2 * k + 2 < n`,
`∑ c ∈ range (k + 1), (S.ch c + S.ch (n - 2 - c)) ≥ 3 * (k + 2).choose 2`. -/
public theorem k_edge_bound :
    ∀ (n : ℕ) (S : HalfPeriod n) (k : ℕ), 2 * k + 2 < n →
      3 * (k + 2).choose 2 ≤ ∑ c ∈ range (k + 1), (S.ch c + S.ch (n - 2 - c)) := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro S k hk
    obtain ⟨S', hch'⟩ := S.deleteLast
    have hsplit : ∑ c ∈ range (k + 1), (S.ch c + S.ch (n + 1 - 2 - c)) =
        2 * (k + 1) + S.Acard k + S.Bcard (n - 1 - k) +
        ∑ c ∈ range k, (S'.ch c + S'.ch (n - 2 - c)) := by
      have h1 : ∑ c ∈ range (k + 1), (S.ch c + S.ch (n + 1 - 2 - c)) =
          ∑ c ∈ range (k + 1),
            (2 + (S.Acard c + S.Bcard c) + (S.Acard (n - 1 - c) + S.Bcard (n - 1 - c))) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc' : c ≤ k := by simp [mem_range] at hc; omega
        have heq : n + 1 - 2 - c = n - 1 - c := by omega
        rw [heq, S.ch_eq_A_add_B_add_one (by omega), S.ch_eq_A_add_B_add_one (by omega)]
        omega
      rw [h1]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hA_split : ∑ c ∈ range (k + 1), S.Acard c =
          (∑ c ∈ range k, S.Acard c) + S.Acard k := Finset.sum_range_succ _ k
      have hB_split : ∑ c ∈ range (k + 1), S.Bcard c =
          S.Bcard 0 + ∑ c ∈ range k, S.Bcard (c + 1) := by
        rw [Finset.sum_range_succ', add_comm]
      have hAn_split : ∑ c ∈ range (k + 1), S.Acard (n - 1 - c) =
          S.Acard (n - 1) + ∑ c ∈ range k, S.Acard (n - 2 - c) := by
        rw [Finset.sum_range_succ', add_comm]
        simp only [Nat.sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun c _ => by congr 1; omega
      have hBn_split : ∑ c ∈ range (k + 1), S.Bcard (n - 1 - c) =
          (∑ c ∈ range k, S.Bcard (n - 1 - c)) + S.Bcard (n - 1 - k) :=
        Finset.sum_range_succ _ k
      have hS'_lo : ∑ c ∈ range k, S'.ch c =
          (∑ c ∈ range k, S.Acard c) + ∑ c ∈ range k, S.Bcard (c + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c hc => ?_
        have : c < k := mem_range.mp hc
        exact hch' c (by omega)
      have hS'_hi : ∑ c ∈ range k, S'.ch (n - 2 - c) =
          (∑ c ∈ range k, S.Acard (n - 2 - c)) + ∑ c ∈ range k, S.Bcard (n - 1 - c) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c hc => ?_
        have : c < k := mem_range.mp hc
        have := hch' (n - 2 - c) (by omega)
        have heq : n - 2 - c + 1 = n - 1 - c := by omega
        rwa [heq] at this
      rw [hA_split, hB_split, hAn_split, hBn_split, S.Bcard_zero (by omega),
          S.Acard_last (by omega), hS'_lo, hS'_hi]
      omega
    have hAB := S.card_A_add_card_B_ge (k := k) (by omega)
    cases k with
    | zero =>
      simp only [Nat.choose_two_right, range_zero, sum_empty, add_zero] at hsplit ⊢
      omega
    | succ m =>
      have hIH := ih S' m (by omega)
      have hch_eq : 3 * (m + 1 + 2).choose 2 = 3 * (m + 2) + 3 * (m + 2).choose 2 := by
        have h1 : (m + 1 + 2).choose 2 = (m + 2) + (m + 2).choose 2 := by
          have : m + 1 + 2 = (m + 2) + 1 := by omega
          rw [this, Nat.choose_succ_succ, Nat.choose_one_right]
        omega
      omega

end HalfPeriod


/-! ## Section 3: Constructing a HalfPeriod from a point set in general position -/

private theorem shear_orient (a b c : Plane) (lam : ℝ) :
    orient (a.1, a.2 + lam * a.1) (b.1, b.2 + lam * b.1) (c.1, c.2 + lam * c.1) = orient a b c := by
  unfold orient; ring

private theorem exists_shear_y_inj {n : ℕ} {p : Fin n → Plane} (hp : Function.Injective p) :
    ∃ lam : ℝ, Function.Injective (fun i => (p i).2 + lam * (p i).1) := by
  classical
  let bad : Finset ℝ :=
    (univ ×ˢ univ : Finset (Fin n × Fin n)).image
      (fun q => ((p q.2).2 - (p q.1).2) / ((p q.1).1 - (p q.2).1))
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset bad
  refine ⟨lam, fun i j hij => ?_⟩
  by_contra hne
  dsimp only at hij
  by_cases hx : (p i).1 = (p j).1
  · have hy : (p i).2 = (p j).2 := by rw [hx] at hij; linarith
    exact hne (hp (Prod.ext hx hy))
  · have hsub : (p i).1 - (p j).1 ≠ 0 := sub_ne_zero.mpr hx
    have heq : lam = ((p j).2 - (p i).2) / ((p i).1 - (p j).1) := by
      rw [eq_div_iff hsub]; linarith
    apply hlam
    rw [heq]
    exact mem_image.mpr ⟨(i, j), mem_product.mpr ⟨mem_univ _, mem_univ _⟩, rfl⟩

private theorem two_mul_sum_lt {n : ℕ} (f : Fin n → Fin n → ℕ) (hsym : ∀ u v, f u v = f v u) :
    2 * ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), f u v =
      ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u ≠ v), f u v := by
  have hsplit : ∀ u : Fin n,
      ∑ v ∈ univ.filter (fun v => u ≠ v), f u v =
        (∑ v ∈ univ.filter (fun v => u < v), f u v) +
        (∑ v ∈ univ.filter (fun v => v < u), f u v) := by
    intro u
    rw [← Finset.sum_union]
    · congr 1
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_union]
      exact ne_iff_lt_or_gt
    · rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [mem_filter] at h1 h2
      exact (lt_asymm h1.2 h2.2)
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hgt : ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => v < u), f u v =
      ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), f u v := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp [hsym]
  rw [hgt, two_mul]

public theorem exists_sorted_config {n : ℕ} (p : Fin n → Plane) (hp : GeneralPosition p) :
    ∃ r : Fin n → Plane,
      (∀ i j : Fin n, i < j → (r j).2 < (r i).2) ∧
      (∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (r a) (r b) (r c) ≠ 0) ∧
      (∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), leftCount r u v * leftCount r v u =
       ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), leftCount p u v * leftCount p v u) := by
  classical
  obtain ⟨lam, hlam⟩ := exists_shear_y_inj hp.1
  let q : Fin n → Plane := fun i => ((p i).1, (p i).2 + lam * (p i).1)
  have hq_orient : ∀ a b c, orient (q a) (q b) (q c) = orient (p a) (p b) (p c) :=
    fun a b c => shear_orient (p a) (p b) (p c) lam
  have hq_left : ∀ u v, leftCount q u v = leftCount p u v := by
    intro u v
    unfold leftCount
    congr 1; ext w; simp [hq_orient]
  let ys : Finset ℝ := univ.image (fun i => (q i).2)
  have hys_card : ys.card = n := by
    rw [Finset.card_image_of_injective _ hlam, Finset.card_univ, Fintype.card_fin]
  let emb : Fin n ↪o ℝ := ys.orderEmbOfFin hys_card
  have hex_pre : ∀ i : Fin n, ∃ j : Fin n, (q j).2 = emb (Fin.rev i) := by
    intro i
    have hmem : emb (Fin.rev i) ∈ ys := orderEmbOfFin_mem ys hys_card (Fin.rev i)
    obtain ⟨j, _, hj⟩ := mem_image.mp hmem
    exact ⟨j, hj⟩
  choose f hf using hex_pre
  have hf_inj : Function.Injective f := by
    intro i1 i2 heq
    have h1 : emb (Fin.rev i1) = emb (Fin.rev i2) := by rw [← hf i1, ← hf i2, heq]
    exact Fin.rev_injective (emb.injective h1)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨q ∘ σ, ?_, ?_, ?_⟩
  · intro i j hij
    change (q (f j)).2 < (q (f i)).2
    rw [hf j, hf i]
    exact emb.strictMono (Fin.rev_lt_rev.mpr hij)
  · intro a b c hab hac hbc
    change orient (q (σ a)) (q (σ b)) (q (σ c)) ≠ 0
    rw [hq_orient]
    exact orient_ne_zero_gp hp (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne hbc)
  · have hleft_r : ∀ u v, leftCount (q ∘ σ) u v = leftCount p (σ u) (σ v) := by
      intro u v
      rw [← hq_left]
      unfold leftCount
      refine Finset.card_bij (fun w _ => σ w) ?_ ?_ ?_
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact hw
      · intro w1 _ w2 _ h; exact σ.injective h
      · intro w hw
        refine ⟨σ.symm w, ?_, Equiv.apply_symm_apply σ w⟩
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        simpa using hw
    have h2 : 2 * ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
          leftCount (q ∘ σ) u v * leftCount (q ∘ σ) v u =
        2 * ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
          leftCount p u v * leftCount p v u := by
      rw [two_mul_sum_lt (fun u v => leftCount (q ∘ σ) u v * leftCount (q ∘ σ) v u)
            (fun u v => mul_comm _ _),
          two_mul_sum_lt (fun u v => leftCount p u v * leftCount p v u)
            (fun u v => mul_comm _ _)]
      simp_rw [hleft_r, Finset.sum_filter]
      have hinner : ∀ u : Fin n,
          (∑ a : Fin n, if u ≠ a then leftCount p (σ u) (σ a) * leftCount p (σ a) (σ u) else 0) =
          ∑ v : Fin n, if σ u ≠ v then leftCount p (σ u) v * leftCount p v (σ u) else 0 := by
        intro u
        rw [← Equiv.sum_comp σ (fun v => if σ u ≠ v then leftCount p (σ u) v * leftCount p v (σ u) else 0)]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : u = a
        · simp [h]
        · simp [h, σ.injective.ne h]
      simp_rw [hinner]
      exact Equiv.sum_comp σ (fun u => ∑ v : Fin n, if u ≠ v then leftCount p u v * leftCount p v u else 0)
    omega

private theorem card_ordered_pairs (n : ℕ) :
    (univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).card = n.choose 2 := by
  classical
  have hpc : ((univ : Finset (Fin n)).powersetCard 2).card = n.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpc]
  refine Finset.card_bij (fun e _ => ({e.1, e.2} : Finset (Fin n))) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    rw [mem_powersetCard]
    exact ⟨subset_univ _, Finset.card_pair (ne_of_lt he)⟩
  · intro e1 he1 e2 he2 heq
    simp only [mem_filter, mem_univ, true_and] at he1 he2
    have hmem1 : e1.1 ∈ ({e2.1, e2.2} : Finset (Fin n)) := by rw [← heq]; simp
    have hmem2 : e1.2 ∈ ({e2.1, e2.2} : Finset (Fin n)) := by rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at hmem1 hmem2
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exfalso; exact ne_of_lt he1 (h1.trans h2.symm)
    · exact Prod.ext h1 h2
    · exfalso; rw [h1, h2] at he1; exact lt_asymm he1 he2
    · exfalso; exact ne_of_lt he1 (h1.trans h2.symm)
  · intro s hs
    rw [mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, hgt⟩, Finset.pair_comm b a⟩

private theorem leftCount_add_right {n : ℕ} (r : Fin n → Plane)
    (hgp : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (r a) (r b) (r c) ≠ 0)
    {u v : Fin n} (huv : u ≠ v) :
    leftCount r u v + leftCount r v u + 2 = n := by
  classical
  let s1 := univ.filter (fun w => 0 < orient (r u) (r v) (r w))
  let s2 := univ.filter (fun w => 0 < orient (r v) (r u) (r w))
  let s3 : Finset (Fin n) := {u, v}
  have hd12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [s1, s2, mem_filter] at h1 h2
    rw [orient_swap_ab] at h2
    linarith
  have hd123 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]
    intro w h12 h3
    simp only [s3, mem_insert, mem_singleton] at h3
    simp only [mem_union, s1, s2, mem_filter] at h12
    rcases h3 with rfl | rfl <;> rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;>
      (unfold orient at h; linarith)
  have hunion : (s1 ∪ s2) ∪ s3 = univ := by
    ext w
    simp only [mem_union, s1, s2, s3, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      iff_true]
    by_cases hwu : w = u
    · exact Or.inr (Or.inl hwu)
    · by_cases hwv : w = v
      · exact Or.inr (Or.inr hwv)
      · left
        have hnz := hgp u v w huv (Ne.symm hwu) (Ne.symm hwv)
        rcases lt_or_gt_of_ne hnz with hlt | hgt
        · right; rw [orient_swap_ab]; linarith
        · left; exact hgt
  have hcard : ((s1 ∪ s2) ∪ s3).card = n := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  rw [card_union_of_disjoint hd123, card_union_of_disjoint hd12, Finset.card_pair huv] at hcard
  exact hcard

public theorem halfPeriod_of_sorted {n : ℕ} (r : Fin n → Plane)
    (hy : ∀ i j : Fin n, i < j → (r j).2 < (r i).2)
    (hgp : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → orient (r a) (r b) (r c) ≠ 0) :
    ∃ S : HalfPeriod n, S.N = n.choose 2 ∧
      ∑ t : Fin S.N, S.col t * (n - 2 - S.col t) =
        ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), leftCount r u v * leftCount r v u := by
  classical
  let dual : Fin n → ℝ → ℝ := fun i τ => (r i).1 + τ * (r i).2
  let slope : Fin n × Fin n → ℝ := fun e => ((r e.2).1 - (r e.1).1) / ((r e.1).2 - (r e.2).2)
  let key : Fin n × Fin n → ℝ ×ₗ ℝ := fun e => toLex (slope e, dual e.1 (slope e))
  have hdual_sub : ∀ {i j : Fin n} (hij : i < j) (τ : ℝ),
      dual j τ - dual i τ = ((r i).2 - (r j).2) * (slope (i, j) - τ) := by
    intro i j hij τ
    have hpos : (r i).2 - (r j).2 ≠ 0 := ne_of_gt (sub_pos.mpr (hy i j hij))
    dsimp only [dual, slope]
    field_simp
    ring
  have hdual_orient : ∀ {i j : Fin n} (hij : i < j) (k : Fin n),
      ((r i).2 - (r j).2) * (dual k (slope (i, j)) - dual i (slope (i, j))) =
        orient (r i) (r j) (r k) := by
    intro i j hij k
    have hpos : (r i).2 - (r j).2 ≠ 0 := ne_of_gt (sub_pos.mpr (hy i j hij))
    dsimp only [dual, slope, orient]
    field_simp
    ring
  have hdual_eq_at_slope : ∀ {i j : Fin n} (hij : i < j),
      dual j (slope (i, j)) = dual i (slope (i, j)) := by
    intro i j hij
    have := hdual_sub hij (slope (i, j))
    linarith
  have hdual_ne_at_slope : ∀ {i j k : Fin n} (hij : i < j), k ≠ i → k ≠ j →
      dual k (slope (i, j)) ≠ dual i (slope (i, j)) := by
    intro i j k hij hki hkj heq
    have h1 := hdual_orient hij k
    rw [heq, sub_self, mul_zero] at h1
    exact hgp i j k (ne_of_lt hij) (Ne.symm hki) (Ne.symm hkj) h1.symm
  let pairs : Finset (Fin n × Fin n) := univ.filter (fun e => e.1 < e.2)
  have hkey_inj : Set.InjOn key pairs := by
    intro e1 he1 e2 he2 heq
    simp only [Finset.mem_coe, pairs, mem_filter, mem_univ, true_and] at he1 he2
    have hpair : (slope e1, dual e1.1 (slope e1)) = (slope e2, dual e2.1 (slope e2)) :=
      toLex.injective heq
    have hsl : slope e1 = slope e2 := congrArg Prod.fst hpair
    have hvl : dual e1.1 (slope e1) = dual e2.1 (slope e2) := congrArg Prod.snd hpair
    rw [← hsl] at hvl
    have hvl2 : dual e2.2 (slope e1) = dual e1.1 (slope e1) := by
      rw [hsl, hdual_eq_at_slope he2, ← hsl, ← hvl]
    have he21 : e2.1 = e1.1 ∨ e2.1 = e1.2 := by
      by_contra h
      push Not at h
      exact hdual_ne_at_slope he1 h.1 h.2 hvl.symm
    have he22 : e2.2 = e1.1 ∨ e2.2 = e1.2 := by
      by_contra h
      push Not at h
      exact hdual_ne_at_slope he1 h.1 h.2 hvl2
    rcases he21 with h1 | h1 <;> rcases he22 with h2 | h2
    · exfalso; exact ne_of_lt he2 (h1.trans h2.symm)
    · exact Prod.ext h1.symm h2.symm
    · exfalso; rw [h1, h2] at he2; exact lt_asymm he1 he2
    · exfalso; exact ne_of_lt he2 (h1.trans h2.symm)
  let N := n.choose 2
  let keys : Finset (ℝ ×ₗ ℝ) := pairs.image key
  have hkeys_card : keys.card = N := by
    rw [Finset.card_image_of_injOn hkey_inj, card_ordered_pairs]
  let kemb : Fin N ↪o (ℝ ×ₗ ℝ) := keys.orderEmbOfFin hkeys_card
  have hex_pair : ∀ t : Fin N, ∃ e ∈ pairs, key e = kemb t := by
    intro t
    have hmem : kemb t ∈ keys := orderEmbOfFin_mem keys hkeys_card t
    exact mem_image.mp hmem
  choose seq hseq_mem hseq_key using hex_pair
  have hseq_lt : ∀ t : Fin N, (seq t).1 < (seq t).2 := fun t =>
    (mem_filter.mp (hseq_mem t)).2
  have hseq_inj : Function.Injective seq := by
    intro t1 t2 heq
    apply kemb.injective
    rw [← hseq_key t1, ← hseq_key t2, heq]
  have hseq_mono : ∀ t1 t2 : Fin N, t1 < t2 ↔ key (seq t1) < key (seq t2) := by
    intro t1 t2
    rw [hseq_key t1, hseq_key t2]
    exact kemb.lt_iff_lt.symm
  have hex_idx : ∀ {a b : Fin n}, a < b → ∃ t : Fin N, seq t = (a, b) := by
    intro a b hab
    have hmem : key (a, b) ∈ keys := mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab⟩, rfl⟩
    have hr : key (a, b) ∈ Set.range kemb := by rw [Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨t, ht⟩ := hr
    refine ⟨t, hkey_inj (hseq_mem t) (mem_filter.mpr ⟨mem_univ _, hab⟩) ?_⟩
    rw [hseq_key t, ht]
  let idx : ∀ {a b : Fin n}, a < b → Fin N := fun hab => (hex_idx hab).choose
  have hidx_spec : ∀ {a b : Fin n} (hab : a < b), seq (idx hab) = (a, b) :=
    fun hab => (hex_idx hab).choose_spec
  have hidx_eq : ∀ (t : Fin N), idx (hseq_lt t) = t := fun t =>
    hseq_inj ((hidx_spec (hseq_lt t)).trans (Prod.eta (seq t)))
  -- Strict total order `before t` on `Fin n` at time `t : Fin (N + 1)`
  let before : Fin (N + 1) → Fin n → Fin n → Prop := fun t a b =>
    if hab : a < b then t.val ≤ (idx hab).val
    else if hba : b < a then (idx hba).val < t.val
    else False
  have hbefore_irrefl : ∀ t a, ¬ before t a a := by
    intro t a; simp [before]
  have hbefore_lt : ∀ t {a b : Fin n} (hab : a < b), before t a b ↔ t.val ≤ (idx hab).val := by
    intro t a b hab; simp [before, hab]
  have hbefore_gt : ∀ t {a b : Fin n} (hba : b < a), before t a b ↔ (idx hba).val < t.val := by
    intro t a b hba
    have hnot : ¬ a < b := not_lt.mpr (le_of_lt hba)
    simp [before, hnot, hba]
  have hbefore_asymm : ∀ t a b, before t a b → ¬ before t b a := by
    intro t a b h
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [hbefore_lt t hab] at h
      rw [hbefore_gt t hab]; omega
    · exact (hbefore_irrefl t a h).elim
    · rw [hbefore_gt t hba] at h
      rw [hbefore_lt t hba]; omega
  have hbefore_total : ∀ t {a b : Fin n}, a ≠ b → before t a b ∨ before t b a := by
    intro t a b hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · rw [hbefore_lt t hab, hbefore_gt t hab]; omega
    · rw [hbefore_gt t hba, hbefore_lt t hba]; omega
  have hbefore_of_dual_lt : ∀ (t : Fin (N + 1)) (τ : ℝ),
      (∀ u : Fin N, u.val < t.val → slope (seq u) ≤ τ) →
      (∀ u : Fin N, t.val ≤ u.val → τ ≤ slope (seq u)) →
      ∀ a b : Fin n, dual a τ < dual b τ → before t a b := by
    intro t τ hle hge a b hlt
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [hbefore_lt t hab]
      have hpos : 0 < (r a).2 - (r b).2 := sub_pos.mpr (hy a b hab)
      have hsub := hdual_sub hab τ
      have hsl : τ < slope (a, b) := by nlinarith
      by_contra hnot
      have h1 := hle (idx hab) (by omega)
      rw [hidx_spec hab] at h1
      linarith
    · exact (lt_irrefl _ hlt).elim
    · rw [hbefore_gt t hba]
      have hpos : 0 < (r b).2 - (r a).2 := sub_pos.mpr (hy b a hba)
      have hsub := hdual_sub hba τ
      have hsl : slope (b, a) < τ := by nlinarith
      by_contra hnot
      have h1 := hge (idx hba) (by omega)
      rw [hidx_spec hba] at h1
      linarith
  have hbefore_trans : ∀ t a b c, before t a b → before t b c → before t a c := by
    intro t a b c hab hbc
    have hne_ab : a ≠ b := fun h => by subst h; exact hbefore_irrefl t a hab
    have hne_bc : b ≠ c := fun h => by subst h; exact hbefore_irrefl t b hbc
    have hne_ac : a ≠ c := fun h => by subst h; exact hbefore_asymm t a b hab hbc
    by_cases ht0 : t.val = 0
    · have h1 : a < b := by
        rcases lt_or_gt_of_ne hne_ab with h | h
        · exact h
        · rw [hbefore_gt t h] at hab; omega
      have h2 : b < c := by
        rcases lt_or_gt_of_ne hne_bc with h | h
        · exact h
        · rw [hbefore_gt t h] at hbc; omega
      rw [hbefore_lt t (lt_trans h1 h2)]; omega
    · by_cases htN : t.val = N
      · have h1 : b < a := by
          rcases lt_or_gt_of_ne hne_ab with h | h
          · rw [hbefore_lt t h] at hab; have := (idx h).isLt; omega
          · exact h
        have h2 : c < b := by
          rcases lt_or_gt_of_ne hne_bc with h | h
          · rw [hbefore_lt t h] at hbc; have := (idx h).isLt; omega
          · exact h
        rw [hbefore_gt t (lt_trans h2 h1)]; have := (idx (lt_trans h2 h1)).isLt; omega
      · let tprev : Fin N := ⟨t.val - 1, by omega⟩
        let tnext : Fin N := ⟨t.val, by omega⟩
        have hlt_pn : tprev < tnext := by change t.val - 1 < t.val; omega
        have hkey_lt : key (seq tprev) < key (seq tnext) := (hseq_mono tprev tnext).mp hlt_pn
        have hsl_le : slope (seq tprev) ≤ slope (seq tnext) := by
          simp only [key, Prod.Lex.lt_iff, ofLex_toLex] at hkey_lt
          rcases hkey_lt with h | ⟨h, _⟩ <;> linarith
        let τ := (slope (seq tprev) + slope (seq tnext)) / 2
        have hle_τ : ∀ u : Fin N, u.val < t.val → slope (seq u) ≤ τ := by
          intro u hu
          have hle_u : u ≤ tprev := by change u.val ≤ t.val - 1; omega
          have hkey_le : key (seq u) ≤ key (seq tprev) := by
            rcases eq_or_lt_of_le hle_u with rfl | hlt'
            · exact le_rfl
            · exact le_of_lt ((hseq_mono u tprev).mp hlt')
          have hsl_u : slope (seq u) ≤ slope (seq tprev) := by
            rcases eq_or_lt_of_le hkey_le with heq | hlt'
            · exact le_of_eq (congrArg Prod.fst (toLex.injective heq))
            · simp only [key, Prod.Lex.lt_iff, ofLex_toLex] at hlt'
              rcases hlt' with h | ⟨h, _⟩ <;> linarith
          dsimp only [τ]; linarith
        have hge_τ : ∀ u : Fin N, t.val ≤ u.val → τ ≤ slope (seq u) := by
          intro u hu
          have hle_u : tnext ≤ u := by change t.val ≤ u.val; omega
          have hkey_le : key (seq tnext) ≤ key (seq u) := by
            rcases eq_or_lt_of_le hle_u with rfl | hlt'
            · exact le_rfl
            · exact le_of_lt ((hseq_mono tnext u).mp hlt')
          have hsl_u : slope (seq tnext) ≤ slope (seq u) := by
            rcases eq_or_lt_of_le hkey_le with heq | hlt'
            · exact le_of_eq (congrArg Prod.fst (toLex.injective heq))
            · simp only [key, Prod.Lex.lt_iff, ofLex_toLex] at hlt'
              rcases hlt' with h | ⟨h, _⟩ <;> linarith
          dsimp only [τ]; linarith
        have hd_ab : dual a τ ≤ dual b τ := by
          by_contra hgt; push Not at hgt
          exact hbefore_asymm t a b hab (hbefore_of_dual_lt t τ hle_τ hge_τ b a hgt)
        have hd_bc : dual b τ ≤ dual c τ := by
          by_contra hgt; push Not at hgt
          exact hbefore_asymm t b c hbc (hbefore_of_dual_lt t τ hle_τ hge_τ c b hgt)
        have hd_ac : dual a τ < dual c τ := by
          rcases lt_or_eq_of_le hd_ab with h1 | h1
          · exact lt_of_lt_of_le h1 hd_bc
          · rcases lt_or_eq_of_le hd_bc with h2 | h2
            · exact lt_of_eq_of_lt h1 h2
            · exfalso
              have hor : orient (r a) (r b) (r c) = 0 := by
                have h1' : (r b).1 - (r a).1 = -τ * ((r b).2 - (r a).2) := by
                  dsimp only [dual] at h1; linarith
                have h2' : (r c).1 - (r a).1 = -τ * ((r c).2 - (r a).2) := by
                  dsimp only [dual] at h1 h2; linarith
                unfold orient; rw [h1', h2']; ring
              exact hgp a b c hne_ab hne_ac hne_bc hor
        exact hbefore_of_dual_lt t τ hle_τ hge_τ a c hd_ac
  -- Convert `before t` to a permutation `perm t : Equiv.Perm (Fin n)` via rank
  let rankFun : Fin (N + 1) → Fin n → Fin n := fun t x =>
    ⟨(univ.filter (fun z => before t z x)).card, by
      have hss : univ.filter (fun z => before t z x) ⊂ univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨subset_univ _, fun heq => ?_⟩
        have hx : x ∈ univ.filter (fun z => before t z x) := by rw [heq]; exact mem_univ x
        exact hbefore_irrefl t x (mem_filter.mp hx).2
      have := Finset.card_lt_card hss
      simpa using this⟩
  have hrank_mono : ∀ t a b, before t a b → (rankFun t a).val < (rankFun t b).val := by
    intro t a b hab
    change (univ.filter (fun z => before t z a)).card < (univ.filter (fun z => before t z b)).card
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => ?_, fun heq => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact hbefore_trans t z a b hz hab
    · have ha : a ∈ univ.filter (fun z => before t z b) := mem_filter.mpr ⟨mem_univ _, hab⟩
      rw [← heq] at ha
      exact hbefore_irrefl t a (mem_filter.mp ha).2
  have hrank_inj : ∀ t, Function.Injective (rankFun t) := by
    intro t a b heq
    by_contra hne
    rcases hbefore_total t hne with h | h
    · exact ne_of_lt (hrank_mono t a b h) (congrArg Fin.val heq)
    · exact ne_of_gt (hrank_mono t b a h) (congrArg Fin.val heq)
  let posPerm : Fin (N + 1) → Equiv.Perm (Fin n) := fun t =>
    Equiv.ofBijective (rankFun t) (Finite.injective_iff_bijective.mp (hrank_inj t))
  let perm : Fin (N + 1) → Equiv.Perm (Fin n) := fun t => (posPerm t).symm
  have hpos_val : ∀ t x, (posPerm t x).val = (univ.filter (fun z => before t z x)).card :=
    fun _ _ => rfl
  have hstart : perm ⟨0, by omega⟩ = Equiv.refl (Fin n) := by
    have hpos0 : posPerm ⟨0, by omega⟩ = Equiv.refl (Fin n) := by
      ext x
      rw [hpos_val]
      have hfilt : univ.filter (fun z : Fin n => before ⟨0, by omega⟩ z x) =
          univ.filter (fun z : Fin n => z < x) := by
        ext z
        simp only [mem_filter, mem_univ, true_and]
        rcases lt_trichotomy z x with h | rfl | h
        · simp [hbefore_lt, h]
        · simp [hbefore_irrefl]
        · simp [hbefore_gt, h, not_lt.mpr (le_of_lt h)]
      rw [hfilt]
      have hcard : (univ.filter (fun z : Fin n => z < x)).card = (range x.val).card := by
        refine Finset.card_bij (fun (z : Fin n) _ => z.val) ?_ ?_ ?_
        · intro z hz
          simp only [mem_filter, mem_univ, true_and] at hz
          exact mem_range.mpr hz
        · intro z1 _ z2 _ h; exact Fin.ext h
        · intro k hk
          have hkx : k < x.val := mem_range.mp hk
          exact ⟨⟨k, lt_trans hkx x.isLt⟩, mem_filter.mpr ⟨mem_univ _, hkx⟩, rfl⟩
      rw [hcard, Finset.card_range]
      rfl
    show (posPerm ⟨0, by omega⟩).symm = Equiv.refl (Fin n)
    rw [hpos0]
    rfl
  have hend : ∀ i : Fin n, perm ⟨N, by omega⟩ i = Fin.rev i := by
    have hposN : ∀ x : Fin n, posPerm ⟨N, by omega⟩ x = Fin.rev x := by
      intro x
      ext
      rw [hpos_val]
      have hfilt : univ.filter (fun z : Fin n => before ⟨N, by omega⟩ z x) =
          univ.filter (fun z : Fin n => x < z) := by
        ext z
        simp only [mem_filter, mem_univ, true_and]
        have hNval : (⟨N, by omega⟩ : Fin (N + 1)).val = N := rfl
        rcases lt_trichotomy z x with h | rfl | h
        · have := (idx h).isLt
          rw [hbefore_lt _ h, hNval]
          exact iff_of_false (by omega) (not_lt.mpr (le_of_lt h))
        · simp [hbefore_irrefl]
        · have := (idx h).isLt
          rw [hbefore_gt _ h, hNval]
          exact iff_of_true (by omega) h
      rw [hfilt]
      simp only [Fin.val_rev]
      have hcard : (univ.filter (fun z : Fin n => x < z)).card = (range (n - (x.val + 1))).card := by
        refine Finset.card_bij (fun (z : Fin n) _ => z.val - (x.val + 1)) ?_ ?_ ?_
        · intro z hz
          simp only [mem_filter, mem_univ, true_and] at hz
          rw [mem_range]; have := z.isLt; omega
        · intro z1 hz1 z2 hz2 heq
          simp only [mem_filter, mem_univ, true_and] at hz1 hz2
          ext; omega
        · intro k hk
          rw [mem_range] at hk
          refine ⟨⟨x.val + 1 + k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by change x.val < x.val + 1 + k; omega⟩, ?_⟩
          simp
      rw [hcard, Finset.card_range]
    intro i
    show (posPerm ⟨N, by omega⟩).symm i = Fin.rev i
    rw [Equiv.symm_apply_eq, hposN, Fin.rev_rev]
  -- Step properties
  let col : Fin N → ℕ := fun t => (posPerm t.castSucc (seq t).1).val
  have hbefore_step_agree : ∀ (t : Fin N) (a b : Fin n),
      ¬ ({a, b} = ({(seq t).1, (seq t).2} : Finset (Fin n))) →
      (before t.succ a b ↔ before t.castSucc a b) := by
    intro t a b hne
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [hbefore_lt t.succ hab, hbefore_lt t.castSucc hab]
      have hidx_ne : idx hab ≠ t := by
        intro heq
        apply hne
        have hsp := hidx_spec hab
        rw [heq] at hsp
        have h1 : (seq t).1 = a := congrArg Prod.fst hsp
        have h2 : (seq t).2 = b := congrArg Prod.snd hsp
        rw [h1, h2]
      have : (idx hab).val ≠ t.val := fun h => hidx_ne (Fin.ext h)
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    · simp [hbefore_irrefl]
    · rw [hbefore_gt t.succ hba, hbefore_gt t.castSucc hba]
      have hidx_ne : idx hba ≠ t := by
        intro heq
        apply hne
        have hsp := hidx_spec hba
        rw [heq] at hsp
        have h1 : (seq t).1 = b := congrArg Prod.fst hsp
        have h2 : (seq t).2 = a := congrArg Prod.snd hsp
        rw [h1, h2, Finset.pair_comm]
      have : (idx hba).val ≠ t.val := fun h => hidx_ne (Fin.ext h)
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
  have hbefore_uv_pre : ∀ t : Fin N, before t.castSucc (seq t).1 (seq t).2 := by
    intro t
    rw [hbefore_lt t.castSucc (hseq_lt t), hidx_eq t]
    simp
  have hbefore_vu_post : ∀ t : Fin N, before t.succ (seq t).2 (seq t).1 := by
    intro t
    rw [hbefore_gt t.succ (hseq_lt t), hidx_eq t]
    simp
  have hno_between_uv : ∀ (t : Fin N) (z : Fin n),
      ¬ (before t.castSucc (seq t).1 z ∧ before t.castSucc z (seq t).2) := by
    intro t z ⟨h1, h2⟩
    have hz1 : z ≠ (seq t).1 := fun h => by subst h; exact hbefore_irrefl _ _ h1
    have hz2 : z ≠ (seq t).2 := fun h => by subst h; exact hbefore_irrefl _ _ h2
    have hne1 : ({(seq t).1, z} : Finset (Fin n)) ≠ {(seq t).1, (seq t).2} := by
      intro heq
      have : z ∈ ({(seq t).1, (seq t).2} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at this
      exact this.elim hz1 hz2
    have hne2 : ({z, (seq t).2} : Finset (Fin n)) ≠ {(seq t).1, (seq t).2} := by
      intro heq
      have : z ∈ ({(seq t).1, (seq t).2} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at this
      exact this.elim hz1 hz2
    have h1' := (hbefore_step_agree t _ _ hne1).mpr h1
    have h2' := (hbefore_step_agree t _ _ hne2).mpr h2
    exact hbefore_asymm t.succ _ _ (hbefore_trans t.succ _ _ _ h1' h2') (hbefore_vu_post t)
  have hpos_v_pre : ∀ t : Fin N, (posPerm t.castSucc (seq t).2).val = col t + 1 := by
    intro t
    dsimp only [col]
    rw [hpos_val, hpos_val]
    have heq : univ.filter (fun z => before t.castSucc z (seq t).2) =
        insert (seq t).1 (univ.filter (fun z => before t.castSucc z (seq t).1)) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hzv
        by_cases hzu : z = (seq t).1
        · exact Or.inl hzu
        · right
          rcases hbefore_total t.castSucc hzu with h | h
          · exact h
          · exact (hno_between_uv t z ⟨h, hzv⟩).elim
      · rintro (rfl | hzu)
        · exact hbefore_uv_pre t
        · exact hbefore_trans t.castSucc z (seq t).1 (seq t).2 hzu (hbefore_uv_pre t)
    have hnotmem : (seq t).1 ∉ univ.filter (fun z => before t.castSucc z (seq t).1) := by
      simp [hbefore_irrefl]
    rw [heq, card_insert_of_notMem hnotmem]
  have hcol : ∀ t : Fin N, col t + 1 < n := by
    intro t
    rw [← hpos_v_pre t]
    exact (posPerm t.castSucc (seq t).2).isLt
  have hstep : ∀ t : Fin N,
      let c : Fin n := ⟨col t, by have := hcol t; omega⟩
      let c1 : Fin n := ⟨col t + 1, hcol t⟩
      perm t.castSucc c < perm t.castSucc c1 ∧
      perm t.succ = (Equiv.swap c c1).trans (perm t.castSucc) := by
    intro t c c1
    have hc_eq : posPerm t.castSucc (seq t).1 = c := Fin.ext rfl
    have hc1_eq : posPerm t.castSucc (seq t).2 = c1 := Fin.ext (hpos_v_pre t)
    have hpc : perm t.castSucc c = (seq t).1 := by
      dsimp only [perm]; rw [← hc_eq, Equiv.symm_apply_apply]
    have hpc1 : perm t.castSucc c1 = (seq t).2 := by
      dsimp only [perm]; rw [← hc1_eq, Equiv.symm_apply_apply]
    refine ⟨?_, ?_⟩
    · rw [hpc, hpc1]; exact hseq_lt t
    · have hpos_succ : posPerm t.succ = (posPerm t.castSucc).trans (Equiv.swap c c1) := by
        ext x
        simp only [Equiv.trans_apply]
        by_cases hx1 : x = (seq t).1
        · subst hx1
          rw [hc_eq, Equiv.swap_apply_left, hpos_val]
          have heq : univ.filter (fun z => before t.succ z (seq t).1) =
              insert (seq t).2 (univ.filter (fun z => before t.castSucc z (seq t).1)) := by
            ext z
            simp only [mem_filter, mem_univ, true_and, mem_insert]
            by_cases hz2 : z = (seq t).2
            · subst hz2; simp [hbefore_vu_post t]
            · have hne : ({z, (seq t).1} : Finset (Fin n)) ≠ {(seq t).1, (seq t).2} := by
                intro h
                have : (seq t).2 ∈ ({z, (seq t).1} : Finset (Fin n)) := by rw [h]; simp
                simp only [mem_insert, mem_singleton] at this
                exact this.elim (Ne.symm hz2) (ne_of_gt (hseq_lt t))
              simp [hz2, hbefore_step_agree t z (seq t).1 hne]
          have hnot : (seq t).2 ∉ univ.filter (fun z => before t.castSucc z (seq t).1) := by
            simp only [mem_filter, mem_univ, true_and]
            exact hbefore_asymm t.castSucc _ _ (hbefore_uv_pre t)
          rw [heq, card_insert_of_notMem hnot]
          rfl
        · by_cases hx2 : x = (seq t).2
          · subst hx2
            rw [hc1_eq, Equiv.swap_apply_right, hpos_val]
            have heq : univ.filter (fun z => before t.succ z (seq t).2) =
                univ.filter (fun z => before t.castSucc z (seq t).1) := by
              ext z
              simp only [mem_filter, mem_univ, true_and]
              by_cases hz1 : z = (seq t).1
              · subst hz1
                exact iff_of_false (hbefore_asymm t.succ _ _ (hbefore_vu_post t)) (hbefore_irrefl _ _)
              · have hne : ({z, (seq t).2} : Finset (Fin n)) ≠ {(seq t).1, (seq t).2} := by
                  intro h
                  have : (seq t).1 ∈ ({z, (seq t).2} : Finset (Fin n)) := by rw [h]; simp
                  simp only [mem_insert, mem_singleton] at this
                  exact this.elim (Ne.symm hz1) (ne_of_lt (hseq_lt t))
                rw [hbefore_step_agree t z (seq t).2 hne]
                constructor
                · intro hzv
                  rcases hbefore_total t.castSucc hz1 with h | h
                  · exact h
                  · exact (hno_between_uv t z ⟨h, hzv⟩).elim
                · intro hzu
                  exact hbefore_trans t.castSucc z (seq t).1 (seq t).2 hzu (hbefore_uv_pre t)
            rw [heq]; rfl
          · have hne_c : posPerm t.castSucc x ≠ c := fun h =>
              hx1 ((posPerm t.castSucc).injective (h.trans hc_eq.symm))
            have hne_c1 : posPerm t.castSucc x ≠ c1 := fun h =>
              hx2 ((posPerm t.castSucc).injective (h.trans hc1_eq.symm))
            rw [Equiv.swap_apply_of_ne_of_ne hne_c hne_c1, hpos_val, hpos_val]
            congr 1; ext z
            simp only [mem_filter, mem_univ, true_and]
            have hne : ({z, x} : Finset (Fin n)) ≠ {(seq t).1, (seq t).2} := by
              intro h
              have : x ∈ ({(seq t).1, (seq t).2} : Finset (Fin n)) := by rw [← h]; simp
              simp only [mem_insert, mem_singleton] at this
              exact this.elim hx1 hx2
            exact hbefore_step_agree t z x hne
      dsimp only [perm]
      rw [hpos_succ, Equiv.symm_trans, Equiv.symm_swap]
  let S : HalfPeriod n :=
    { N := N
      perm := perm
      col := col
      hcol := hcol
      hstart := hstart
      hend := hend
      hstep := hstep }
  -- Identify `S.col t` with `leftCount r (seq t).2 (seq t).1`
  have hcol_eq_left : ∀ t : Fin N, col t = leftCount r (seq t).2 (seq t).1 := by
    intro t
    dsimp only [col]
    rw [hpos_val]
    unfold leftCount
    congr 1; ext z
    simp only [mem_filter, mem_univ, true_and]
    let u := (seq t).1
    let v := (seq t).2
    have huv : u < v := hseq_lt t
    let s := slope (u, v)
    by_cases hzu : z = u
    · subst hzu
      exact iff_of_false (hbefore_irrefl _ _) (by unfold orient; linarith)
    · by_cases hzv : z = v
      · subst hzv
        exact iff_of_false (hbefore_asymm t.castSucc _ _ (hbefore_uv_pre t))
          (by unfold orient; linarith)
      · have hpos : 0 < (r u).2 - (r v).2 := sub_pos.mpr (hy u v huv)
        have hor := hdual_orient huv z
        have hswap : orient (r v) (r u) (r z) = -orient (r u) (r v) (r z) := orient_swap_ab _ _ _
        have hdual_lt_iff : dual z s < dual u s ↔ 0 < orient (r v) (r u) (r z) := by
          constructor <;> intro h <;> nlinarith
        rw [← hdual_lt_iff]
        have hne_dual : dual z s ≠ dual u s := hdual_ne_at_slope huv hzu hzv
        have hdir : ∀ w : Fin n, w ≠ u → w ≠ v → dual w s < dual u s → before t.castSucc w u := by
          intro w hwu _ hlt
          rcases lt_or_gt_of_ne hwu with hlt' | hgt'
          · rw [hbefore_lt t.castSucc hlt']
            have hpw : 0 < (r w).2 - (r u).2 := sub_pos.mpr (hy w u hlt')
            have hsub := hdual_sub hlt' s
            have hsl : s < slope (w, u) := by nlinarith
            have hkey : key (seq t) < key (seq (idx hlt')) := by
              rw [hidx_spec hlt']
              change toLex (slope (seq t), _) < toLex (slope (w, u), _)
              rw [Prod.Lex.lt_iff]
              exact Or.inl hsl
            have hlt_t : t < idx hlt' := (hseq_mono t (idx hlt')).mpr hkey
            exact le_of_lt hlt_t
          · rw [hbefore_gt t.castSucc hgt']
            have hpw : 0 < (r u).2 - (r w).2 := sub_pos.mpr (hy u w hgt')
            have hsub := hdual_sub hgt' s
            have hsl : slope (u, w) < s := by nlinarith
            have hkey : key (seq (idx hgt')) < key (seq t) := by
              rw [hidx_spec hgt']
              change toLex (slope (u, w), _) < toLex (slope (seq t), _)
              rw [Prod.Lex.lt_iff]
              exact Or.inl hsl
            exact (hseq_mono (idx hgt') t).mpr hkey
        have hdir_rev : ∀ w : Fin n, w ≠ u → w ≠ v → dual u s < dual w s → before t.castSucc u w := by
          intro w hwu _ hgt
          rcases lt_or_gt_of_ne hwu with hlt' | hgt'
          · rw [hbefore_gt t.castSucc hlt']
            have hpw : 0 < (r w).2 - (r u).2 := sub_pos.mpr (hy w u hlt')
            have hsub := hdual_sub hlt' s
            have hsl : slope (w, u) < s := by nlinarith
            have hkey : key (seq (idx hlt')) < key (seq t) := by
              rw [hidx_spec hlt']
              change toLex (slope (w, u), _) < toLex (slope (seq t), _)
              rw [Prod.Lex.lt_iff]
              exact Or.inl hsl
            exact (hseq_mono (idx hlt') t).mpr hkey
          · rw [hbefore_lt t.castSucc hgt']
            have hpw : 0 < (r u).2 - (r w).2 := sub_pos.mpr (hy u w hgt')
            have hsub := hdual_sub hgt' s
            have hsl : s < slope (u, w) := by nlinarith
            have hkey : key (seq t) < key (seq (idx hgt')) := by
              rw [hidx_spec hgt']
              change toLex (slope (seq t), _) < toLex (slope (u, w), _)
              rw [Prod.Lex.lt_iff]
              exact Or.inl hsl
            exact le_of_lt ((hseq_mono t (idx hgt')).mpr hkey)
        constructor
        · intro hbef
          rcases lt_or_gt_of_ne hne_dual with h | h
          · exact h
          · exact (hbefore_asymm t.castSucc z u hbef (hdir_rev z hzu hzv h)).elim
        · intro hlt
          exact hdir z hzu hzv hlt
  refine ⟨S, rfl, ?_⟩
  have hterm : ∀ t : Fin N,
      S.col t * (n - 2 - S.col t) = leftCount r (seq t).1 (seq t).2 * leftCount r (seq t).2 (seq t).1 := by
    intro t
    change col t * (n - 2 - col t) = _
    rw [hcol_eq_left t]
    have hsum := leftCount_add_right r hgp (ne_of_lt (hseq_lt t))
    have hsub : n - 2 - leftCount r (seq t).2 (seq t).1 = leftCount r (seq t).1 (seq t).2 := by omega
    rw [hsub, mul_comm]
  simp_rw [hterm]
  have hsum_pairs : ∑ t : Fin N,
      leftCount r (seq t).1 (seq t).2 * leftCount r (seq t).2 (seq t).1 =
      ∑ e ∈ pairs, leftCount r e.1 e.2 * leftCount r e.2 e.1 := by
    refine Finset.sum_bij (fun t _ => seq t) ?_ ?_ ?_ ?_
    · intro t _; exact hseq_mem t
    · intro t1 _ t2 _ h; exact hseq_inj h
    · intro e he
      simp only [pairs, mem_filter, mem_univ, true_and] at he
      exact ⟨idx he, mem_univ _, hidx_spec he⟩
    · intro _ _; rfl
  rw [hsum_pairs]
  have hpairs_eq : pairs = (univ : Finset (Fin n)).biUnion (fun u =>
      (univ.filter (fun v : Fin n => u < v)).image (fun v => (u, v))) := by
    ext ⟨u, v⟩
    simp only [pairs, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, Prod.mk.injEq]
    constructor
    · intro huv; exact ⟨u, v, huv, rfl, rfl⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
  rw [hpairs_eq, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_image (fun v1 _ v2 _ h => congrArg Prod.snd h)]
  · intro u1 _ u2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1
    obtain ⟨_, _, h⟩ := mem_image.mp h2
    exact hne (congrArg Prod.fst h).symm


/-! ## Section 4: Summation by parts and the Harary–Hill bound -/

/-- The Harary–Hill lower bound `Z(n)` on the rectilinear crossing number of `K_n`. -/
@[expose] public def hill (n : ℕ) : ℕ :=
  (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) / 4

private theorem sum_k1_k2 (m : ℕ) :
    3 * ∑ k ∈ range m, ((k : ℤ) + 1) * ((k : ℤ) + 2) =
      (m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sum_k_k1_k2 (m : ℕ) :
    4 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2) =
      ((m : ℤ) - 1) * (m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem choose_two_int (k : ℕ) :
    2 * ((k + 2).choose 2 : ℤ) = ((k : ℤ) + 2) * ((k : ℤ) + 1) := by
  have h : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 2
    have hfac : Nat.factorial 2 = 2 := by decide
    rw [hfac] at hdesc
    have hd : (k + 2).descFactorial 2 = (k + 2) * (k + 1) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    linarith
  exact_mod_cast h

private theorem choose_two_int_n (n : ℕ) (hn : 1 ≤ n) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    have h : 2 * (n + 1).choose 2 = (n + 1) * n := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 2
      have hfac : Nat.factorial 2 = 2 := by decide
      rw [hfac] at hdesc
      have hd : (n + 1).descFactorial 2 = (n + 1) * n := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
      linarith
    have h' : (2 : ℤ) * ((n + 1).choose 2 : ℤ) = ((n + 1 : ℕ) : ℤ) * (n : ℤ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith

private theorem choose_four_int_n (n : ℕ) (hn : 3 ≤ n) :
    24 * (n.choose 4 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  have h : 24 * (r + 3).choose 4 = (r + 3) * (r + 2) * (r + 1) * r := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (r + 3) 4
    have hfac : Nat.factorial 4 = 24 := by decide
    rw [hfac] at hdesc
    have hd : (r + 3).descFactorial 4 = (r + 3) * (r + 2) * (r + 1) * r := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    linarith
  have h' : (24 : ℤ) * ((r + 3).choose 4 : ℤ) =
      ((r + 3 : ℕ) : ℤ) * ((r + 2 : ℕ) : ℤ) * ((r + 1 : ℕ) : ℤ) * (r : ℤ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

private theorem hill_closed_form (n : ℕ) (hn : 3 ≤ n) :
    let m := (n - 2) / 2
    3 * (n.choose 4 : ℤ) - ((m * (n - 2 - m) : ℕ) : ℤ) * (n.choose 2 : ℤ) +
      ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) * (3 * ((k + 2).choose 2 : ℤ))) =
      (hill n : ℤ) := by
  intro m
  have hsum_id : 8 * ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) * (3 * ((k + 2).choose 2 : ℤ))) =
      12 * ((n : ℤ) - 3) * (∑ k ∈ range m, ((k : ℤ) + 1) * ((k : ℤ) + 2)) -
      24 * (∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2)) := by
    have h1 : ∀ k ∈ range m,
        8 * ((((n - 2 * k - 3 : ℕ) : ℤ)) * (3 * ((k + 2).choose 2 : ℤ))) =
        12 * ((n : ℤ) - 3) * (((k : ℤ) + 1) * ((k : ℤ) + 2)) -
        24 * ((k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2)) := by
      intro k hk
      have hkm : k < m := mem_range.mp hk
      have hle : 2 * k + 3 ≤ n := by omega
      have hsub : ((n - 2 * k - 3 : ℕ) : ℤ) = (n : ℤ) - 2 * (k : ℤ) - 3 := by omega
      have hch := choose_two_int k
      rw [hsub]
      nlinarith
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl h1
  have h4 := choose_four_int_n n hn
  have h2 := choose_two_int_n n (by omega)
  have hs1 := sum_k1_k2 m
  have hs2 := sum_k_k1_k2 m
  -- Multiply by 24 and split by parity of `n`
  suffices 24 * (3 * (n.choose 4 : ℤ) - ((m * (n - 2 - m) : ℕ) : ℤ) * (n.choose 2 : ℤ) +
      ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) * (3 * ((k + 2).choose 2 : ℤ)))) =
      24 * (hill n : ℤ) by linarith
  have h24_lhs : 24 * (3 * (n.choose 4 : ℤ) - ((m * (n - 2 - m) : ℕ) : ℤ) * (n.choose 2 : ℤ) +
      ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) * (3 * ((k + 2).choose 2 : ℤ)))) =
      3 * ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3)) -
      12 * ((m * (n - 2 - m) : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) +
      12 * ((n : ℤ) - 3) * ((m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2)) -
      18 * (((m : ℤ) - 1) * (m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2)) := by
    calc 24 * (3 * (n.choose 4 : ℤ) - ((m * (n - 2 - m) : ℕ) : ℤ) * (n.choose 2 : ℤ) +
            ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) * (3 * ((k + 2).choose 2 : ℤ))))
        = 3 * (24 * (n.choose 4 : ℤ)) - 12 * ((m * (n - 2 - m) : ℕ) : ℤ) * (2 * (n.choose 2 : ℤ)) +
            3 * (8 * ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) * (3 * ((k + 2).choose 2 : ℤ)))) := by ring
      _ = 3 * ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3)) -
            12 * ((m * (n - 2 - m) : ℕ) : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) +
            12 * ((n : ℤ) - 3) * (3 * ∑ k ∈ range m, ((k : ℤ) + 1) * ((k : ℤ) + 2)) -
            18 * (4 * ∑ k ∈ range m, (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2)) := by
            rw [h4, h2, hsum_id]; ring
      _ = _ := by rw [hs1, hs2]
  rw [h24_lhs]
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hm_eq : m = r - 1 := by omega
    have hnm : n - 2 - m = m := by omega
    have hhill : 4 * hill n = (m + 1) * m * m * (m - 1) := by
      unfold hill
      have h1 : n / 2 = m + 1 := by omega
      have h2' : (n - 1) / 2 = m := by omega
      have h3 : (n - 2) / 2 = m := by omega
      have h4' : (n - 3) / 2 = m - 1 := by omega
      rw [h1, h2', h3, h4']
      have hdvd : 4 ∣ (m + 1) * m * m * (m - 1) := by
        rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨(m + 1) * q * q * (m - 1), by rw [hq]; ring⟩
        · have hm1 : m - 1 = 2 * q := by omega
          exact ⟨(q + 1) * m * m * q, by rw [hm1, hq]; ring⟩
      exact Nat.mul_div_cancel' hdvd
    have hm_ge : 1 ≤ m := by omega
    have hhill_z : 4 * (hill n : ℤ) = ((m : ℤ) + 1) * (m : ℤ) * (m : ℤ) * ((m : ℤ) - 1) := by
      have : (4 : ℤ) * (hill n : ℤ) = (((m + 1) * m * m * (m - 1) : ℕ) : ℤ) := by exact_mod_cast hhill
      rw [this]; push_cast [Nat.cast_sub hm_ge]; ring
    have hn_z : (n : ℤ) = 2 * (m : ℤ) + 2 := by omega
    rw [hnm, hn_z]
    push_cast
    linarith [hhill_z]
  · have hm_eq : m = r - 1 := by omega
    have hnm : n - 2 - m = m + 1 := by omega
    have hhill : 4 * hill n = (m + 1) * (m + 1) * m * m := by
      unfold hill
      have h1 : n / 2 = m + 1 := by omega
      have h2' : (n - 1) / 2 = m + 1 := by omega
      have h3 : (n - 2) / 2 = m := by omega
      have h4' : (n - 3) / 2 = m := by omega
      rw [h1, h2', h3, h4']
      have hdvd : 4 ∣ (m + 1) * (m + 1) * m * m := by
        rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨(m + 1) * (m + 1) * q * q, by rw [hq]; ring⟩
        · exact ⟨(q + 1) * (q + 1) * m * m, by rw [hq]; ring⟩
      exact Nat.mul_div_cancel' hdvd
    have hhill_z : 4 * (hill n : ℤ) = ((m : ℤ) + 1) * ((m : ℤ) + 1) * (m : ℤ) * (m : ℤ) := by
      have : (4 : ℤ) * (hill n : ℤ) = (((m + 1) * (m + 1) * m * m : ℕ) : ℤ) := by exact_mod_cast hhill
      rw [this]; push_cast; ring
    have hn_z : (n : ℤ) = 2 * (m : ℤ) + 3 := by omega
    rw [hnm, hn_z]
    push_cast
    linarith [hhill_z]

private theorem sum_weighted_bound {n : ℕ} (hn : 3 ≤ n) (S : HalfPeriod n) (hN : S.N = n.choose 2) :
    let m := (n - 2) / 2
    (∑ t : Fin S.N, ((S.col t * (n - 2 - S.col t) : ℕ) : ℤ)) +
      ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) * (3 * ((k + 2).choose 2 : ℤ))) ≤
      ((m * (n - 2 - m) : ℕ) : ℤ) * (n.choose 2 : ℤ) := by
  intro m
  let w : ℕ → ℕ := fun c => c * (n - 2 - c)
  have hsum_ch : ∑ c ∈ range (n - 1), S.ch c = S.N := by
    unfold HalfPeriod.ch
    rw [← Finset.card_biUnion]
    · have hunion : (range (n - 1)).biUnion (fun c => univ.filter (fun t : Fin S.N => S.col t = c)) = univ := by
        ext t
        simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and, iff_true]
        exact ⟨S.col t, by have := S.hcol t; omega, rfl⟩
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hsum_w : ∑ t : Fin S.N, (w (S.col t) : ℤ) =
      ∑ c ∈ range (n - 1), (S.ch c : ℤ) * (w c : ℤ) := by
    have hnat : ∑ t : Fin S.N, w (S.col t) = ∑ c ∈ range (n - 1), S.ch c * w c := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin S.N)))
        (t := range (n - 1)) (g := S.col) (f := fun t => w (S.col t))
        (fun t _ => mem_range.mpr (by have := S.hcol t; omega))
      rw [← h1]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2])]
      rw [Finset.sum_const, smul_eq_mul]
      rfl
    exact_mod_cast hnat
  have hwm_sub : (w m : ℤ) * (n.choose 2 : ℤ) - ∑ t : Fin S.N, (w (S.col t) : ℤ) =
      ∑ c ∈ range (n - 1), (S.ch c : ℤ) * ((w m : ℤ) - (w c : ℤ)) := by
    rw [hsum_w, ← hN, ← hsum_ch]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hpair : ∑ c ∈ range (n - 1), (S.ch c : ℤ) * ((w m : ℤ) - (w c : ℤ)) =
      ∑ c ∈ range m, ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) * ((w m : ℤ) - (w c : ℤ)) := by
    let f : ℕ → ℤ := fun c => (S.ch c : ℤ) * ((w m : ℤ) - (w c : ℤ))
    have hwm_sym : ∀ c, c ≤ n - 2 → w (n - 2 - c) = w c := by
      intro c hc
      have hsub : n - 2 - (n - 2 - c) = c := by omega
      dsimp only [w]
      rw [hsub, mul_comm]
    have hsplit : range (n - 1) = (range m ∪ Ico m (n - 1 - m)) ∪ Ico (n - 1 - m) (n - 1) := by
      ext c; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd1 : Disjoint (range m) (Ico m (n - 1 - m)) := by
      rw [Finset.disjoint_left]; intro c h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    have hd2 : Disjoint (range m ∪ Ico m (n - 1 - m)) (Ico (n - 1 - m) (n - 1)) := by
      rw [Finset.disjoint_left]; intro c h1 h2; simp only [mem_union, mem_range, mem_Ico] at h1 h2; omega
    have hmid : ∑ c ∈ Ico m (n - 1 - m), f c = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      simp only [mem_Ico] at hc
      have hwc : w c = w m := by
        dsimp only [w]
        by_cases hcm : c = m
        · rw [hcm]
        · have hcm' : c = n - 2 - m := by omega
          have hsub : n - 2 - (n - 2 - m) = m := by omega
          rw [hcm', hsub, mul_comm]
      simp [f, hwc]
    have hhi : ∑ c ∈ Ico (n - 1 - m) (n - 1), f c =
        ∑ c ∈ range m, (S.ch (n - 2 - c) : ℤ) * ((w m : ℤ) - (w c : ℤ)) := by
      refine Finset.sum_bij (fun c _ => n - 2 - c) ?_ ?_ ?_ ?_
      · intro c hc; simp only [mem_Ico, mem_range] at hc ⊢; omega
      · intro c1 hc1 c2 hc2 heq; simp only [mem_Ico] at hc1 hc2; omega
      · intro c hc
        simp only [mem_range] at hc
        exact ⟨n - 2 - c, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro c hc
        simp only [mem_Ico] at hc
        have h1 : n - 2 - (n - 2 - c) = c := by omega
        have h2 := hwm_sym c (by omega)
        dsimp only [f]
        rw [h1, h2]
    change ∑ c ∈ range (n - 1), f c = _
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, hmid, add_zero, hhi,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by dsimp only [f]; ring
  have htelesc : ∀ c ∈ range m,
      (w m : ℤ) - (w c : ℤ) = ∑ k ∈ Ico c m, ((n - 2 * k - 3 : ℕ) : ℤ) := by
    intro c hc
    have hcm : c < m := mem_range.mp hc
    have hstep : ∀ k ∈ Ico c m,
        ((n - 2 * k - 3 : ℕ) : ℤ) = (w (k + 1) : ℤ) - (w k : ℤ) := by
      intro k hk
      simp only [mem_Ico] at hk
      dsimp only [w]
      have h1 : k + 1 ≤ n - 2 := by omega
      have h2 : 2 * k + 3 ≤ n := by omega
      have hsub1 : ((n - 2 - (k + 1) : ℕ) : ℤ) = (n : ℤ) - 2 - (k : ℤ) - 1 := by omega
      have hsub2 : ((n - 2 - k : ℕ) : ℤ) = (n : ℤ) - 2 - (k : ℤ) := by omega
      have hsub3 : ((n - 2 * k - 3 : ℕ) : ℤ) = (n : ℤ) - 2 * (k : ℤ) - 3 := by omega
      push_cast
      rw [hsub1, hsub2, hsub3]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_Ico_eq_sum_range]
    have htel : ∀ d : ℕ, ∑ i ∈ range d, ((w (c + i + 1) : ℤ) - (w (c + i) : ℤ)) =
        (w (c + d) : ℤ) - (w c : ℤ) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ih]
        have : c + (d + 1) = c + d + 1 := by omega
        rw [this]; ring
    have hmc := htel (m - c)
    have heq : c + (m - c) = m := by omega
    rw [heq] at hmc
    rw [← hmc]
  have hswap : ∑ c ∈ range m, ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) * ((w m : ℤ) - (w c : ℤ)) =
      ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) *
        ∑ c ∈ range (k + 1), ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ))) := by
    rw [Finset.sum_congr rfl (fun c hc => by rw [htelesc c hc, Finset.mul_sum])]
    simp_rw [Finset.mul_sum]
    have hlhs : ∑ c ∈ range m, ∑ k ∈ Ico c m,
        ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) * ((n - 2 * k - 3 : ℕ) : ℤ) =
        ∑ c ∈ range m, ∑ k ∈ range m,
          if c ≤ k then ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) * ((n - 2 * k - 3 : ℕ) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [mem_Ico, mem_filter, mem_range]; omega
    have hrhs : ∑ k ∈ range m, ∑ c ∈ range (k + 1),
        ((n - 2 * k - 3 : ℕ) : ℤ) * ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) =
        ∑ k ∈ range m, ∑ c ∈ range m,
          if c ≤ k then ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) * ((n - 2 * k - 3 : ℕ) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := mem_range.mp hk
      rw [← Finset.sum_filter]
      have hfilt : (range m).filter (fun c => c ≤ k) = range (k + 1) := by
        ext c; simp only [mem_filter, mem_range]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hlhs, hrhs, Finset.sum_comm]
  have hge : ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) * (3 * ((k + 2).choose 2 : ℤ))) ≤
      ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) *
        ∑ c ∈ range (k + 1), ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ))) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkm : k < m := mem_range.mp hk
    have hke : 3 * (k + 2).choose 2 ≤ ∑ c ∈ range (k + 1), (S.ch c + S.ch (n - 2 - c)) :=
      HalfPeriod.k_edge_bound n S k (by omega)
    have hke_z : (3 * ((k + 2).choose 2 : ℤ)) ≤
        ∑ c ∈ range (k + 1), ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) := by
      exact_mod_cast hke
    exact mul_le_mul_of_nonneg_left hke_z (Nat.cast_nonneg _)
  linarith


/-- General summation-by-parts bound: given any lower bound `E : ℕ → ℕ` on the number of
`(≤ k)`-edges `∑ c ∈ range (k + 1), (S.ch c + S.ch (n - 2 - c))` for `k < (n - 2) / 2`,
bounds the weighted sum `∑ t, S.col t * (n - 2 - S.col t)`. -/
public theorem sum_weighted_bound_gen {n : ℕ} (hn : 3 ≤ n) (S : HalfPeriod n)
    (hN : S.N = n.choose 2) (E : ℕ → ℕ)
    (hE : ∀ k, k < (n - 2) / 2 → E k ≤ ∑ c ∈ range (k + 1), (S.ch c + S.ch (n - 2 - c))) :
    let m := (n - 2) / 2
    (∑ t : Fin S.N, ((S.col t * (n - 2 - S.col t) : ℕ) : ℤ)) +
      ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) * (E k : ℤ)) ≤
      ((m * (n - 2 - m) : ℕ) : ℤ) * (n.choose 2 : ℤ) := by
  intro m
  let w : ℕ → ℕ := fun c => c * (n - 2 - c)
  have hsum_ch : ∑ c ∈ range (n - 1), S.ch c = S.N := by
    unfold HalfPeriod.ch
    rw [← Finset.card_biUnion]
    · have hunion : (range (n - 1)).biUnion (fun c => univ.filter (fun t : Fin S.N => S.col t = c)) = univ := by
        ext t
        simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and, iff_true]
        exact ⟨S.col t, by have := S.hcol t; omega, rfl⟩
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hsum_w : ∑ t : Fin S.N, (w (S.col t) : ℤ) =
      ∑ c ∈ range (n - 1), (S.ch c : ℤ) * (w c : ℤ) := by
    have hnat : ∑ t : Fin S.N, w (S.col t) = ∑ c ∈ range (n - 1), S.ch c * w c := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin S.N)))
        (t := range (n - 1)) (g := S.col) (f := fun t => w (S.col t))
        (fun t _ => mem_range.mpr (by have := S.hcol t; omega))
      rw [← h1]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2])]
      rw [Finset.sum_const, smul_eq_mul]
      rfl
    exact_mod_cast hnat
  have hwm_sub : (w m : ℤ) * (n.choose 2 : ℤ) - ∑ t : Fin S.N, (w (S.col t) : ℤ) =
      ∑ c ∈ range (n - 1), (S.ch c : ℤ) * ((w m : ℤ) - (w c : ℤ)) := by
    rw [hsum_w, ← hN, ← hsum_ch]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hpair : ∑ c ∈ range (n - 1), (S.ch c : ℤ) * ((w m : ℤ) - (w c : ℤ)) =
      ∑ c ∈ range m, ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) * ((w m : ℤ) - (w c : ℤ)) := by
    let f : ℕ → ℤ := fun c => (S.ch c : ℤ) * ((w m : ℤ) - (w c : ℤ))
    have hwm_sym : ∀ c, c ≤ n - 2 → w (n - 2 - c) = w c := by
      intro c hc
      have hsub : n - 2 - (n - 2 - c) = c := by omega
      dsimp only [w]
      rw [hsub, mul_comm]
    have hsplit : range (n - 1) = (range m ∪ Ico m (n - 1 - m)) ∪ Ico (n - 1 - m) (n - 1) := by
      ext c; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd1 : Disjoint (range m) (Ico m (n - 1 - m)) := by
      rw [Finset.disjoint_left]; intro c h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
    have hd2 : Disjoint (range m ∪ Ico m (n - 1 - m)) (Ico (n - 1 - m) (n - 1)) := by
      rw [Finset.disjoint_left]; intro c h1 h2; simp only [mem_union, mem_range, mem_Ico] at h1 h2; omega
    have hmid : ∑ c ∈ Ico m (n - 1 - m), f c = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      simp only [mem_Ico] at hc
      have hwc : w c = w m := by
        dsimp only [w]
        by_cases hcm : c = m
        · rw [hcm]
        · have hcm' : c = n - 2 - m := by omega
          have hsub : n - 2 - (n - 2 - m) = m := by omega
          rw [hcm', hsub, mul_comm]
      simp [f, hwc]
    have hhi : ∑ c ∈ Ico (n - 1 - m) (n - 1), f c =
        ∑ c ∈ range m, (S.ch (n - 2 - c) : ℤ) * ((w m : ℤ) - (w c : ℤ)) := by
      refine Finset.sum_bij (fun c _ => n - 2 - c) ?_ ?_ ?_ ?_
      · intro c hc; simp only [mem_Ico, mem_range] at hc ⊢; omega
      · intro c1 hc1 c2 hc2 heq; simp only [mem_Ico] at hc1 hc2; omega
      · intro c hc
        simp only [mem_range] at hc
        exact ⟨n - 2 - c, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro c hc
        simp only [mem_Ico] at hc
        have h1 : n - 2 - (n - 2 - c) = c := by omega
        have h2 := hwm_sym c (by omega)
        dsimp only [f]
        rw [h1, h2]
    change ∑ c ∈ range (n - 1), f c = _
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, hmid, add_zero, hhi,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by dsimp only [f]; ring
  have htelesc : ∀ c ∈ range m,
      (w m : ℤ) - (w c : ℤ) = ∑ k ∈ Ico c m, ((n - 2 * k - 3 : ℕ) : ℤ) := by
    intro c hc
    have hcm : c < m := mem_range.mp hc
    have hstep : ∀ k ∈ Ico c m,
        ((n - 2 * k - 3 : ℕ) : ℤ) = (w (k + 1) : ℤ) - (w k : ℤ) := by
      intro k hk
      simp only [mem_Ico] at hk
      dsimp only [w]
      have h1 : k + 1 ≤ n - 2 := by omega
      have h2 : 2 * k + 3 ≤ n := by omega
      have hsub1 : ((n - 2 - (k + 1) : ℕ) : ℤ) = (n : ℤ) - 2 - (k : ℤ) - 1 := by omega
      have hsub2 : ((n - 2 - k : ℕ) : ℤ) = (n : ℤ) - 2 - (k : ℤ) := by omega
      have hsub3 : ((n - 2 * k - 3 : ℕ) : ℤ) = (n : ℤ) - 2 * (k : ℤ) - 3 := by omega
      push_cast
      rw [hsub1, hsub2, hsub3]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_Ico_eq_sum_range]
    have htel : ∀ d : ℕ, ∑ i ∈ range d, ((w (c + i + 1) : ℤ) - (w (c + i) : ℤ)) =
        (w (c + d) : ℤ) - (w c : ℤ) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ih]
        have : c + (d + 1) = c + d + 1 := by omega
        rw [this]; ring
    have hmc := htel (m - c)
    have heq : c + (m - c) = m := by omega
    rw [heq] at hmc
    rw [← hmc]
  have hswap : ∑ c ∈ range m, ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) * ((w m : ℤ) - (w c : ℤ)) =
      ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) *
        ∑ c ∈ range (k + 1), ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ))) := by
    rw [Finset.sum_congr rfl (fun c hc => by rw [htelesc c hc, Finset.mul_sum])]
    simp_rw [Finset.mul_sum]
    have hlhs : ∑ c ∈ range m, ∑ k ∈ Ico c m,
        ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) * ((n - 2 * k - 3 : ℕ) : ℤ) =
        ∑ c ∈ range m, ∑ k ∈ range m,
          if c ≤ k then ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) * ((n - 2 * k - 3 : ℕ) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [mem_Ico, mem_filter, mem_range]; omega
    have hrhs : ∑ k ∈ range m, ∑ c ∈ range (k + 1),
        ((n - 2 * k - 3 : ℕ) : ℤ) * ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) =
        ∑ k ∈ range m, ∑ c ∈ range m,
          if c ≤ k then ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) * ((n - 2 * k - 3 : ℕ) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := mem_range.mp hk
      rw [← Finset.sum_filter]
      have hfilt : (range m).filter (fun c => c ≤ k) = range (k + 1) := by
        ext c; simp only [mem_filter, mem_range]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hlhs, hrhs, Finset.sum_comm]
  have hge : ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) * (E k : ℤ)) ≤
      ∑ k ∈ range m, (((n - 2 * k - 3 : ℕ) : ℤ) *
        ∑ c ∈ range (k + 1), ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ))) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkm : k < m := mem_range.mp hk
    have hke : E k ≤ ∑ c ∈ range (k + 1), (S.ch c + S.ch (n - 2 - c)) := hE k hkm
    have hke_z : (E k : ℤ) ≤ ∑ c ∈ range (k + 1), ((S.ch c : ℤ) + (S.ch (n - 2 - c) : ℤ)) := by
      exact_mod_cast hke
    exact mul_le_mul_of_nonneg_left hke_z (Nat.cast_nonneg _)
  linarith

/-- The Harary–Hill lower bound holds for every `n`: `hill n ≤ crossings p` for all
point sets `p : Fin n → ℝ × ℝ` in general position. -/
public theorem lower_hill (n : ℕ) : RectilinearCrossing.LowerBound n (hill n) := by
  intro p hp
  by_cases hn : n < 5
  · have h0 : hill n = 0 := by
      unfold hill
      interval_cases n <;> decide
    rw [h0]
    exact Nat.zero_le _
  · push Not at hn
    obtain ⟨r, hy, hgp, hsep_eq⟩ := exists_sorted_config p hp
    obtain ⟨S, hN, hcol_sum⟩ := halfPeriod_of_sorted r hy hgp
    have hcr := crossings_add_sep_ge p hp
    rw [← hsep_eq, ← hcol_sum] at hcr
    have hcr_z : 3 * (n.choose 4 : ℤ) ≤ (crossings p : ℤ) +
        ∑ t : Fin S.N, ((S.col t * (n - 2 - S.col t) : ℕ) : ℤ) := by
      exact_mod_cast hcr
    have hwb := sum_weighted_bound (by omega) S hN
    have hcf := hill_closed_form n (by omega)
    have hres_z : (hill n : ℤ) ≤ (crossings p : ℤ) := by linarith
    exact_mod_cast hres_z

end LeapsInBounds.Proofs.RectilinearCrossingKEdge
