module

public import LeapsInBounds.Statements.BinaryCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# The triply shortened binary Hamming bound

A formalization of Best and Brouwer, *The triply shortened binary Hamming code
is optimal*, Theorem 8, for the 12-cube. Add to each radius-one neighborhood
the antipode of its center. The Walsh characters diagonalize this operator.
All eigenvalues have magnitude at least two, and the constant eigenvalue is
fourteen. Disjoint radius-one neighborhoods and distinct antipodes bound the
same squared norm from above. Puncturing transfers the result to length 13,
and partitioning by the first bit gives the length-14 corollary.

Source: https://ir.cwi.nl/pub/6915/6915D.pdf
-/

public section

namespace LeapsInBounds.Proofs.BinaryCodeShortenedHamming

open Finset
open LeapsInBounds.BinaryCode

def sign (b : Fin 2) : ℤ := if b = 0 then 1 else -1

def character {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Fin 2) : ℤ :=
  ∏ i ∈ s, sign (x i)

theorem orthogonal {n : ℕ} (x y : Fin n → Fin 2) :
    ∑ s : Finset (Fin n), character s x * character s y =
      if x = y then (2 : ℤ)^n else 0 := by
  classical
  -- Expanding the product pairs subsets that differ by the chosen bit.
  -- At a coordinate where the words disagree their two signs cancel.
  have factor := Finset.prod_one_add (f := fun i => sign (x i) * sign (y i)) univ
  simp only [powerset_univ, prod_mul_distrib] at factor
  unfold character
  rw [← factor]
  by_cases h : x = y
  · subst y
    have diag (b : Fin 2) : 1 + sign b * sign b = 2 := by fin_cases b <;> decide
    simp [diag]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! contra
      exact h (funext contra)
    have off (a b : Fin 2) (hab : a ≠ b) : 1 + sign a * sign b = 0 := by
      fin_cases a <;> fin_cases b <;> first | contradiction | decide
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (mem_univ i) (off _ _ hi)

def transform {n : ℕ} (f : (Fin n → Fin 2) → ℤ) (s : Finset (Fin n)) : ℤ :=
  ∑ x, f x * character s x

theorem parseval {n : ℕ} (f : (Fin n → Fin 2) → ℤ) :
    ∑ s, (transform f s)^2 = (2 : ℤ)^n * ∑ x, (f x)^2 := by
  classical
  calc
    _ = ∑ s, ∑ x, ∑ y, f x * f y * (character s x * character s y) := by
      simp only [transform, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring
    _ = ∑ x, ∑ y, f x * f y * (∑ s, character s x * character s y) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [orthogonal, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro x _
      ring

def oppositeBit (b : Fin 2) : Fin 2 := 1 - b

def flipAt {n : ℕ} (x : Fin n → Fin 2) (i j : Fin n) : Fin 2 :=
  if j = i then oppositeBit (x j) else x j

def antipode {n : ℕ} (x : Fin n → Fin 2) (j : Fin n) : Fin 2 := oppositeBit (x j)

theorem sign_opposite (b : Fin 2) : sign (oppositeBit b) = -sign b := by
  fin_cases b <;> decide

theorem character_flip {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Fin 2) (i : Fin n) :
    character s (flipAt x i) = (if i ∈ s then -1 else 1) * character s x := by
  have h (j : Fin n) :
      sign (flipAt x i j) = (if j = i then -1 else 1) * sign (x j) := by
    by_cases hj : j = i <;> simp [flipAt, hj, sign_opposite]
  simp only [character, h, prod_mul_distrib]
  rw [prod_ite_eq' s i (fun _ => (-1 : ℤ))]

theorem sum_character_flips {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Fin 2) :
    ∑ i, character s (flipAt x i) = ((n : ℤ) - 2 * s.card) * character s x := by
  simp only [character_flip, ← Finset.sum_mul]
  have h (i : Fin n) : (if i ∈ s then -1 else 1 : ℤ) =
      1 - (if i ∈ s then 2 else 0) := by split <;> decide
  simp [h, Finset.sum_sub_distrib, mul_comm]

theorem character_antipode {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Fin 2) :
    character s (antipode x) = (-1 : ℤ)^s.card * character s x := by
  simp only [character, antipode, sign_opposite, ← neg_one_mul (sign _),
    prod_mul_distrib, prod_const]

def eigenvalue (n k : ℕ) : ℤ := 1 + n - 2 * k + (-1 : ℤ)^k

theorem character_neighborhood {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Fin 2) :
    character s x + (∑ i, character s (flipAt x i)) + character s (antipode x) =
      eigenvalue n s.card * character s x := by
  rw [sum_character_flips, character_antipode]
  unfold eigenvalue
  ring

theorem eigenvalue_twelve_sq (k : ℕ) : 4 ≤ (eigenvalue 12 k)^2 := by
  have h : eigenvalue 12 k ≤ -2 ∨ 2 ≤ eigenvalue 12 k := by
    rcases Nat.even_or_odd' k with ⟨j, h | h⟩ <;> subst k <;>
      simp [eigenvalue, pow_add, pow_mul] <;> omega
  rcases h with h | h <;> nlinarith

abbrev Word (n : ℕ) := Fin n → Fin 2

def near {n : ℕ} (x : Word n) : Option (Fin n) → Word n
  | none => x
  | some i => flipAt x i

def move {n : ℕ} (t : Option (Option (Fin n))) (x : Word n) : Word n :=
  t.elim (antipode x) (near x)

theorem move_twice {n : ℕ} (t : Option (Option (Fin n))) :
    Function.Involutive (move t : Word n → Word n) := by
  have hop (a : Fin 2) : oppositeBit (oppositeBit a) = a := by fin_cases a <;> decide
  intro x
  funext j
  rcases t with _ | (_ | i)
  · exact hop (x j)
  · rfl
  · by_cases h : j = i <;> simp [move, near, flipAt, h, hop]

def total {n : ℕ} (f : Word n → ℤ) (x : Word n) : ℤ := ∑ t, f (move t x)

theorem total_transform {n : ℕ} (f : Word n → ℤ) (s : Finset (Fin n)) :
    transform (total f) s = eigenvalue n s.card * transform f s := by
  classical
  unfold transform total
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ t, ∑ x, f x * character s (move t x) := by
      apply sum_congr rfl
      intro t _
      exact Fintype.sum_bijective _ (move_twice t).bijective _ _
        (fun x => by rw [move_twice t x])
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      have h := character_neighborhood s x
      simp [Fintype.sum_option, move, near]
      linarith only [congrArg (fun z : ℤ => f x * z) h]

def indicator {n : ℕ} (C : Finset (Word n)) (x : Word n) : ℤ := if x ∈ C then 1 else 0

theorem sum_indicator {n : ℕ} (C : Finset (Word n)) : ∑ x, indicator C x = C.card := by
  classical simp [indicator]

theorem near_inj {n : ℕ} (x : Word n) : Function.Injective (near x) := by
  have hn (a : Fin 2) : a ≠ oppositeBit a := by fin_cases a <;> decide
  intro i j h
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · exact False.elim (hn (x j) (by simpa [near, flipAt] using congrFun h j))
  · exact False.elim (hn (x i) (by simpa [near, flipAt] using (congrFun h i).symm))
  · by_contra hij
    have hne : i ≠ j := fun e => hij (congrArg some e)
    exact hn (x i) (by simpa [near, flipAt, hne] using (congrFun h i).symm)

theorem near_dist {n : ℕ} (x : Word n) (i : Option (Fin n)) : hammingDist (near x i) x ≤ 1 := by
  cases i with
  | none => simp [near]
  | some i =>
    apply (card_le_card (t := {i}) ?_).trans (card_singleton i).le
    intro j hj
    by_contra hn
    exact (mem_filter.mp hj).2 (by simp [near, flipAt, show j ≠ i by simpa using hn])

theorem near_count_le_one {n : ℕ} (C : Finset (Word n)) (hC : IsCode 3 C) (x : Word n) :
    (∑ e, indicator C (near x e)) ≤ 1 := by
  classical
  have h : (univ.filter (fun e => near x e ∈ C)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    apply near_inj x
    by_contra hab
    have sep := hC _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 hab
    have tri := hammingDist_triangle_right (near x a) (near x b) x
    have h₁ := near_dist x a
    have h₂ := near_dist x b
    omega
  simpa [indicator, sum_boole] using (show (((univ.filter (fun e => near x e ∈ C)).card : ℕ) : ℤ) ≤ 1 by exact_mod_cast h)

/-- At each word the ordinary ball contributes at most one, as does the
antipodal part. Their squared sum is bounded by the first plus three times
the second. Summing gives sixteen times the number of centers. -/
theorem packing_energy (C : Finset (Word 12)) (hC : IsCode 3 C) :
    ∑ x, (total (indicator C) x)^2 ≤ 16 * (C.card : ℤ) := by
  classical
  let f := indicator C
  let b (x : Word 12) := ∑ e, f (near x e)
  have hsum (t : Option (Option (Fin 12))) :
      ∑ x, f (move t x) = C.card := (move_twice t).bijective.sum_comp f |>.trans (sum_indicator C)
  have hball : ∑ x, b x = 13 * (C.card : ℤ) := by
    change (∑ x, ∑ e, f (near x e)) = _
    rw [Finset.sum_comm]
    have hne (e : Option (Fin 12)) : ∑ x, f (near x e) = C.card := hsum (some e)
    simp [hne]
  have hanti : ∑ x, f (antipode x) = C.card := hsum none
  calc
    _ ≤ ∑ x, (b x + 3 * f (antipode x)) := by
      apply sum_le_sum
      intro x _
      have hb : b x ≤ 1 := near_count_le_one C hC x
      have hb' : 0 ≤ b x := sum_nonneg (fun e _ => by simp [f, indicator]; split <;> decide)
      have hsumx : total f x = f (antipode x) + b x := by simp [total, Fintype.sum_option, move, b]
      change (total f x)^2 ≤ _
      rw [hsumx]
      have hf : f (antipode x) = 0 ∨ f (antipode x) = 1 := by
        by_cases h : antipode x ∈ C <;> simp [f, indicator, h]
      have hb'' : b x = 0 ∨ b x = 1 := by omega
      rcases hb'' with h | h <;> rcases hf with v | v <;> rw [h, v] <;> decide
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hball, hanti]; ring

/-- The extra contribution of the constant character is (14² − 2²) times
the squared cardinality. Combined with the overlap count this gives 256. -/
theorem punctured_upper (C : Finset (Word 12)) (hC : IsCode 3 C) : C.card ≤ 256 := by
  classical
  let f := indicator C
  have hmass : ∑ x, (f x)^2 = (C.card : ℤ) := by
    convert sum_indicator C using 1
    apply sum_congr rfl
    intro x _
    simp [f, indicator]
  have hempty : transform f ∅ = C.card := by simpa [transform, character, f] using sum_indicator C
  have hpoint (s : Finset (Fin 12)) :
      4 * (transform f s)^2 + (if s = ∅ then 192 * (C.card : ℤ)^2 else 0)
        ≤ (transform (total f) s)^2 := by
    rw [total_transform, mul_pow]
    by_cases h : s = ∅
    · subst s; simp [eigenvalue, hempty]; ring_nf; omega
    · simp [h]; exact mul_le_mul_of_nonneg_right (eigenvalue_twelve_sq _) (sq_nonneg _)
  have h := Finset.sum_le_sum (s := univ) (fun s _ => hpoint s)
  rw [sum_add_distrib, ← mul_sum, parseval, hmass, parseval] at h
  simp only [Finset.sum_ite_eq', mem_univ, ite_true] at h
  have hpack := packing_energy C hC
  change ∑ x, (total f x)^2 ≤ _ at hpack
  norm_num at h
  have bound : (C.card : ℤ) ≤ 256 := by nlinarith
  exact_mod_cast bound

/-- Puncturing preserves the number of words and leaves minimum distance three. -/
theorem upper_13 : UpperBound 13 4 256 := by
  intro C hC
  have dist (x y : Word 13) :
      hammingDist x y ≤ hammingDist (Fin.tail x) (Fin.tail y) + 1 := by
    conv_lhs => rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y]
    unfold hammingDist
    rw [Fin.card_filter_univ_succ']
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs <;> omega
  have sep (x) (hx : x ∈ C) (y) (hy : y ∈ C) (h : x ≠ y) :
      3 ≤ hammingDist (Fin.tail x) (Fin.tail y) := by
    have := dist x y
    have := hC x hx y hy h
    omega
  have inj : Set.InjOn Fin.tail (↑C : Set (Word 13)) := by
    intro x hx y hy he
    by_contra hn
    have d := sep x hx y hy hn
    simp [he] at d
  rw [← card_image_of_injOn inj]
  apply punctured_upper
  intro u hu v hv h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  exact sep x hx y hy (fun e => h (congrArg Fin.tail e))

/-- Splitting on the initial bit leaves two length-thirteen codes. -/
theorem upper_14 : UpperBound 14 4 512 := by
  intro C hC
  let tails (b : Fin 2) := univ.filter (fun t : Word 13 => Fin.cons b t ∈ C)
  have cap (b : Fin 2) : (tails b).card ≤ 256 := by
    apply upper_13
    intro x hx y hy hxy
    have d := hC _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
      (fun he => hxy (Fin.cons_inj.mp he).2)
    simpa [hammingDist, Fin.card_filter_univ_succ'] using d
  have covers : C ⊆ (univ : Finset (Fin 2)).biUnion (fun b => (tails b).image (Fin.cons b)) := by
    intro x hx
    refine mem_biUnion.mpr ⟨x 0, mem_univ _, mem_image.mpr ⟨Fin.tail x, ?_, Fin.cons_self_tail x⟩⟩
    exact mem_filter.mpr ⟨mem_univ _, (Fin.cons_self_tail x).symm ▸ hx⟩
  calc
    C.card ≤ _ := (card_le_card covers).trans (card_biUnion_le ..)
    _ ≤ ∑ b : Fin 2, (tails b).card := sum_le_sum (fun _ _ => card_image_le)
    _ ≤ 512 := by rw [Fin.sum_univ_two]; exact add_le_add (cap 0) (cap 1)

end LeapsInBounds.Proofs.BinaryCodeShortenedHamming
