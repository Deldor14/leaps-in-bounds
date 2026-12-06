module

public import LeapsInBounds.Statements.BinaryCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! The distance-distribution argument of Best, Brouwer, MacWilliams,
Odlyzko and Sloane, Theorem 6, expressed as a sum of squares. A set of
21 words would give ten sign columns: a constant column, an overall parity
column and the eight punctured coordinates. Counting the squared inner
products by rows and by columns gives incompatible bounds. -/

namespace LeapsInBounds.Proofs.BinaryCodeNineFour

open Finset

private abbrev Word := Fin 9 → Fin 2
private def dist (x y : Word) := hammingDist (Fin.tail x) (Fin.tail y)
private def bit (a : Fin 2) : ℤ := if a = 0 then 1 else -1
private def coord (x : Word) (i : Fin 8) := bit (x i.succ)
private def parity (x : Word) := ∏ i, coord x i
private def v (x : Word) : Fin 10 → ℤ := Fin.cons 1 (Fin.cons (parity x) (coord x))
private def dot (x y : Word) := ∑ i, v x i * v y i

private theorem bit_mul (a b : Fin 2) :
    bit a * bit b = if a ≠ b then -1 else 1 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem sign_sum {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ S, if p i then (-1 : ℤ) else 1) = S.card - 2 * ((S.filter p).card : ℤ) := by
  calc
    _ = ∑ i ∈ S, (1 - 2 * (if p i then 1 else 0) : ℤ) := by
      apply sum_congr rfl
      intro i _
      split_ifs <;> norm_num
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_one]

private theorem parity_mul (x y : Word) : parity x * parity y = (-1 : ℤ) ^ dist x y := by
  unfold parity
  rw [← prod_mul_distrib]
  simp only [coord, bit_mul]
  rw [prod_ite]
  simp [dist, hammingDist, Fin.tail]
  rfl

private theorem dot_value (x y : Word) :
    dot x y = 9 - 2 * (dist x y : ℤ) + (-1 : ℤ) ^ dist x y := by
  unfold dot v
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, parity_mul, coord, bit_mul, sign_sum,
    card_univ, Fintype.card_fin]
  unfold dist hammingDist Fin.tail
  push_cast
  ring

private theorem dist_min {x y : Word} (h : 4 ≤ hammingDist x y) : 3 ≤ dist x y := by
  unfold hammingDist at h
  rw [Fin.card_filter_univ_succ'] at h
  unfold dist hammingDist Fin.tail
  split_ifs at h <;> omega

/-- At each binary coordinate, at most two of the three pairs disagree. -/
private theorem perimeter (x y z : Word) : dist x y + dist x z + dist y z ≤ 16 := by
  unfold dist hammingDist
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    _ ≤ ∑ _ : Fin 8, 2 := by
      apply sum_le_sum
      intro i _
      generalize Fin.tail x i = a
      generalize Fin.tail y i = b
      generalize Fin.tail z i = c
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    _ = _ := by decide

private theorem far_count (C : Finset Word) (hC : BinaryCode.IsCode 4 C) (x : Word) :
    (C.filter (fun y => 7 ≤ dist x y)).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hyC, dy⟩ := mem_filter.mp hy
  obtain ⟨hzC, dz⟩ := mem_filter.mp hz
  by_contra hn
  have := dist_min (hC y hyC z hzC hn)
  have := perimeter x y z
  omega

/-- The diagonal contributes 100, the other twenty terms contribute four each,
and the only possible far partner can contribute another 32. -/
private theorem row_bound (C : Finset Word) (hC : BinaryCode.IsCode 4 C)
    (size : C.card = 21) {x : Word} (hx : x ∈ C) :
    ∑ y ∈ C, (dot x y)^2 ≤ 212 := by
  have pairBound (y : Word) (hy : y ∈ C) :
      (dot x y)^2 ≤ 4 + (if y = x then 96 else 0) +
        32 * (if 7 ≤ dist x y then 1 else 0) := by
    rw [dot_value]
    by_cases he : y = x
    · subst y; simp [dist]
    · have lo := dist_min (hC x hx y hy (Ne.symm he))
      have hi : dist x y ≤ 8 := hammingDist_le_card_fintype
      simp only [ite_eq_right he]
      generalize dist x y = d at *
      interval_cases d <;> decide
  have h := sum_le_sum pairBound
  simp only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, size] at h
  have far := far_count C hC x
  simp [hx] at h
  omega

private theorem v_sq (x : Word) (i : Fin 10) : v x i * v x i = 1 := by
  refine Fin.cases (by rfl) (fun j => ?_) i
  refine Fin.cases ?_ (fun k => ?_) j
  · change parity x * parity x = 1
    simp [parity_mul, dist]
  · change bit _ * bit _ = 1
    simp [bit_mul]

private theorem signed_energy (C : Finset Word) (size : C.card = 21) (f : Word → ℤ)
    (unit : ∀ x, f x * f x = 1) : 1 ≤ (∑ x ∈ C, f x)^2 := by
  have e : (∑ x ∈ C, f x) = 21 - 2 * ((C.filter fun x => f x = -1).card : ℤ) := by
    have swap (x : Word) : f x = if f x = -1 then -1 else 1 := by
      have h := mul_self_eq_one_iff.mp (unit x)
      rcases h with h | h <;> simp [h]
    calc
      _ = ∑ x ∈ C, if f x = -1 then -1 else 1 := sum_congr rfl (fun x _ => swap x)
      _ = _ := by rw [sign_sum, size]; norm_num
  apply (one_le_sq_iff_one_le_abs _).mpr
  apply Int.one_le_abs
  omega

private def column (C : Finset Word) (i j : Fin 10) := ∑ x ∈ C, v x i * v x j

/-- The ten diagonal column inner products are 21. The other ninety are
odd integers and therefore have square at least one. -/
private theorem columns_lower (C : Finset Word) (size : C.card = 21) :
    4500 ≤ ∑ i, ∑ j, (column C i j)^2 := by
  have entry (i j : Fin 10) : 1 + (if j = i then 440 else 0) ≤ (column C i j)^2 := by
    by_cases he : j = i
    · subst j
      simp [column, v_sq, size]
    · simp only [ite_eq_right he, add_zero]
      apply signed_energy C size
      intro x
      calc
        _ = (v x i * v x i) * (v x j * v x j) := by ring
        _ = 1 := by rw [v_sq, v_sq, one_mul]
  calc
    4500 = ∑ i : Fin 10, ∑ j : Fin 10, (1 + (if j = i then 440 else 0) : ℤ) := by
      simp [sum_add_distrib]
    _ ≤ _ := sum_le_sum (fun i _ => sum_le_sum (fun j _ => entry i j))

/-- The sums of squared row and column inner products agree. -/
private theorem gram (C : Finset Word) :
    ∑ x ∈ C, ∑ y ∈ C, (dot x y)^2 = ∑ i, ∑ j, (column C i j)^2 := by
  let f (xy : Word × Word) (ij : Fin 10 × Fin 10) :=
    (v xy.1 ij.1 * v xy.2 ij.1) * (v xy.1 ij.2 * v xy.2 ij.2)
  have swap := sum_comm (s := C ×ˢ C) (t := (univ : Finset (Fin 10 × Fin 10))) (f := f)
  simp only [sum_product, Fintype.sum_prod_type, f] at swap
  simp only [dot, column, sq, sum_mul_sum]
  convert swap using 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

public theorem upper : BinaryCode.UpperBound 9 4 20 := by
  intro C hC
  by_contra! h
  obtain ⟨S, sub, hS⟩ := exists_subset_card_eq (show 21 ≤ C.card by omega)
  have code : BinaryCode.IsCode 4 S := fun x hx y hy hxy => hC x (sub hx) y (sub hy) hxy
  have rows := sum_le_sum (fun x hx => row_bound S code hS hx)
  have cols := columns_lower S hS
  rw [gram] at rows
  simp [hS] at rows
  omega

/-- The tails following each first bit form a length-nine code with at
most twenty words. Together the two classes cover the length-ten code. -/
public theorem upper_10 : BinaryCode.UpperBound 10 4 40 := by
  intro C hC
  let tails (b : Fin 2) := univ.filter (fun t : Word => Fin.cons b t ∈ C)
  have cap (b : Fin 2) : (tails b).card ≤ 20 := by
    apply upper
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
    _ ≤ 40 := by
      rw [Fin.sum_univ_two]
      exact add_le_add (cap 0) (cap 1)

end LeapsInBounds.Proofs.BinaryCodeNineFour
