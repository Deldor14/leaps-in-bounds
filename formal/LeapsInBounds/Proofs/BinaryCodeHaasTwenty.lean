module

public import LeapsInBounds.Statements.BinaryCode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Haas's bound for length 19 and distance three, after puncturing a binary
code of length 20 and distance four. The local packing inequality is due to
Quistorff. The integer edge estimate specializes Haas (2008), Theorem 5. -/

namespace LeapsInBounds.Proofs.BinaryCodeHaasTwenty

open Finset

private abbrev Word (n : ℕ) := Fin n → Fin 2
private abbrev Prefix := Word 9
private abbrev Suffix := Word 10
private def firstNine (x : Word 20) (i : Fin 9) := x (i.castAdd 10).succ
private def lastTen (x : Word 20) (i : Fin 10) := x (i.natAdd 9).succ

private def flip {n : ℕ} (p : Word n) (i : Fin n) : Word n :=
  Function.update p i (p i + 1)

private theorem flip_twice {n : ℕ} (p : Word n) (i : Fin n) : flip (flip p i) i = p := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip, add_assoc]
  · simp [flip, Function.update_of_ne h]

private theorem flip_ne {n : ℕ} (p : Word n) (i : Fin n) : flip p i ≠ p := by
  intro h
  have := congrFun h i
  simp [flip] at this

private theorem flip_inj {n : ℕ} (p : Word n) : Function.Injective (flip p) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [flip, Function.update_of_ne hij] at this

private theorem flip_dist {n : ℕ} (p : Word n) (i : Fin n) : hammingDist p (flip p i) ≤ 1 := by
  calc hammingDist p (flip p i) ≤ ({i} : Finset (Fin n)).card := by
         apply card_le_card
         intro j hj
         by_contra h
         have hji : j ≠ i := by simpa using h
         exact (mem_filter.mp hj).2 (by simp [flip, Function.update_of_ne hji])
       _ = 1 := card_singleton _

private def step {n : ℕ} (p : Word n) : Option (Fin n) → Word n
  | none => p
  | some i => flip p i

private theorem step_inj {n : ℕ} (p : Word n) : Function.Injective (step p) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact False.elim (flip_ne _ _ h.symm)
  · exact False.elim (flip_ne _ _ h)
  · exact congrArg some (flip_inj p h)

private theorem puncture_split (x y : Word 20) : hammingDist x y ≤
    1 + hammingDist (firstNine x) (firstNine y) + hammingDist (lastTen x) (lastTen y) := by
  simp only [hammingDist, card_filter]
  rw [Fin.sum_univ_succ, Fin.sum_univ_add (a := 9) (b := 10)]
  change (if x 0 ≠ y 0 then 1 else 0) + (_ + _) ≤ _
  unfold firstNine lastTen
  split_ifs <;> omega

private def neighbors (p q : Prefix) : Prop := ∃ i, q = flip p i

private noncomputable def region (p : Prefix) (x : Word 20) : Finset Suffix := by
  classical
  exact if firstNine x = p then univ.image (step (lastTen x)) else
    if neighbors p (firstNine x) then {lastTen x} else ∅

private theorem region_dist {p : Prefix} {x : Word 20} {z : Suffix} (hz : z ∈ region p x) :
    hammingDist (firstNine x) p + hammingDist (lastTen x) z ≤ 1 := by
  classical
  unfold region at hz
  split_ifs at hz with h h'
  · obtain ⟨e, _, rfl⟩ := mem_image.mp hz
    rw [h, hammingDist_self, zero_add]
    cases e with
    | none => simp [step]
    | some i => exact flip_dist _ i
  · obtain ⟨i, hi⟩ := h'
    obtain rfl := mem_singleton.mp hz
    simpa [hi, hammingDist_comm (flip p i) p] using flip_dist p i
  · simp at hz

private theorem region_card (p : Prefix) (x : Word 20) :
    (region p x).card = (if firstNine x = p then 11 else 0) +
      ∑ i, (if firstNine x = flip p i then 1 else 0) := by
  classical
  unfold region
  split_ifs with h hn
  · have ne (i : Fin 9) : firstNine x ≠ flip p i := by rw [h]; exact (flip_ne _ _).symm
    simp [ne, card_image_of_injective _ (step_inj _)]
  · obtain ⟨i, hi⟩ := hn
    simp [hi, (flip_inj p).eq_iff]
  · have ne (i : Fin 9) : firstNine x ≠ flip p i := fun hi => hn ⟨i, hi⟩
    simp [ne]

private noncomputable def occupancy (C : Finset (Word 20)) (p : Prefix) : ℕ := by
  classical
  exact (C.filter (fun x => firstNine x = p)).card

/-- The suffixes occupied in each ten-dimensional subcube fit into its 1024 words. -/
private theorem section_packing (C : Finset (Word 20)) (hC : BinaryCode.IsCode 4 C) (p : Prefix) :
    11 * occupancy C p + ∑ i, occupancy C (flip p i) ≤ 1024 := by
  classical
  have disj : (C : Set (Word 20)).PairwiseDisjoint (region p) := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro z hzx hzy
    have hxz := region_dist hzx
    have hyz := region_dist hzy
    have t1 := hammingDist_triangle_right (firstNine x) (firstNine y) p
    have t2 := hammingDist_triangle_right (lastTen x) (lastTen y) z
    have h := (hC _ hx _ hy hxy).trans (puncture_split x y)
    omega
  have bound := card_le_univ (C.biUnion (region p))
  rw [card_biUnion disj] at bound
  simp_rw [region_card] at bound
  rw [sum_add_distrib, sum_comm (f := fun x i => if firstNine x = flip p i then 1 else 0)] at bound
  have eleven (x : Word 20) : (if firstNine x = p then 11 else 0) = 11 * (if firstNine x = p then 1 else 0) := by split <;> decide
  simpa only [eleven, ← mul_sum, sum_boole, Nat.cast_id, occupancy, Fintype.card_fun, Fintype.card_fin, show (2 : ℕ) ^ 10 = 1024 by decide] using bound

private def score (a b : ℤ) := 9 * (a + b) - 920
private def charge (a b : ℤ) := if 52 ≤ a then score a b else 0

private theorem edge_charge (a b : ℤ) : score a b ≤ charge a b + charge b a := by
  unfold charge score
  split_ifs <;> omega

/-- Integer rounding on the nine-dimensional cube, in the parameters of
Haas's Theorem 5. Each fiber with at least 52 centers absorbs the charges of
its incident edges, while two smaller fibers already have sum at most 102. -/
public theorem haas_integer_bound {V : Type*} [Fintype V] (order : Fintype.card V = 512)
    (neighbor : Fin 9 → V → V) (inv : ∀ i, Function.Involutive (neighbor i)) (z : V → ℤ)
    (cap : ∀ p, 11 * z p + ∑ i, z (neighbor i p) ≤ 1024) : ∑ p, z p ≤ 26168 := by
  have atVertex (p : V) : ∑ i, charge (z p) (z (neighbor i p)) ≤ 0 := by
    by_cases large : 52 ≤ z p
    · simp only [charge, ite_eq_left large, score, sum_sub_distrib, ← mul_sum, sum_add_distrib,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h := cap p
      norm_num
      linarith
    · simp [charge, large]
  have swap (i : Fin 9) (f : V → ℤ) : ∑ p, f (neighbor i p) = ∑ p, f p :=
    Equiv.sum_comp ((inv i).toPerm _) f
  have axis (i : Fin 9) : 18 * (∑ p, z p) - 920 * 512 ≤
      2 * ∑ p, charge (z p) (z (neighbor i p)) := by
    have hs := sum_le_sum (s := (univ : Finset V)) (fun p _ => edge_charge (z p) (z (neighbor i p)))
    have sym := swap i (fun p => charge (z p) (z (neighbor i p)))
    simp only [inv i _] at sym
    simp only [score, sum_sub_distrib, ← mul_sum, sum_add_distrib, swap i z, sum_const,
      card_univ, order, nsmul_eq_mul, sym] at hs
    norm_num at hs
    linarith
  have across := sum_le_sum (s := (univ : Finset (Fin 9))) (fun i _ => axis i)
  have within := sum_le_sum (s := (univ : Finset V)) (fun p _ => atVertex p)
  rw [← mul_sum, sum_comm] at across
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at across within
  omega

public theorem upper : BinaryCode.UpperBound 20 4 26168 := by
  intro C hC
  have h := haas_integer_bound (V := Prefix) (by simp [Prefix, Word])
    (fun i p => flip p i) (fun i p => flip_twice p i) (fun p => (occupancy C p : ℤ)) (fun p => by
      exact_mod_cast section_packing C hC p)
  have total := card_eq_sum_card_fiberwise (s := C) (t := (univ : Finset Prefix))
    (f := firstNine) (fun _ _ => mem_univ _)
  change C.card = ∑ p, occupancy C p at total
  rw [total]
  exact_mod_cast h

end LeapsInBounds.Proofs.BinaryCodeHaasTwenty
