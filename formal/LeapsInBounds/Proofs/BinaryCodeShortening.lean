module

public import LeapsInBounds.Proofs.BinaryCodePlotkinOdd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Partitioning by the first bit transfers any binary-code upper bound to
one more coordinate. This also covers the boundary of the Plotkin range. -/

namespace LeapsInBounds.Proofs.BinaryCodeShortening

open Finset BinaryCodePlotkinOdd

/-- Fixing the first bit and deleting it preserves all pairwise distances.
Each of the two fibers therefore has at most `b` words. -/
public theorem upper_of_shortening {n d b : ℕ} (bound : BinaryCode.UpperBound n d b) :
    BinaryCode.UpperBound (n + 1) d (2 * b) := by
  intro C hC
  let fiber (bit : Fin 2) := C.filter (fun x => x 0 = bit)
  have cap (bit : Fin 2) : (fiber bit).card ≤ b := by
    let drop := fun x : Fin (n + 1) → Fin 2 => Fin.tail x
    have inj : Set.InjOn drop (fiber bit) := by
      intro x hx y hy he
      have hxy := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      calc x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
           _ = Fin.cons (y 0) (Fin.tail y) := by rw [hxy, show Fin.tail x = Fin.tail y from he]
           _ = y := Fin.cons_self_tail y
    rw [← card_image_of_injOn inj]
    apply bound
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    have hx' := mem_filter.mp hx
    have hy' := mem_filter.mp hy
    have hxy : x 0 = y 0 := hx'.2.trans hy'.2.symm
    have hdist := hC x hx'.1 y hy'.1 (fun he => huv (congrArg drop he))
    have heq : hammingDist x y = hammingDist (drop x) (drop y) := by
      unfold hammingDist
      rw [Fin.card_filter_univ_succ']
      simp [hxy, drop, Fin.tail]
    exact heq ▸ hdist
  have total := card_eq_sum_card_fiberwise (s := C) (t := (univ : Finset (Fin 2)))
    (f := fun x => x 0) (fun _ _ => mem_univ _)
  change C.card = ∑ bit : Fin 2, (fiber bit).card at total
  rw [Fin.sum_univ_two] at total
  have h0 := cap 0
  have h1 := cap 1
  omega

public theorem upper_11_6 : BinaryCode.UpperBound 11 6 12 :=
  upper_of_odd_cut (k := 6) (by decide) (by decide)

public theorem upper_14_8 : BinaryCode.UpperBound 14 8 8 :=
  upper_of_odd_cut (k := 4) (by decide) (by decide)

public theorem upper_15_8 : BinaryCode.UpperBound 15 8 16 :=
  upper_of_odd_cut (k := 8) (by decide) (by decide)

public theorem upper_19_10 : BinaryCode.UpperBound 19 10 20 :=
  upper_of_odd_cut (k := 10) (by decide) (by decide)

public theorem upper_22_12 : BinaryCode.UpperBound 22 12 12 :=
  upper_of_odd_cut (k := 6) (by decide) (by decide)

public theorem upper_23_12 : BinaryCode.UpperBound 23 12 24 :=
  upper_of_odd_cut (k := 12) (by decide) (by decide)

public theorem upper_26_14 : BinaryCode.UpperBound 26 14 14 :=
  upper_of_odd_cut (k := 7) (by decide) (by decide)

public theorem upper_27_14 : BinaryCode.UpperBound 27 14 28 :=
  upper_of_odd_cut (k := 14) (by decide) (by decide)

public theorem upper_23_14 : BinaryCode.UpperBound 23 14 4 :=
  upper_of_odd_cut (k := 2) (by decide) (by decide)

public theorem upper_25_14 : BinaryCode.UpperBound 25 14 8 :=
  upper_of_odd_cut (k := 4) (by decide) (by decide)

public theorem upper_12_6 : BinaryCode.UpperBound 12 6 24 :=
  upper_of_shortening upper_11_6

public theorem upper_16_8 : BinaryCode.UpperBound 16 8 32 :=
  upper_of_shortening upper_15_8

public theorem upper_20_10 : BinaryCode.UpperBound 20 10 40 :=
  upper_of_shortening upper_19_10

public theorem upper_24_12 : BinaryCode.UpperBound 24 12 48 :=
  upper_of_shortening upper_23_12

public theorem upper_28_14 : BinaryCode.UpperBound 28 14 56 :=
  upper_of_shortening upper_27_14

end LeapsInBounds.Proofs.BinaryCodeShortening
