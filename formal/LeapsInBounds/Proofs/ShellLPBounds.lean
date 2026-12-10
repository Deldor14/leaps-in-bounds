module

public import LeapsInBounds.Statements.SnakeInTheBox
import LeapsInBounds.Proofs.HypercubeShell
import LeapsInBounds.Proofs.HypercubeF1Cuts
import LeapsInBounds.Proofs.HypercubeStarCut
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
Exact complement-shell LP dual upper-bound certificates for:
- Coils `c(n)` for `n = 7..13`: `60, 124, 246, 494, 990, 1984, 3978`
- Open snakes `s(n)` for `n = 9..13`: `247, 495, 990, 1986, 3979`
-/

namespace LeapsInBounds.Proofs.ShellLPBounds

open SnakeInTheBox LeapsInBounds.Proofs.HypercubeShell

public theorem coil_7_upper : CoilUpperBound 7 60 := by
  intro m c hc
  have heven : m % 2 = 0 := coil_even_length hc
  by_cases hbig : 20 < m
  swap; · omega
  let G := CubeSubgraph.ofCoil hc
  have hcard : G.S.card = m := CubeSubgraph.ofCoil_card hc
  have hcoil : G.isSnake = false := CubeSubgraph.ofCoil_isSnake hc
  have hyn : G.ym 7 = 0 := G.yn_eq_zero (by omega) (by simp [hcoil, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (7 + 1), (G.ym k : Int)) = (2 ^ 7 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (7 + 1), (k : Int) * (G.ym k : Int)) - (5 : Int) * (G.S.card : Int) = 0 := by
    have h2 : ∑ k ∈ Finset.range (7 + 1), k * G.ym k = 5 * G.S.card + 0 := by
      simpa [hcoil] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (7 + 1), (k : Int) * (G.ym k : Int)) = (5 : Int) * (G.S.card : Int) + 0 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hscE1 := congrArg (fun z : Int => (29 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (-7 : Int) * z) hE2
  have hcut0_raw := G.c3_coil_n78 (by omega) hcoil (by omega)
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 1)
  have hcomb := (Int.add_le_add (Int.add_le_add (le_of_eq hscE1) (le_of_eq hscE2)) hcut0)
  clear hE1 hE2 hE1_nat hE2_nat hscE1 hscE2 hcut0 hcut0_raw
  norm_num at hcomb
  omega

public theorem coil_8_upper : CoilUpperBound 8 124 := by
  intro m c hc
  have heven : m % 2 = 0 := coil_even_length hc
  by_cases hbig : 24 < m
  swap; · omega
  let G := CubeSubgraph.ofCoil hc
  have hcard : G.S.card = m := CubeSubgraph.ofCoil_card hc
  have hcoil : G.isSnake = false := CubeSubgraph.ofCoil_isSnake hc
  have hyn : G.ym 8 = 0 := G.yn_eq_zero (by omega) (by simp [hcoil, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (8 + 1), (G.ym k : Int)) = (2 ^ 8 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (8 + 1), (k : Int) * (G.ym k : Int)) - (6 : Int) * (G.S.card : Int) = 0 := by
    have h2 : ∑ k ∈ Finset.range (8 + 1), k * G.ym k = 6 * G.S.card + 0 := by
      simpa [hcoil] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (8 + 1), (k : Int) * (G.ym k : Int)) = (6 : Int) * (G.S.card : Int) + 0 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hcoil, Bool.false_eq_true, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE1 := congrArg (fun z : Int => (-72 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (89 : Int) * z) hE2
  have hcut0_raw := G.c3_coil_n78 (by omega) hcoil (by omega)
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 13)
  have hcut1_raw := G.f5_coil_p0_lower (by omega) hcoil (by omega) 6 (by omega) hyn
  rw [hF5id] at hcut1_raw
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut1_raw
  have hcut1 := Int.mul_le_mul_of_nonneg_left hcut1_raw (by decide : (0 : Int) ≤ 9)
  have hcomb := (Int.add_le_add (Int.add_le_add (Int.add_le_add (le_of_eq hscE1) (le_of_eq hscE2)) hcut0) hcut1)
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE1 hscE2 hcut0 hcut0_raw hcut1 hcut1_raw
  norm_num at hcomb
  omega

public theorem coil_9_upper : CoilUpperBound 9 246 := by
  intro m c hc
  have heven : m % 2 = 0 := coil_even_length hc
  by_cases hbig : 28 < m
  swap; · omega
  let G := CubeSubgraph.ofCoil hc
  have hcard : G.S.card = m := CubeSubgraph.ofCoil_card hc
  have hcoil : G.isSnake = false := CubeSubgraph.ofCoil_isSnake hc
  have hyn : G.ym 9 = 0 := G.yn_eq_zero (by omega) (by simp [hcoil, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (9 + 1), (G.ym k : Int)) = (2 ^ 9 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (9 + 1), (k : Int) * (G.ym k : Int)) - (7 : Int) * (G.S.card : Int) = 0 := by
    have h2 : ∑ k ∈ Finset.range (9 + 1), k * G.ym k = 7 * G.S.card + 0 := by
      simpa [hcoil] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (9 + 1), (k : Int) * (G.ym k : Int)) = (7 : Int) * (G.S.card : Int) + 0 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hcoil, Bool.false_eq_true, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE1 := congrArg (fun z : Int => (-2790 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (3690 : Int) * z) hE2
  have hcut0_nat := G.yn1_coil_bound (by omega) hcoil (by omega)
  have hcut0_raw : (cTop 9 : Int) * (G.ym 8 : Int) ≤ 2 * (G.S.card : Int) := by exact_mod_cast hcut0_nat
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 49)
  have hcut1_raw := G.c3_coil_sharp (by omega) hcoil (by omega)
  simp only [cTop, hcard] at hcut1_raw
  have hcut1 := Int.mul_le_mul_of_nonneg_left hcut1_raw (by decide : (0 : Int) ≤ 750)
  have hcut2_raw := G.f5_coil_p0_lower (by omega) hcoil (by omega) 7 (by omega) hyn
  rw [hF5id] at hcut2_raw
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut2_raw
  have hcut2 := Int.mul_le_mul_of_nonneg_left hcut2_raw (by decide : (0 : Int) ≤ 310)
  have hcomb := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (le_of_eq hscE1) (le_of_eq hscE2)) hcut0) hcut1) hcut2)
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE1 hscE2 hcut0 hcut0_raw hcut1 hcut1_raw hcut2 hcut2_raw
  norm_num at hcomb
  omega

public theorem coil_10_upper : CoilUpperBound 10 494 := by
  intro m c hc
  have heven : m % 2 = 0 := coil_even_length hc
  by_cases hbig : 32 < m
  swap; · omega
  let G := CubeSubgraph.ofCoil hc
  have hcard : G.S.card = m := CubeSubgraph.ofCoil_card hc
  have hcoil : G.isSnake = false := CubeSubgraph.ofCoil_isSnake hc
  have hyn : G.ym 10 = 0 := G.yn_eq_zero (by omega) (by simp [hcoil, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (10 + 1), (G.ym k : Int)) = (2 ^ 10 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (10 + 1), (k : Int) * (G.ym k : Int)) - (8 : Int) * (G.S.card : Int) = 0 := by
    have h2 : ∑ k ∈ Finset.range (10 + 1), k * G.ym k = 8 * G.S.card + 0 := by
      simpa [hcoil] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (10 + 1), (k : Int) * (G.ym k : Int)) = (8 : Int) * (G.S.card : Int) + 0 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hcoil, Bool.false_eq_true, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE1 := congrArg (fun z : Int => (-2400 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (3320 : Int) * z) hE2
  have hcut0_nat := G.yn1_coil_bound (by omega) hcoil (by omega)
  have hcut0_raw : (cTop 10 : Int) * (G.ym 9 : Int) ≤ 2 * (G.S.card : Int) := by exact_mod_cast hcut0_nat
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 28)
  have hcut1_raw := G.c3_coil_sharp (by omega) hcoil (by omega)
  simp only [cTop, hcard] at hcut1_raw
  have hcut1 := Int.mul_le_mul_of_nonneg_left hcut1_raw (by decide : (0 : Int) ≤ 680)
  have hcut2_nat := zemor_c5_star_coil hc (by omega) (by omega)
  have hcut2_raw : (m : Int) ≤ 8 * ∑ k ∈ Finset.range (mStar 10 + 1), (k : Int) * (G.ym k : Int) := by exact_mod_cast hcut2_nat
  simp only [mStar, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut2_raw
  have hcut2 := Int.mul_le_mul_of_nonneg_left hcut2_raw (by decide : (0 : Int) ≤ 65)
  have hcut3_raw := G.f5_coil_p0_lower (by omega) hcoil (by omega) 8 (by omega) hyn
  rw [hF5id] at hcut3_raw
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut3_raw
  have hcut3 := Int.mul_le_mul_of_nonneg_left hcut3_raw (by decide : (0 : Int) ≤ 240)
  have hcomb := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (le_of_eq hscE1) (le_of_eq hscE2)) hcut0) hcut1) hcut2) hcut3)
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE1 hscE2 hcut0 hcut0_raw hcut1 hcut1_raw hcut2 hcut2_raw hcut3 hcut3_raw
  norm_num at hcomb
  omega

public theorem coil_11_upper : CoilUpperBound 11 990 := by
  intro m c hc
  have heven : m % 2 = 0 := coil_even_length hc
  by_cases hbig : 36 < m
  swap; · omega
  let G := CubeSubgraph.ofCoil hc
  have hcard : G.S.card = m := CubeSubgraph.ofCoil_card hc
  have hcoil : G.isSnake = false := CubeSubgraph.ofCoil_isSnake hc
  have hyn : G.ym 11 = 0 := G.yn_eq_zero (by omega) (by simp [hcoil, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (11 + 1), (G.ym k : Int)) = (2 ^ 11 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (11 + 1), (k : Int) * (G.ym k : Int)) - (9 : Int) * (G.S.card : Int) = 0 := by
    have h2 : ∑ k ∈ Finset.range (11 + 1), k * G.ym k = 9 * G.S.card + 0 := by
      simpa [hcoil] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (11 + 1), (k : Int) * (G.ym k : Int)) = (9 : Int) * (G.S.card : Int) + 0 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hcoil, Bool.false_eq_true, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE1 := congrArg (fun z : Int => (-12628 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (18116 : Int) * z) hE2
  have hcut0_raw := G.c3_coil_sharp (by omega) hcoil (by omega)
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 3724)
  have hcut1_nat := zemor_c5_star_coil hc (by omega) (by omega)
  have hcut1_raw : (m : Int) ≤ 8 * ∑ k ∈ Finset.range (mStar 11 + 1), (k : Int) * (G.ym k : Int) := by exact_mod_cast hcut1_nat
  simp only [mStar, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut1_raw
  have hcut1 := Int.mul_le_mul_of_nonneg_left hcut1_raw (by decide : (0 : Int) ≤ 317)
  have hcut2_raw := G.f5_univ_p0_lower 9 (by omega) hyn
  rw [hF5id] at hcut2_raw
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut2_raw
  have hcut2 := Int.mul_le_mul_of_nonneg_left hcut2_raw (by decide : (0 : Int) ≤ 1148)
  have hcomb := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (le_of_eq hscE1) (le_of_eq hscE2)) hcut0) hcut1) hcut2)
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE1 hscE2 hcut0 hcut0_raw hcut1 hcut1_raw hcut2 hcut2_raw
  norm_num at hcomb
  omega

public theorem coil_12_upper : CoilUpperBound 12 1984 := by
  intro m c hc
  have heven : m % 2 = 0 := coil_even_length hc
  by_cases hbig : 40 < m
  swap; · omega
  let G := CubeSubgraph.ofCoil hc
  have hcard : G.S.card = m := CubeSubgraph.ofCoil_card hc
  have hcoil : G.isSnake = false := CubeSubgraph.ofCoil_isSnake hc
  have hyn : G.ym 12 = 0 := G.yn_eq_zero (by omega) (by simp [hcoil, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (12 + 1), (G.ym k : Int)) = (2 ^ 12 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (12 + 1), (k : Int) * (G.ym k : Int)) - (10 : Int) * (G.S.card : Int) = 0 := by
    have h2 : ∑ k ∈ Finset.range (12 + 1), k * G.ym k = 10 * G.S.card + 0 := by
      simpa [hcoil] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (12 + 1), (k : Int) * (G.ym k : Int)) = (10 : Int) * (G.S.card : Int) + 0 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hcoil, Bool.false_eq_true, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE1 := congrArg (fun z : Int => (-4416 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (6528 : Int) * z) hE2
  have hcut0_raw := G.c3_coil_sharp (by omega) hcoil (by omega)
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 1344)
  have hcut1_nat := zemor_c5_star_coil hc (by omega) (by omega)
  have hcut1_raw : (m : Int) ≤ 8 * ∑ k ∈ Finset.range (mStar 12 + 1), (k : Int) * (G.ym k : Int) := by exact_mod_cast hcut1_nat
  simp only [mStar, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut1_raw
  have hcut1 := Int.mul_le_mul_of_nonneg_left hcut1_raw (by decide : (0 : Int) ≤ 103)
  have hcut2_raw := G.f5_coil_p0_lower (by omega) hcoil (by omega) 10 (by omega) hyn
  rw [hF5id] at hcut2_raw
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut2_raw
  have hcut2 := Int.mul_le_mul_of_nonneg_left hcut2_raw (by decide : (0 : Int) ≤ 368)
  have hcomb := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (le_of_eq hscE1) (le_of_eq hscE2)) hcut0) hcut1) hcut2)
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE1 hscE2 hcut0 hcut0_raw hcut1 hcut1_raw hcut2 hcut2_raw
  norm_num at hcomb
  omega

public theorem coil_13_upper : CoilUpperBound 13 3978 := by
  intro m c hc
  have heven : m % 2 = 0 := coil_even_length hc
  by_cases hbig : 44 < m
  swap; · omega
  let G := CubeSubgraph.ofCoil hc
  have hcard : G.S.card = m := CubeSubgraph.ofCoil_card hc
  have hcoil : G.isSnake = false := CubeSubgraph.ofCoil_isSnake hc
  have hyn : G.ym 13 = 0 := G.yn_eq_zero (by omega) (by simp [hcoil, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (13 + 1), (G.ym k : Int)) = (2 ^ 13 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (13 + 1), (k : Int) * (G.ym k : Int)) - (11 : Int) * (G.S.card : Int) = 0 := by
    have h2 : ∑ k ∈ Finset.range (13 + 1), k * G.ym k = 11 * G.S.card + 0 := by
      simpa [hcoil] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (13 + 1), (k : Int) * (G.ym k : Int)) = (11 : Int) * (G.S.card : Int) + 0 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hcoil, Bool.false_eq_true, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE1 := congrArg (fun z : Int => (-7956 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (12060 : Int) * z) hE2
  have hcut0_raw := G.c3_coil_sharp (by omega) hcoil (by omega)
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 2484)
  have hcut1_nat := zemor_c5_star_coil hc (by omega) (by omega)
  have hcut1_raw : (m : Int) ≤ 8 * ∑ k ∈ Finset.range (mStar 13 + 1), (k : Int) * (G.ym k : Int) := by exact_mod_cast hcut1_nat
  simp only [mStar, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut1_raw
  have hcut1 := Int.mul_le_mul_of_nonneg_left hcut1_raw (by decide : (0 : Int) ≤ 173)
  have hcut2_raw := G.f5_coil_p0_lower (by omega) hcoil (by omega) 11 (by omega) hyn
  rw [hF5id] at hcut2_raw
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut2_raw
  have hcut2 := Int.mul_le_mul_of_nonneg_left hcut2_raw (by decide : (0 : Int) ≤ 612)
  have hcomb := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (le_of_eq hscE1) (le_of_eq hscE2)) hcut0) hcut1) hcut2)
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE1 hscE2 hcut0 hcut0_raw hcut1 hcut1_raw hcut2 hcut2_raw
  norm_num at hcomb
  omega

public theorem snake_9_upper : UpperBound 9 247 := by
  intro L p hp
  by_cases hbig : 28 < L + 1
  swap; · omega
  have hL : 1 ≤ L := by omega
  let G := CubeSubgraph.ofSnake hp hL
  have hcard : G.S.card = L + 1 := CubeSubgraph.ofSnake_card hp hL
  have hsn : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp hL
  have hyn : G.ym 9 = 0 := G.yn_eq_zero (by omega) (by simp [hsn, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (9 + 1), (G.ym k : Int)) = (2 ^ 9 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (9 + 1), (k : Int) * (G.ym k : Int)) - (7 : Int) * (G.S.card : Int) = 2 := by
    have h2 : ∑ k ∈ Finset.range (9 + 1), k * G.ym k = 7 * G.S.card + 2 := by
      simpa [hsn] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (9 + 1), (k : Int) * (G.ym k : Int)) = (7 : Int) * (G.S.card : Int) + 2 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hsn, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE1 := congrArg (fun z : Int => (40 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (4 : Int) * z) hE2
  have hcut0_raw := G.snake_c3_sharp (by omega) hsn (by omega)
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 4)
  have hcut1_raw : (0 : Int) ≤ (G.eightF5 : Int) := Nat.cast_nonneg _
  rw [hF5id] at hcut1_raw
  have hcut1 := Int.mul_le_mul_of_nonneg_left hcut1_raw (by decide : (0 : Int) ≤ 1)
  have hcomb := (Int.add_le_add (Int.add_le_add (Int.add_le_add (le_of_eq hscE1) (le_of_eq hscE2)) hcut0) hcut1)
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE1 hscE2 hcut0 hcut0_raw hcut1 hcut1_raw
  norm_num at hcomb
  omega

public theorem snake_10_upper : UpperBound 10 495 := by
  intro L p hp
  by_cases hbig : 32 < L + 1
  swap; · omega
  have hL : 1 ≤ L := by omega
  let G := CubeSubgraph.ofSnake hp hL
  have hcard : G.S.card = L + 1 := CubeSubgraph.ofSnake_card hp hL
  have hsn : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp hL
  have hyn : G.ym 10 = 0 := G.yn_eq_zero (by omega) (by simp [hsn, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (10 + 1), (G.ym k : Int)) = (2 ^ 10 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (10 + 1), (k : Int) * (G.ym k : Int)) - (8 : Int) * (G.S.card : Int) = 2 := by
    have h2 : ∑ k ∈ Finset.range (10 + 1), k * G.ym k = 8 * G.S.card + 2 := by
      simpa [hsn] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (10 + 1), (k : Int) * (G.ym k : Int)) = (8 : Int) * (G.S.card : Int) + 2 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hsn, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE2 := congrArg (fun z : Int => (8960 : Int) * z) hE2
  have hcut0_raw := G.yn1_snake_bound (by omega) hsn (by omega)
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 64)
  have hcut1_raw := G.snake_c3_sharp (by omega) hsn (by omega)
  simp only [cTop, hcard] at hcut1_raw
  have hcut1 := Int.mul_le_mul_of_nonneg_left hcut1_raw (by decide : (0 : Int) ≤ 2240)
  have hcut2_raw : (0 : Int) ≤ (G.eightF5 : Int) := Nat.cast_nonneg _
  rw [hF5id] at hcut2_raw
  have hcut2 := Int.mul_le_mul_of_nonneg_left hcut2_raw (by decide : (0 : Int) ≤ 720)
  have hcut3_nat := zemor_c5_star_snake hp (by omega) hL
  have hcut3_raw : ((L + 1 : Nat) : Int) ≤ 8 * ∑ k ∈ Finset.range (mStar 10 + 1), (k : Int) * (G.ym k : Int) + 7 := by exact_mod_cast hcut3_nat
  simp only [mStar, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut3_raw
  have hcut3 := Int.mul_le_mul_of_nonneg_left hcut3_raw (by decide : (0 : Int) ≤ 220)
  have hcomb := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (le_of_eq hscE2) hcut0) hcut1) hcut2) hcut3)
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE2 hcut0 hcut0_raw hcut1 hcut1_raw hcut2 hcut2_raw hcut3 hcut3_raw
  norm_num at hcomb
  omega

public theorem snake_11_upper : UpperBound 11 990 := by
  intro L p hp
  by_cases hbig : 36 < L + 1
  swap; · omega
  have hL : 1 ≤ L := by omega
  let G := CubeSubgraph.ofSnake hp hL
  have hcard : G.S.card = L + 1 := CubeSubgraph.ofSnake_card hp hL
  have hsn : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp hL
  have hyn : G.ym 11 = 0 := G.yn_eq_zero (by omega) (by simp [hsn, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (11 + 1), (G.ym k : Int)) = (2 ^ 11 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (11 + 1), (k : Int) * (G.ym k : Int)) - (9 : Int) * (G.S.card : Int) = 2 := by
    have h2 : ∑ k ∈ Finset.range (11 + 1), k * G.ym k = 9 * G.S.card + 2 := by
      simpa [hsn] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (11 + 1), (k : Int) * (G.ym k : Int)) = (9 : Int) * (G.S.card : Int) + 2 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hsn, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE1 := congrArg (fun z : Int => (-12628 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (18116 : Int) * z) hE2
  have hcut0_raw := G.snake_c3_sharp (by omega) hsn (by omega)
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 3724)
  have hcut1_nat := zemor_c5_star_snake hp (by omega) hL
  have hcut1_raw : ((L + 1 : Nat) : Int) ≤ 8 * ∑ k ∈ Finset.range (mStar 11 + 1), (k : Int) * (G.ym k : Int) + 7 := by exact_mod_cast hcut1_nat
  simp only [mStar, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut1_raw
  have hcut1 := Int.mul_le_mul_of_nonneg_left hcut1_raw (by decide : (0 : Int) ≤ 317)
  have hcut2_raw := G.f5_univ_p0_lower 9 (by omega) hyn
  rw [hF5id] at hcut2_raw
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut2_raw
  have hcut2 := Int.mul_le_mul_of_nonneg_left hcut2_raw (by decide : (0 : Int) ≤ 1148)
  have hcomb := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (le_of_eq hscE1) (le_of_eq hscE2)) hcut0) hcut1) hcut2)
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE1 hscE2 hcut0 hcut0_raw hcut1 hcut1_raw hcut2 hcut2_raw
  norm_num at hcomb
  omega

public theorem snake_12_upper : UpperBound 12 1986 := by
  intro L p hp
  by_cases hbig : 40 < L + 1
  swap; · omega
  have hL : 1 ≤ L := by omega
  let G := CubeSubgraph.ofSnake hp hL
  have hcard : G.S.card = L + 1 := CubeSubgraph.ofSnake_card hp hL
  have hsn : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp hL
  have hyn : G.ym 12 = 0 := G.yn_eq_zero (by omega) (by simp [hsn, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (12 + 1), (G.ym k : Int)) = (2 ^ 12 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (12 + 1), (k : Int) * (G.ym k : Int)) - (10 : Int) * (G.S.card : Int) = 2 := by
    have h2 : ∑ k ∈ Finset.range (12 + 1), k * G.ym k = 10 * G.S.card + 2 := by
      simpa [hsn] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (12 + 1), (k : Int) * (G.ym k : Int)) = (10 : Int) * (G.S.card : Int) + 2 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hsn, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE1 := congrArg (fun z : Int => (-4416 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (6528 : Int) * z) hE2
  have hcut0_raw := G.snake_c3_sharp (by omega) hsn (by omega)
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 1344)
  have hcut1_nat := zemor_c5_star_snake hp (by omega) hL
  have hcut1_raw : ((L + 1 : Nat) : Int) ≤ 8 * ∑ k ∈ Finset.range (mStar 12 + 1), (k : Int) * (G.ym k : Int) + 7 := by exact_mod_cast hcut1_nat
  simp only [mStar, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut1_raw
  have hcut1 := Int.mul_le_mul_of_nonneg_left hcut1_raw (by decide : (0 : Int) ≤ 103)
  have hcut2_raw := G.f5_univ_p0_lower 10 (by omega) hyn
  rw [hF5id] at hcut2_raw
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut2_raw
  have hcut2 := Int.mul_le_mul_of_nonneg_left hcut2_raw (by decide : (0 : Int) ≤ 368)
  have hcomb := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (le_of_eq hscE1) (le_of_eq hscE2)) hcut0) hcut1) hcut2)
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE1 hscE2 hcut0 hcut0_raw hcut1 hcut1_raw hcut2 hcut2_raw
  norm_num at hcomb
  omega

public theorem snake_13_upper : UpperBound 13 3979 := by
  intro L p hp
  by_cases hbig : 44 < L + 1
  swap; · omega
  have hL : 1 ≤ L := by omega
  let G := CubeSubgraph.ofSnake hp hL
  have hcard : G.S.card = L + 1 := CubeSubgraph.ofSnake_card hp hL
  have hsn : G.isSnake = true := CubeSubgraph.ofSnake_isSnake hp hL
  have hyn : G.ym 13 = 0 := G.yn_eq_zero (by omega) (by simp [hsn, hcard]; omega)
  have hE1_nat := G.shell_sum
  have hE2_nat := G.shell_deg1 (by omega)
  have hE1 : ((G.S.card : Int) + ∑ k ∈ Finset.range (13 + 1), (G.ym k : Int)) = (2 ^ 13 : Int) := by exact_mod_cast hE1_nat
  have hE2 : (∑ k ∈ Finset.range (13 + 1), (k : Int) * (G.ym k : Int)) - (11 : Int) * (G.S.card : Int) = 2 := by
    have h2 : ∑ k ∈ Finset.range (13 + 1), k * G.ym k = 11 * G.S.card + 2 := by
      simpa [hsn] using hE2_nat
    have h2i : (∑ k ∈ Finset.range (13 + 1), (k : Int) * (G.ym k : Int)) = (11 : Int) * (G.S.card : Int) + 2 := by exact_mod_cast h2
    omega
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hE1 hE2
  have hF5id := G.eightF5_identity (by omega) (by omega)
  simp only [hsn, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hyn, hcard, Nat.cast_zero, zero_add, add_zero, mul_zero] at hF5id
  have hscE1 := congrArg (fun z : Int => (-7956 : Int) * z) hE1
  have hscE2 := congrArg (fun z : Int => (12060 : Int) * z) hE2
  have hcut0_raw := G.snake_c3_sharp (by omega) hsn (by omega)
  simp only [cTop, hcard] at hcut0_raw
  have hcut0 := Int.mul_le_mul_of_nonneg_left hcut0_raw (by decide : (0 : Int) ≤ 2484)
  have hcut1_nat := zemor_c5_star_snake hp (by omega) hL
  have hcut1_raw : ((L + 1 : Nat) : Int) ≤ 8 * ∑ k ∈ Finset.range (mStar 13 + 1), (k : Int) * (G.ym k : Int) + 7 := by exact_mod_cast hcut1_nat
  simp only [mStar, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut1_raw
  have hcut1 := Int.mul_le_mul_of_nonneg_left hcut1_raw (by decide : (0 : Int) ≤ 173)
  have hcut2_raw := G.f5_univ_p0_lower 11 (by omega) hyn
  rw [hF5id] at hcut2_raw
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hcut2_raw
  have hcut2 := Int.mul_le_mul_of_nonneg_left hcut2_raw (by decide : (0 : Int) ≤ 612)
  have hcomb := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add (le_of_eq hscE1) (le_of_eq hscE2)) hcut0) hcut1) hcut2)
  clear hE1 hE2 hE1_nat hE2_nat hF5id hscE1 hscE2 hcut0 hcut0_raw hcut1 hcut1_raw hcut2 hcut2_raw
  norm_num at hcomb
  omega

end LeapsInBounds.Proofs.ShellLPBounds
