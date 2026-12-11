module

public import LeapsInBounds.Proofs.SortingNetworkVanVoorhis
import LeapsInBounds.Proofs.SortingNetworkLower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# A size lower bound forces depth

Every comparator advances both its incident wires by at least one step.
The sum of the final wire steps is therefore at least twice the size
of the network and at most its width times its depth.
-/

namespace LeapsInBounds.Proofs.SortingNetworkLayerCapacity

open Finset SortingNetwork
open SortingNetworkLower (stepFn steps_eq le_foldr_max)

private theorem step_sum {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (t : ℕ → ℕ) :
    (∑ k ∈ range n, t k) + 2 ≤ ∑ k ∈ range n, stepFn t (i,j) k := by
  calc
    _ = ∑ k ∈ range n, (t k + (if i = k then 1 else 0) + (if j = k then 1 else 0)) := by
      simp [sum_add_distrib, hi, hj]
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      by_cases hki : k = i
      · subst k
        simp [stepFn, hne, Ne.symm hne]
      · by_cases hkj : k = j
        · subst k
          simp [stepFn, hne, Ne.symm hne]
        · simp [stepFn, hki, hkj, Ne.symm hki, Ne.symm hkj]

private theorem fold_sum {n : ℕ} (net : List (ℕ × ℕ)) (valid : IsNetwork n net)
    (t : ℕ → ℕ) :
    (∑ k ∈ range n, t k) + 2 * net.length ≤
      ∑ k ∈ range n, net.foldl stepFn t k := by
  induction net generalizing t with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨i,j⟩ := c
    obtain ⟨hi,hj,hne⟩ := valid (i,j) (by simp)
    have first := step_sum (i := i) (j := j) hi hj hne t
    have tail := ih (fun c hc => valid c (by simp [hc])) (stepFn t (i,j))
    rw [List.foldl_cons, List.length_cons]
    omega

/-- Each comparator uses two wire-steps, and each wire has at most
`depth n net` steps. This bound applies even before sorting is required. -/
public theorem twice_length_le_width_mul_depth {n : ℕ} (net : List (ℕ × ℕ))
    (valid : IsNetwork n net) : 2 * net.length ≤ n * depth n net := by
  have work := fold_sum net valid (fun _ => 0)
  rw [← steps_eq] at work
  calc
    2 * net.length ≤ ∑ k ∈ range n, steps net k := by simpa using work
    _ ≤ ∑ _k ∈ range n, depth n net := by
      apply sum_le_sum
      intro k hk
      exact le_foldr_max (List.mem_map.2 ⟨k, by simpa using hk, rfl⟩)
    _ = _ := by simp

/-- Transport a certified size bound to any depth justified by layer capacity. -/
public theorem depth_of_size {n size d : ℕ} (lb : SizeLowerBound n size)
    (capacity : n * d < 2 * size) : DepthLowerBound n (d+1) := by
  intro net valid sorts
  have work := twice_length_le_width_mul_depth net valid
  have h := lb net valid sorts
  by_contra! hsmall
  have hmul := Nat.mul_le_mul_left n (show depth n net ≤ d by omega)
  omega

public theorem lower_32 : DepthLowerBound 32 9 :=
  depth_of_size SortingNetworkVanVoorhis.lower_32 (by decide)

end LeapsInBounds.Proofs.SortingNetworkLayerCapacity
