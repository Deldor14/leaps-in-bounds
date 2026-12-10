module

public import LeapsInBounds.Proofs.CageEvenLayers
import LeapsInBounds.Proofs.CageMooreDiameter
import all LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# A closed-walk test for regular graphs attaining the even Moore bound

The distance from a fixed vertex is a birth-death chain on `0,…,k`.
The resulting integer walk counts must satisfy a prime trace congruence.
For a cubic graph of girth ten the equality order 62 fails at prime five.
-/

public section
namespace LeapsInBounds.Proofs.CageDecagon

open SimpleGraph Matrix Finset

/-- Number of walks of the specified length to a fixed vertex from distance
`j`, using the intersection numbers of the even Moore bound. -/
def radial (d k : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | t+1, j =>
    if j = 0 then d * radial d k t 1
    else if j = k then d * radial d k t (j-1)
    else radial d k t (j-1) + (d-1) * radial d k t (j+1)

variable {d k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem walk_count (reg : ∀ w, G.degree w = d) (hd : 0 < d) (hk : 2 ≤ k)
    (hg : G.egirth = 2 * (k : ℕ∞))
    (ord : n = 2 * (1 + (d - 1) * ∑ j ∈ range (k - 1), (d - 1) ^ j))
    (t : ℕ) (u x : Fin n) : (G.adjMatrix ℕ ^ t) u x = radial d k t (G.dist u x) := by
  have size : Fintype.card (Fin n) = _ := (Fintype.card_fin n).trans ord
  have : Nonempty (Fin n) := ⟨u⟩
  have conn := CageEvenLayers.connected reg hd hk hg size
  induction t generalizing u with
  | zero => simp [radial, Matrix.one_apply, conn.dist_eq_zero_iff]
  | succ t ih =>
    rw [pow_succ', G.adjMatrix_mul_apply]
    simp only [ih]
    let j := G.dist u x
    let N := G.neighborFinset u
    have edges (w : Fin n) (hw : w ∈ N) :
        (j + 1 = G.dist w x ∧ G.dist w x ≤ k) ∨ (G.dist w x + 1 = j ∧ j ≤ k) :=
      CageEvenLayers.edge_distances reg hk hg size ((G.mem_neighborFinset u w).mp hw) x
    have nc : #N = d := (G.card_neighborFinset_eq_degree u).trans (reg u)
    change (∑ w ∈ N, radial d k t (G.dist w x)) = radial d k (t+1) j
    by_cases zero : j = 0
    · rw [radial, ite_eq_left zero]
      have all (w : Fin n) (hw : w ∈ N) : G.dist w x = 1 := by have := edges w hw; omega
      simp [sum_congr rfl (fun w hw => congrArg (radial d k t) (all w hw)), nc]
    by_cases last : j = k
    · rw [radial, ite_eq_right zero, ite_eq_left last]
      have all (w : Fin n) (hw : w ∈ N) : G.dist w x = j-1 := by have := edges w hw; omega
      simp [sum_congr rfl (fun w hw => congrArg (radial d k t) (all w hw)), nc]
    obtain ⟨w, hw⟩ := card_pos.mp (nc ▸ hd : 0 < #N)
    have middle : j < k := by have := edges w hw; omega
    let near := fun w : Fin n => G.dist w x = j-1
    have down : #(N.filter near) = 1 := CageEvenLayers.unique_down conn hg
      (j := j-1) (show G.dist u x = j-1+1 by change j = _; omega) (by omega)
    have up : #(N.filter (fun w => ¬ near w)) = d-1 := by
      have := card_filter_add_card_filter_not (s := N) near
      omega
    rw [radial, ite_eq_right zero, ite_eq_right last,
        ← sum_filter_add_sum_filter_not N near (fun w => radial d k t (G.dist w x))]
    have lows (w : Fin n) (hw : w ∈ N.filter near) : G.dist w x = j-1 := (mem_filter.mp hw).2
    have highs (w : Fin n) (hw : w ∈ N.filter (fun w => ¬ near w)) : G.dist w x = j+1 := by
      obtain ⟨hn, no⟩ := mem_filter.mp hw
      change G.dist w x ≠ j-1 at no
      have := edges w hn; omega
    simp [sum_congr rfl (fun w hw => congrArg (radial d k t) (lows w hw)),
          sum_congr rfl (fun w hw => congrArg (radial d k t) (highs w hw)), down, up]

/-- The trace of a prime power in characteristic `p` agrees with the trace
of the base matrix. This tests the putative distance layers using only
natural-number arithmetic. -/
theorem trace_test (reg : ∀ w, G.degree w = d) (hd : 0 < d) (hk : 2 ≤ k)
    (hg : G.egirth = 2 * (k : ℕ∞))
    (ord : n = 2 * (1 + (d - 1) * ∑ j ∈ range (k - 1), (d - 1) ^ j))
    (p t : ℕ) [Fact (Nat.Prime p)] :
    (n * radial d k (t*p) 0 : ℕ) ≡ n * radial d k t 0 [MOD p] := by
  let f := Nat.castRingHom (ZMod p)
  let A := G.adjMatrix ℕ
  have tr (i : ℕ) : (A ^ i).trace = n * radial d k i 0 := by
    simp [Matrix.trace, Matrix.diag, A, walk_count G reg hd hk hg ord]
  have mapped (i : ℕ) : (f.mapMatrix (A ^ i)).trace = f (n * radial d k i 0) := by
    rw [← tr]; exact (AddMonoidHom.map_trace f (A ^ i)).symm
  have frob := ZMod.trace_pow_card (p := p) (f.mapMatrix (A ^ t))
  rw [← map_pow, ← pow_mul, mapped, mapped, ZMod.pow_card] at frob
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp frob

/-- The cubic even-Moore order 62 is incompatible with the ten-step trace;
the handshake lemma then excludes order 63. -/
theorem lower_3_10 : Cage.LowerBound 3 10 64 := by
  apply CageMooreDiameter.round_odd (by decide : Odd 3) (by decide : Odd 63)
  intro n hn G hG
  classical
  by_cases small : n < 62
  · exact MooreBound.lower_3_10 n small G hG
  have ord : n = 62 := by omega
  have reg (v : Fin n) : G.degree v = 3 := by
    rw [← hG.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := trace_test G reg (by decide) (by decide : 2 ≤ 5) hG.2 (ord.trans (by decide)) 5 2
  rw [ord] at h
  exact (by decide : ¬ (62 * radial 3 5 (2*5) 0 ≡ 62 * radial 3 5 2 0 [MOD 5])) h

end LeapsInBounds.Proofs.CageDecagon
