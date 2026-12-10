module

public import LeapsInBounds.Proofs.DegreeDiameterMoore
public import Mathlib.Data.Nat.Prime.Defs
import LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# Prime traces of Moore graphs

At Moore equality the numbers of walks between two vertices depend only
on their distance. At the final distance layer one edge points down,
while all the other edges stay in that layer. The diagonal walk count
times the order must be divisible by the length whenever the length
is prime.
-/

namespace LeapsInBounds.Proofs.DegreeDiameterMooreWalkTrace

open SimpleGraph Finset Matrix DegreeDiameterDamerell

/-- Number of walks of length `t` from distance `j` to a specified vertex. -/
public def radial (d k : ℕ) : ℕ → ℕ → ℕ
  | 0,j => if j = 0 then 1 else 0
  | t+1,0 => d * radial d k t 1
  | t+1,j+1 => radial d k t j + (d-1)*radial d k t (min k (j+2))

private theorem count {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (conn : G.Connected) (deg : ∀ i, G.degree i ≤ d) (diam : ∀ i j, G.dist i j ≤ k)
    (card : Fintype.card (Fin n) = 1+d*∑ j ∈ range k, (d-1)^j) (hk : 2 ≤ k)
    (t : ℕ) (u v : Fin n) : (G.adjMatrix ℕ ^ t) u v = radial d k t (G.dist u v) := by
  classical
  have reg := degree_eq_of_moore conn deg diam card (by omega)
  induction t generalizing u with
  | zero => simp [radial,Matrix.one_apply,conn.dist_eq_zero_iff]
  | succ t ih =>
    rw [pow_succ',G.adjMatrix_mul_apply]
    simp only [ih]
    let N := G.neighborFinset u
    have size : #N = d := (G.card_neighborFinset_eq_degree u).trans (reg u)
    generalize hj : G.dist u v = j
    cases j with
    | zero =>
      have uv := conn.dist_eq_zero_iff.mp hj
      have all (w : Fin n) (hw : w ∈ N) : G.dist w v = 1 := by
        exact dist_eq_one_iff_adj.mpr (uv ▸ ((G.mem_neighborFinset u w).mp hw).symm)
      rw [radial]
      change (∑ w ∈ N, _) = _
      simp [sum_congr rfl fun w hw => congrArg (radial d k t) (all w hw),size]
    | succ j =>
      let down := fun w => G.dist w v = j
      have hdown : #(N.filter down) = 1 := by
        have eqf : N.filter down = nbrIn (G := G) u v j := by
          ext w; simp [N,down,mem_nbrIn]
        rw [eqf]
        by_cases z : j = 0
        · subst j
          have edge := dist_eq_one_iff_adj.mp hj
          have eq : nbrIn (G := G) u v 0 = {v} := by
            ext w
            simp [mem_nbrIn,conn.dist_eq_zero_iff]
            rintro rfl; exact edge
          simp [eq]
        · exact (card_down_eq_one_and_card_up conn deg diam card v (j := j) (by omega)
            (by have := diam u v; omega)).1 u (mem_layer.mpr hj)
      have hrest := card_filter_add_card_filter_not (s := N) down
      have hother : #(N.filter fun w => ¬ down w) = d-1 := by omega
      have rest (w : Fin n) (hw : w ∈ N.filter fun w => ¬down w) :
          G.dist w v = min k (j+2) := by
        obtain ⟨mem,notdown⟩ := mem_filter.mp hw
        have edge := (G.mem_neighborFinset u w).mp mem
        change G.dist w v ≠ j at notdown
        have possibilities := nbr_dist u v w edge
        have top := diam w v
        by_cases final : j+1 = k
        · omega
        · have middle : j+1 < k := by have := diam u v; omega
          have none := card_nbrIn conn deg diam card u v (i := j+1) (by omega) middle
          simp [hj] at none
          have ne : G.dist w v ≠ j+1 := by
            intro eq
            have mem' := mem_nbrIn.mpr (show G.Adj u w ∧ G.dist w v = j+1 from ⟨edge,eq⟩)
            exact (Finset.notMem_empty w) (none ▸ mem')
          omega
      rw [radial]
      change (∑ w ∈ N, _) = _
      rw [← sum_filter_add_sum_filter_not N down]
      have lo (w : Fin n) (hw : w ∈ N.filter down) : G.dist w v = j := (mem_filter.mp hw).2
      simp [sum_congr rfl fun w hw => congrArg (radial d k t) (lo w hw),
        sum_congr rfl fun w hw => congrArg (radial d k t) (rest w hw),hdown,hother]

/-- A nonzero prime trace residue excludes equality in the Moore bound. -/
public theorem upper_of_residue (d k p : ℕ) (hk : 2 ≤ k) (prime : Nat.Prime p)
    (obstruction : ¬ p ∣ (1+d*∑ j ∈ range k, (d-1)^j)*radial d k p 0) :
    DegreeDiameter.UpperBound d k (d*∑ j ∈ range k, (d-1)^j) := by
  intro n G spec
  classical
  by_contra! h
  have bound := DegreeDiameterMoore.upper d k n G spec
  have order : n = 1+d*∑ j ∈ range k, (d-1)^j := by omega
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have deg (i : Fin n) : G.degree i ≤ d := by
    refine le_trans (le_of_eq ?_) (spec.1 i)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have conn : G.Connected := ⟨fun u v => (spec.2 u v).choose.reachable⟩
  have diam (u v : Fin n) : G.dist u v ≤ k := by
    obtain ⟨w,hw⟩ := spec.2 u v
    exact (dist_le w).trans hw
  have diag (i : Fin n) : (G.adjMatrix ℕ ^ p) i i = radial d k p 0 := by
    simpa using count G conn deg diam ((Fintype.card_fin n).trans order) hk p i i
  have tr : (G.adjMatrix ℕ ^ p).trace = n*radial d k p 0 := by simp [Matrix.trace,Matrix.diag,diag]
  let f := Nat.castRingHom (ZMod p)
  have : Fact (Nat.Prime p) := ⟨prime⟩
  have h0 : (f.mapMatrix (G.adjMatrix ℕ)).trace = 0 := by
    change ((G.adjMatrix ℕ).map f).trace = 0
    rw [← AddMonoidHom.map_trace,G.trace_adjMatrix ℕ,map_zero]
  have hp := ZMod.trace_pow_card (p := p) (f.mapMatrix (G.adjMatrix ℕ))
  rw [← map_pow,h0,zero_pow prime.ne_zero] at hp
  change ((G.adjMatrix ℕ ^ p).map f).trace = 0 at hp
  rw [← AddMonoidHom.map_trace,tr] at hp
  exact obstruction (order ▸ (ZMod.natCast_eq_zero_iff _ _).mp hp)

public theorem upper_four_four : DegreeDiameter.UpperBound 4 4 160 :=
  upper_of_residue 4 4 11 (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.DegreeDiameterMooreWalkTrace
