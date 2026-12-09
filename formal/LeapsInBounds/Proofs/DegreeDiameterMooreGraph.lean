module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import LeapsInBounds.Proofs.DegreeDiameterMoorePoly
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# The structure of a graph of maximum degree `d`, diameter `k` and Moore order

Around a vertex `v`, let `L j` be the vertices at distance `j` from `v`. Each vertex
of `L (j+1)` has a neighbor in `L j`, and each vertex of `L j`, for `j ≥ 1`, has a
neighbor in `L (j-1)`, so it has at most `d - 1` neighbors in `L (j+1)`. Hence
`|L 1| ≤ deg v` and `|L (j+1)| ≤ (d-1) |L j|`. If the graph has
`1 + d (1 + (d-1) + ... + (d-1)^(k-1))` vertices, all these are equalities, and then:
every vertex has degree `d`; a vertex of `L j`, `1 ≤ j ≤ k`, has exactly one neighbor
in `L (j-1)`; and a vertex of `L j`, `1 ≤ j ≤ k-1`, has `d - 1` neighbors in `L (j+1)`
and none in `L j`.

The same counting shows that a graph with more than `M - S` vertices, where
`S = 1 + (d-1) + ... + (d-1)^(k-1)` and `M = 1 + d S`, is `d`-regular (`degree_eq`).

In a graph of Moore order, the distance-`i` matrices `Aᵢ` satisfy
`A Aᵢ = A_{i+1} + wᵢ A_{i-1}` for `1 ≤ i < k` (`adj_mul_distMat`), so `Aᵢ = Gp d i (A)` for
`i ≤ k` (`aeval_Gp`). As `∑_{i ≤ k} Aᵢ` is the all-ones matrix, `A` is a root of
`(X - d) ∑_{i ≤ k} Gp d i` (`aeval_moore_poly`), and `tr(Aᵃ) = n · cf d a 0` for `a ≤ k`
(`trace_adj_pow`).
-/

public section

namespace LeapsInBounds.Proofs.DegreeDiameterDamerell

open SimpleGraph Finset Polynomial

variable {V : Type*} {G : SimpleGraph V} {d k : ℕ}

/-! ### Distances -/

/-- A neighbor of `u` is as far from `v` as `u`, one step farther, or one step nearer. -/
lemma nbr_dist (u v w : V) (h : G.Adj u w) :
    G.dist w v = G.dist u v ∨ G.dist w v = G.dist u v + 1 ∨ G.dist w v = G.dist u v - 1 := by
  rw [dist_comm (u := w), dist_comm (u := u)]
  exact h.diff_dist_adj

/-- A vertex at distance `j + 1` has a neighbor at distance `j`. -/
lemma exists_down (hconn : G.Connected) {u v : V} {j : ℕ} (hu : G.dist u v = j + 1) :
    ∃ w, G.Adj u w ∧ G.dist w v = j := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  cases p with
  | nil => simp at hu
  | @cons _ w _ h q =>
    refine ⟨w, h, ?_⟩
    rw [Walk.length_cons] at hp
    have h1 : G.dist w v ≤ q.length := dist_le q
    have h2 : G.dist u v ≤ G.dist u w + G.dist w v := hconn.dist_triangle
    have h3 : G.dist u w = 1 := dist_eq_one_iff_adj.mpr h
    omega

lemma distMat_zero [DecidableEq V] (hconn : G.Connected) :
    (Matrix.of fun x y => if G.dist x y = 0 then (1 : ℝ) else 0) = 1 := by
  ext u v
  simp [Matrix.one_apply, hconn.dist_eq_zero_iff]

lemma distMat_one [DecidableRel G.Adj] :
    (Matrix.of fun x y => if G.dist x y = 1 then (1 : ℝ) else 0) = G.adjMatrix ℝ := by
  ext u v
  simp [dist_eq_one_iff_adj, adjMatrix_apply]

lemma sum_distMat (hdiam : ∀ u v, G.dist u v ≤ k) :
    ∑ i ∈ range (k + 1), (Matrix.of fun x y => if G.dist x y = i then (1 : ℝ) else 0) =
      Matrix.of fun _ _ => 1 := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.of_apply, sum_ite_eq, mem_range]
  rw [ite_eq_left (by have := hdiam u v; omega)]

lemma card_three_filters (s : Finset V) (g : V → ℕ) {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    #(s.filter (g · = a)) + #(s.filter (g · = b)) + #(s.filter (g · = c)) ≤ #s := by
  rw [card_filter, card_filter, card_filter, card_eq_sum_ones, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  split_ifs <;> omega

/-! ### Layers around a vertex -/

variable [Fintype V]

variable (G) in
/-- The vertices at distance `j` from `v`. -/
noncomputable def layer (v : V) (j : ℕ) : Finset V := univ.filter fun u => G.dist u v = j

lemma mem_layer {v u : V} {j : ℕ} : u ∈ layer G v j ↔ G.dist u v = j := by simp [layer]

lemma layer_zero (hconn : G.Connected) (v : V) : layer G v 0 = {v} := by
  ext u; simp [mem_layer, hconn.dist_eq_zero_iff]

lemma sum_layers (hconn : G.Connected) (hdiam : ∀ u v, G.dist u v ≤ k) (v : V) :
    1 + ∑ j ∈ range k, #(layer G v (j + 1)) = Fintype.card V := by
  have h : ∑ j ∈ range (k + 1), #(layer G v j) = Fintype.card V := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun u => G.dist u v) (t := range (k + 1))]
    · rfl
    · intro u _; simp only [coe_range, Set.mem_Iio]; have := hdiam u v; omega
  rw [← h, sum_range_succ', layer_zero hconn, card_singleton, add_comm]

variable [DecidableRel G.Adj]

/-- Neighbors of `u` in `layer v j`. -/
noncomputable def nbrIn (u v : V) (j : ℕ) : Finset V :=
  (G.neighborFinset u).filter fun w => G.dist w v = j

lemma mem_nbrIn {u v w : V} {j : ℕ} : w ∈ nbrIn (G := G) u v j ↔ G.Adj u w ∧ G.dist w v = j := by
  simp [nbrIn]

lemma layer_one (v : V) : layer G v 1 = G.neighborFinset v := by
  ext u; simp [mem_layer, dist_eq_one_iff_adj, G.adj_comm]

lemma one_le_card_down (hconn : G.Connected) {v w : V} {j : ℕ} (hw : w ∈ layer G v (j + 1)) :
    1 ≤ #(nbrIn (G := G) w v j) := by
  obtain ⟨x, hx, hxd⟩ := exists_down hconn (mem_layer.mp hw)
  exact card_pos.mpr ⟨x, mem_nbrIn.mpr ⟨hx, hxd⟩⟩

lemma card_up_add_down_add_same {u v : V} {j : ℕ} (hj : 1 ≤ j) :
    #(nbrIn (G := G) u v (j + 1)) + #(nbrIn (G := G) u v (j - 1)) + #(nbrIn (G := G) u v j) ≤
      G.degree u := by
  rw [← card_neighborFinset_eq_degree]
  exact card_three_filters _ _ (by omega) (by omega) (by omega)

/-- Edges between consecutive layers, counted from both sides. -/
lemma sum_down_eq_sum_up (v : V) (j : ℕ) :
    ∑ w ∈ layer G v (j + 1), #(nbrIn (G := G) w v j) =
      ∑ u ∈ layer G v j, #(nbrIn (G := G) u v (j + 1)) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := layer G v j)
    (t := layer G v (j + 1)) (r := G.Adj)
  have e1 : ∀ u ∈ layer G v j, bipartiteAbove G.Adj (layer G v (j + 1)) u =
      nbrIn (G := G) u v (j + 1) := by
    intro u _; ext w; simp [bipartiteAbove, mem_nbrIn, mem_layer, and_comm]
  have e2 : ∀ w ∈ layer G v (j + 1), bipartiteBelow G.Adj (layer G v j) w =
      nbrIn (G := G) w v j := by
    intro w _; ext u; simp [bipartiteBelow, mem_nbrIn, mem_layer, and_comm, G.adj_comm]
  rw [sum_congr rfl (fun u hu => congrArg card (e1 u hu)),
    sum_congr rfl (fun w hw => congrArg card (e2 w hw))] at h
  exact h.symm

lemma adj_mul_distMat_apply (i : ℕ) (u v : V) :
    (G.adjMatrix ℝ * Matrix.of fun x y => if G.dist x y = i then (1 : ℝ) else 0) u v =
      #(nbrIn (G := G) u v i) := by
  rw [adjMatrix_mul_apply]
  simp [nbrIn, sum_boole]

/-! ### Counting at Moore order -/

section Moore

variable (hconn : G.Connected) (hdeg : ∀ w, G.degree w ≤ d) (hdiam : ∀ u v, G.dist u v ≤ k)
include hconn hdeg

lemma card_up_le {v u : V} {j : ℕ} (hj : 1 ≤ j) (hu : u ∈ layer G v j) :
    #(nbrIn (G := G) u v (j + 1)) ≤ d - 1 := by
  have h1 := card_up_add_down_add_same (G := G) (u := u) (v := v) hj
  have hu' : u ∈ layer G v (j - 1 + 1) := by rw [show j - 1 + 1 = j by omega]; exact hu
  have h2 := one_le_card_down hconn hu'
  have := hdeg u
  omega

lemma card_layer_succ_le (v : V) {j : ℕ} (hj : 1 ≤ j) :
    #(layer G v (j + 1)) ≤ (d - 1) * #(layer G v j) := by
  calc #(layer G v (j + 1)) = ∑ _w ∈ layer G v (j + 1), 1 := by simp
    _ ≤ ∑ w ∈ layer G v (j + 1), #(nbrIn (G := G) w v j) :=
        sum_le_sum fun w hw => one_le_card_down hconn hw
    _ = ∑ u ∈ layer G v j, #(nbrIn (G := G) u v (j + 1)) := sum_down_eq_sum_up v j
    _ ≤ ∑ _u ∈ layer G v j, (d - 1) := sum_le_sum fun u hu => card_up_le hconn hdeg hj hu
    _ = (d - 1) * #(layer G v j) := by rw [sum_const, smul_eq_mul, mul_comm]

lemma card_layer_le (v : V) (j : ℕ) : #(layer G v (j + 1)) ≤ G.degree v * (d - 1) ^ j := by
  induction j with
  | zero => rw [layer_one, card_neighborFinset_eq_degree]; simp
  | succ j ih =>
    calc _ ≤ (d - 1) * #(layer G v (j + 1)) := card_layer_succ_le hconn hdeg v (by omega)
      _ ≤ (d - 1) * (G.degree v * (d - 1) ^ j) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

include hdiam

lemma card_le_of_degree (v : V) :
    Fintype.card V ≤ 1 + G.degree v * ∑ j ∈ range k, (d - 1) ^ j := by
  rw [← sum_layers hconn hdiam v, mul_sum]
  exact Nat.add_le_add_left (sum_le_sum fun j _ => card_layer_le hconn hdeg v j) 1

/-- If the order is more than `M - S`, where `S = 1 + (d-1) + ... + (d-1)^(k-1)` and
`M = 1 + d S` is the Moore bound, every vertex has degree `d`: a vertex of smaller degree
would leave out at least `S` of the `M` vertices. -/
lemma degree_eq (hcard : 1 + d * ∑ j ∈ range k, (d - 1) ^ j <
      Fintype.card V + ∑ j ∈ range k, (d - 1) ^ j) (v : V) : G.degree v = d := by
  have h1 := card_le_of_degree hconn hdeg hdiam v
  have h2 := hdeg v
  by_contra hne
  have hd0 : d ≠ 0 := by omega
  have h3 : G.degree v * ∑ j ∈ range k, (d - 1) ^ j ≤ (d - 1) * ∑ j ∈ range k, (d - 1) ^ j :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : (d - 1) * ∑ j ∈ range k, (d - 1) ^ j + ∑ j ∈ range k, (d - 1) ^ j =
      d * ∑ j ∈ range k, (d - 1) ^ j := by
    rw [← Nat.succ_mul]; congr 1; omega
  omega

variable (hcard : Fintype.card V = 1 + d * ∑ j ∈ range k, (d - 1) ^ j)
include hcard

lemma degree_eq_of_moore (hk : 1 ≤ k) (v : V) : G.degree v = d := by
  refine degree_eq hconn hdeg hdiam ?_ v
  have : 1 ≤ ∑ j ∈ range k, (d - 1) ^ j :=
    calc 1 = (d - 1) ^ 0 := by simp
      _ ≤ _ := single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  omega

lemma card_layer_eq (v : V) {j : ℕ} (hj : j < k) :
    #(layer G v (j + 1)) = d * (d - 1) ^ j := by
  have hle : ∀ j ∈ range k, #(layer G v (j + 1)) ≤ d * (d - 1) ^ j := fun j _ => by
    have := card_layer_le hconn hdeg v j
    rwa [degree_eq_of_moore hconn hdeg hdiam hcard (by omega)] at this
  have hsum : ∑ j ∈ range k, #(layer G v (j + 1)) = ∑ j ∈ range k, d * (d - 1) ^ j := by
    have := sum_layers hconn hdiam v
    rw [← mul_sum]; omega
  exact (sum_eq_sum_iff_of_le hle).mp hsum j (mem_range.mpr hj)

/-- In a graph of Moore order, a vertex at distance `j + 1 ≤ k` from `v` has exactly one
neighbor at distance `j`, and a vertex at distance `j` with `1 ≤ j < k` has `d - 1`
neighbors at distance `j + 1`. -/
lemma card_down_eq_one_and_card_up (v : V) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < k) :
    (∀ w ∈ layer G v (j + 1), #(nbrIn (G := G) w v j) = 1) ∧
      ∀ u ∈ layer G v j, #(nbrIn (G := G) u v (j + 1)) = d - 1 := by
  have e1 := card_layer_eq hconn hdeg hdiam hcard v hj
  have e0 := card_layer_eq hconn hdeg hdiam hcard v (j := j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at e0
  have hlay : #(layer G v (j + 1)) = (d - 1) * #(layer G v j) := by
    rw [e1, e0, ← mul_assoc, mul_comm (d - 1) d, mul_assoc, ← pow_succ']
    congr 2; omega
  have hA : ∀ w ∈ layer G v (j + 1), 1 ≤ #(nbrIn (G := G) w v j) :=
    fun w hw => one_le_card_down hconn hw
  have hB : ∀ u ∈ layer G v j, #(nbrIn (G := G) u v (j + 1)) ≤ d - 1 :=
    fun u hu => card_up_le hconn hdeg hj1 hu
  have sA : ∑ _w ∈ layer G v (j + 1), 1 ≤ ∑ w ∈ layer G v (j + 1), #(nbrIn (G := G) w v j) :=
    sum_le_sum hA
  have sB : ∑ u ∈ layer G v j, #(nbrIn (G := G) u v (j + 1)) ≤ ∑ _u ∈ layer G v j, (d - 1) :=
    sum_le_sum hB
  have hmid := sum_down_eq_sum_up (G := G) v j
  simp only [sum_const, smul_eq_mul, mul_one] at sA sB
  constructor
  · have : ∑ _w ∈ layer G v (j + 1), 1 = ∑ w ∈ layer G v (j + 1), #(nbrIn (G := G) w v j) := by
      simp only [sum_const, smul_eq_mul, mul_one]
      rw [mul_comm] at sB; omega
    intro w hw
    exact ((sum_eq_sum_iff_of_le hA).mp this w hw).symm
  · have : ∑ u ∈ layer G v j, #(nbrIn (G := G) u v (j + 1)) = ∑ _u ∈ layer G v j, (d - 1) := by
      simp only [sum_const, smul_eq_mul]
      rw [mul_comm] at sB ⊢; omega
    exact (sum_eq_sum_iff_of_le hB).mp this

/-- In a graph of Moore order, the number of neighbors of `u` at distance `i` from `v`,
for `1 ≤ i < k`, depends only on the distance from `u` to `v`. -/
lemma card_nbrIn (u v : V) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < k) :
    #(nbrIn (G := G) u v i) = (if G.dist u v = i + 1 then 1 else 0) +
      (if G.dist u v + 1 = i then (if i = 1 then d else d - 1) else 0) := by
  set j := G.dist u v with hj
  have hu : u ∈ layer G v j := mem_layer.mpr rfl
  by_cases h1 : j = i + 1
  · have := (card_down_eq_one_and_card_up hconn hdeg hdiam hcard v hi1 hi).1 u
      (by rw [← h1]; exact hu)
    rw [this, ite_eq_left h1, ite_eq_right (by omega)]
  by_cases h2 : j = i
  · have hup := (card_down_eq_one_and_card_up hconn hdeg hdiam hcard v hi1 hi).2 u
      (by rw [← h2]; exact hu)
    have h3 := card_up_add_down_add_same (G := G) (u := u) (v := v) hi1
    have hu' : u ∈ layer G v (i - 1 + 1) := by rw [show i - 1 + 1 = i by omega, ← h2]; exact hu
    have h4 := one_le_card_down hconn hu'
    have h5 := degree_eq_of_moore hconn hdeg hdiam hcard (by omega) u
    rw [ite_eq_right h1, ite_eq_right (by omega)]
    omega
  by_cases h3 : j + 1 = i
  · rw [ite_eq_right h1, ite_eq_left h3]
    by_cases h0 : j = 0
    · have huv : u = v := (hconn.dist_eq_zero_iff).mp (by omega)
      subst huv
      rw [ite_eq_left (by omega)]
      have : nbrIn (G := G) u u i = G.neighborFinset u := by
        ext w; simp [mem_nbrIn, ← h3, h0, dist_eq_one_iff_adj, G.adj_comm]
      rw [this, card_neighborFinset_eq_degree,
        degree_eq_of_moore hconn hdeg hdiam hcard (by omega) u, zero_add]
    · rw [ite_eq_right (by omega), ← h3, zero_add]
      exact (card_down_eq_one_and_card_up hconn hdeg hdiam hcard v (j := j) (by omega)
        (by omega)).2 u hu
  · rw [ite_eq_right h1, ite_eq_right h3, card_eq_zero]
    ext w
    simp only [mem_nbrIn, notMem_empty, iff_false, not_and]
    intro hw hwi
    rcases nbr_dist u v w hw with h | h | h <;> omega

/-! ### Distance matrices -/

lemma adj_mul_distMat (hd : 1 ≤ d) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < k) :
    G.adjMatrix ℝ * (Matrix.of fun x y => if G.dist x y = i then (1 : ℝ) else 0) =
      (Matrix.of fun x y => if G.dist x y = i + 1 then (1 : ℝ) else 0) +
        (wt d i : ℝ) • Matrix.of fun x y => if G.dist x y = i - 1 then (1 : ℝ) else 0 := by
  ext u v
  rw [adj_mul_distMat_apply, card_nbrIn hconn hdeg hdiam hcard u v hi1 hi]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rcases i with _ | i
  · simp only [wt, zero_add]
    split_ifs <;> first | omega | push_cast; ring
  · simp only [wt, add_tsub_cancel_right]
    split_ifs <;> first | omega | (push_cast [Nat.cast_sub hd]; ring)

lemma adj_mul_ones (hk : 1 ≤ k) :
    G.adjMatrix ℝ * (Matrix.of fun _ _ => (1 : ℝ)) = (d : ℝ) • Matrix.of fun _ _ => 1 := by
  ext u v
  rw [adjMatrix_mul_apply]
  simp [degree_eq_of_moore hconn hdeg hdiam hcard hk u]

variable [DecidableEq V]

lemma aeval_Gp (hd : 1 ≤ d) : ∀ i, i ≤ k →
    aeval (G.adjMatrix ℝ) (Gp d i) = Matrix.of fun x y => if G.dist x y = i then (1 : ℝ) else 0
  | 0, _ => by simp [Gp, distMat_zero hconn]
  | 1, _ => by rw [Gp, aeval_X, distMat_one]
  | i + 2, h => by
    rw [Gp, map_sub, map_mul, map_mul, aeval_X, aeval_C, aeval_Gp hd (i + 1) (by omega),
      aeval_Gp hd i (by omega),
      adj_mul_distMat hconn hdeg hdiam hcard hd (i := i + 1) (by omega) (by omega),
      Algebra.algebraMap_eq_smul_one]
    simp

/-- The adjacency matrix is a root of `(X - d) ∑_{i ≤ k} Gp d i`. -/
theorem aeval_moore_poly (hd : 1 ≤ d) (hk : 1 ≤ k) :
    aeval (G.adjMatrix ℝ) ((X - C (d : ℝ)) * ∑ i ∈ range (k + 1), Gp d i) = 0 := by
  rw [map_mul, map_sum, sum_congr rfl fun i hi => aeval_Gp hconn hdeg hdiam hcard hd i
    (by have := mem_range.mp hi; omega), sum_distMat hdiam, map_sub, aeval_X, aeval_C, sub_mul,
    adj_mul_ones hconn hdeg hdiam hcard hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, sub_self]

/-- `tr(Aᵃ) = n · cf d a 0` for `a ≤ k`: of the matrices `Aᵢ`, only `A₀ = 1` has a nonzero
trace. -/
theorem trace_adj_pow (hd : 1 ≤ d) {a : ℕ} (ha : a ≤ k) :
    ((G.adjMatrix ℝ) ^ a).trace = Fintype.card V * (cf d a 0 : ℝ) := by
  have h := congrArg (aeval (G.adjMatrix ℝ)) (X_pow_eq d a (a + 1) (by omega))
  rw [map_pow, aeval_X, map_sum] at h
  rw [h, Matrix.trace_sum, sum_eq_single 0]
  · rw [map_mul, aeval_C, aeval_Gp hconn hdeg hdiam hcard hd 0 (by omega),
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.trace_smul]
    simp [Matrix.trace, mul_comm]
  · intro i hi hi0
    rw [map_mul, aeval_C, aeval_Gp hconn hdeg hdiam hcard hd i
      (by have := mem_range.mp hi; omega), Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.trace_smul]
    simp [Matrix.trace, Ne.symm hi0]
  · simp

end Moore

end LeapsInBounds.Proofs.DegreeDiameterDamerell
