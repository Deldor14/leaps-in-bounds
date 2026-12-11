module

public import LeapsInBounds.Statements.Cage
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import all LeapsInBounds.Proofs.MooreBound
import all LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# Counting walks of prime length at small odd-girth excess

Split a closed walk of length `2*k+1` at its middle edge. Both endpoints
of that edge must be in the outer layer of the radius-`k` ball, and
their paths to the center are unique. At excess zero or one the number
of such edges is fixed by the degree, radius and order.
-/

namespace LeapsInBounds.Proofs.CagePrimeGirth

open SimpleGraph Finset Matrix DegreeDiameterDamerell
open MooreBound (starts paths card_starts sum_card_paths mem_paths eq_of_isPath eq_snd)
variable {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The order of the radius-`k` Moore tree with regular degree `d`. -/
public def moore (d k : ℕ) := 1+d*∑ j ∈ range k, (d-1)^j

lemma cover (hk : 1 ≤ k) (reg : ∀ i, G.degree i = d) (girth : G.egirth = 2*k+1) (v : Fin n) :
    moore d k ≤ #(starts G v ∅ k) := by
  have hc := sum_card_paths reg (v := v) (F := ∅) (by simp) (by simp) (D := k)
    (by rw [girth]; norm_cast; omega)
  rw [← card_starts (by rw [girth]; norm_cast; omega)] at hc
  simpa [moore] using hc

lemma connected [Nonempty (Fin n)] (hk : 1 ≤ k) (reg : ∀ i, G.degree i = d)
    (girth : G.egirth = 2*k+1) (small : n < 2*moore d k) : G.Connected := by
  constructor
  intro u v
  have mem {a b : Fin n} (h : a ∈ starts G b ∅ k) : G.Reachable a b := by
    simp only [starts,mem_image,mem_biUnion,mem_range] at h
    obtain ⟨⟨w,p⟩,-,rfl⟩ := h
    exact p.reachable
  by_contra h
  have dis : Disjoint (starts G u ∅ k) (starts G v ∅ k) :=
    Finset.disjoint_left.mpr fun _ hu hv => h ((mem hu).symm.trans (mem hv))
  have le := card_le_univ (starts G u ∅ k ∪ starts G v ∅ k)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at le
  have := cover G hk reg girth u
  have := cover G hk reg girth v
  omega

omit [DecidableRel G.Adj] in
lemma short_path {u v : Fin n} (girth : G.egirth = 2*k+1) (p : G.Walk u v)
    (hp : p.IsPath) (len : p.length ≤ k) : G.dist u v = p.length := by
  obtain ⟨s,hs,eq⟩ := p.reachable.exists_path_of_dist
  have le := dist_le p
  have same := eq_of_isPath (n := 2*k) (by rw [girth]; norm_cast; omega) hp hs (by omega)
  simpa [same] using eq.symm

omit [DecidableRel G.Adj] in
lemma parent {u v : Fin n} (conn : G.Connected) (girth : G.egirth = 2*k+1)
    {j : ℕ} (dist : G.dist u v = j+1) (hj : j < k) :
    ∃ a, G.Adj u a ∧ G.dist a v = j ∧
      ∀ w, G.Adj u w → G.dist w v = j → w = a := by
  obtain ⟨a,ha,da⟩ := exists_down conn dist
  obtain ⟨pa,hpa,la⟩ := conn.exists_path_of_dist a v
  refine ⟨a,ha,da,?_⟩
  intro w hw dw
  obtain ⟨pw,hpw,lw⟩ := conn.exists_path_of_dist w v
  have aw : (pw.cons hw).length = G.dist u v := by simp [lw,dw,dist]
  have aa : (pa.cons ha).length = G.dist u v := by simp [la,da,dist]
  have same := eq_of_isPath (n := 2*k) (by rw [girth]; norm_cast; omega)
    ((pw.cons hw).isPath_of_length_eq_dist aw) ((pa.cons ha).isPath_of_length_eq_dist aa) (by omega)
  simpa using congrArg Walk.snd same

omit [DecidableRel G.Adj] in
lemma branches {u v : Fin n} (conn : G.Connected) (girth : G.egirth = 2*k+1)
    {j : ℕ} (dist : G.dist u v = j+1) (hj : j+1 < k) :
    ∃ a, G.Adj u a ∧ G.dist a v = j ∧
      ∀ w, G.Adj u w → w ≠ a → G.dist w v = j+2 := by
  obtain ⟨p,hp,len⟩ := conn.exists_path_of_dist u v
  cases p with
  | nil => simp at dist
  | @cons _ a _ ha p =>
    have lp : p.length = j := by simp at len; omega
    have da : G.dist a v = j := by
      have := short_path G girth p ((Walk.cons_isPath_iff _ _).mp hp).1 (by omega)
      omega
    refine ⟨a,ha,da,?_⟩
    intro w hw hwa
    have miss : w ∉ (p.cons ha).support := by
      intro hw'
      have eq := eq_snd (F := (∅ : Finset (Fin n))) (fun _ h => by simp at h)
        (i := j+1) (by rw [girth]; norm_cast; omega) (p.cons ha) hp (by simp [lp])
        (by omega) (fun _ h => by simp at h) hw (Or.inl hw')
      exact hwa (by simpa using eq)
    have ext := short_path G girth ((p.cons ha).cons hw.symm)
      ((Walk.cons_isPath_iff _ _).mpr ⟨hp,miss⟩) (by simp [lp]; omega)
    simpa [lp,Nat.add_assoc] using ext

omit [DecidableRel G.Adj] in
private lemma different {u w v : Fin n} (conn : G.Connected) (girth : G.egirth = 2*k+1)
    (edge : G.Adj u w) (inside : G.dist u v < k) : G.dist u v ≠ G.dist w v := by
  by_cases uv : u = v
  · subst u; simp [dist_eq_one_iff_adj.mpr edge.symm]
  · have pos : 0 < G.dist u v := by
      by_contra! h
      exact uv (conn.dist_eq_zero_iff.mp (by omega))
    obtain ⟨j,dj⟩ : ∃ j, G.dist u v = j+1 := ⟨G.dist u v-1,by omega⟩
    obtain ⟨a,ha,da,rest⟩ := branches G conn girth dj (by omega)
    by_cases wa : w = a
    · subst w; omega
    · have := rest _ edge wa; omega

omit [DecidableRel G.Adj] in
private lemma parity {u v : Fin n} (conn : G.Connected) (girth : G.egirth = 2*k+1)
    (p : G.Walk u v) (short : p.length ≤ k) : G.dist u v % 2 = p.length % 2 := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    simp only [Walk.length_cons] at short ⊢
    have := ih (by omega)
    have le := dist_le p
    have ne := different G conn girth e.symm (by omega : G.dist w v < k)
    have step := nbr_dist w v u e.symm
    rcases step with h | h | h
    · omega
    · omega
    · by_cases zero : G.dist w v = 0 <;> omega

private abbrev A := G.adjMatrix ℕ

private lemma walk_support {u v : Fin n} (conn : G.Connected) (girth : G.egirth = 2*k+1)
    (pos : (A G^k) u v ≠ 0) : G.dist u v ≤ k ∧ G.dist u v % 2 = k % 2 := by
  classical
  rw [adjMatrix_pow_apply_eq_card_walk] at pos
  obtain ⟨⟨p,hp⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero pos)
  change p.length = k at hp
  exact ⟨hp ▸ dist_le p, hp ▸ parity G conn girth p hp.le⟩

private lemma top {u v : Fin n} (conn : G.Connected) (girth : G.egirth = 2*k+1)
    (eq : G.dist u v = k) : (A G^k) u v = 1 := by
  classical
  obtain ⟨p,hp,lp⟩ := conn.exists_path_of_dist u v
  rw [adjMatrix_pow_apply_eq_card_walk]
  let z : {w : G.Walk u v | w.length = k} := ⟨p,lp.trans eq⟩
  let : Unique {w : G.Walk u v | w.length = k} :=
    { default := z, uniq := fun ⟨w,hw⟩ => Subtype.ext (eq_of_isPath (n := 2*k)
        (by rw [girth]; norm_cast; omega) (w.isPath_of_length_eq_dist (hw.trans eq.symm)) hp (by
          change w.length = k at hw; change w.length + p.length ≤ 2*k; omega)) }
  exact Fintype.card_unique

/-- At the middle of a closed walk of length (2k+1), both endpoints of
the middle edge are in the outer layer. The two geodesics are unique. -/
private lemma middle {v u w : Fin n} (conn : G.Connected) (girth : G.egirth = 2*k+1)
    (edge : G.Adj u w) :
    (A G^k) v u*(A G^k) w v = if G.dist u v = k ∧ G.dist w v = k then 1 else 0 := by
  classical
  by_cases good : G.dist u v = k ∧ G.dist w v = k
  · rw [ite_eq_left good,top G conn girth ((dist_comm.trans good.1) : G.dist v u = k),
      top G conn girth good.2,one_mul]
  rw [ite_eq_right good]
  by_contra ne
  obtain ⟨hu,hw⟩ := mul_ne_zero_iff.mp ne
  have ⟨lu,pu⟩ := walk_support G conn girth hu
  rw [dist_comm (u := v) (v := u)] at lu pu
  have ⟨lw,pw⟩ := walk_support G conn girth hw
  have step := nbr_dist u v w edge
  have eq : G.dist u v = G.dist w v := by
    rcases step with h | h | h
    · omega
    · omega
    · by_cases zero : G.dist u v = 0 <;> omega
  have inner : G.dist u v < k := by omega
  exact different G conn girth edge inner eq

private lemma walk_count (conn : G.Connected) (girth : G.egirth = 2*k+1) (v : Fin n) :
    (A G^(2*k+1)) v v = ∑ u ∈ layer G v k, #(nbrIn (G := G) u v k) := by
  classical
  rw [show 2*k+1 = k+(1+k) by omega,pow_add,pow_add,pow_one,Matrix.mul_apply]
  have term (u : Fin n) : (A G^k) v u*(A G*A G^k) u v =
      (if G.dist u v = k then #(nbrIn (G := G) u v k) else 0) := by
    rw [adjMatrix_mul_apply,Finset.mul_sum]
    rw [sum_congr rfl fun w hw => middle G conn girth ((G.mem_neighborFinset u w).mp hw)]
    by_cases eq : G.dist u v = k <;> simp [eq,nbrIn,sum_boole]
  rw [sum_congr rfl fun u _ => term u]
  simp [layer,Finset.sum_filter]

private lemma down (conn : G.Connected) (girth : G.egirth = 2*k+1)
    {v u : Fin n} {j : ℕ} (hj : j < k) (hu : G.dist u v = j+1) :
    #(nbrIn (G := G) u v j) = 1 := by
  obtain ⟨a,ha,da,uniq⟩ := parent G conn girth hu hj
  apply card_eq_one.mpr
  use a
  ext w
  simp only [mem_nbrIn,mem_singleton]
  exact ⟨fun h => uniq _ h.1 h.2,fun h => h ▸ ⟨ha,da⟩⟩

private lemma up (conn : G.Connected) (reg : ∀ i, G.degree i = d) (girth : G.egirth = 2*k+1)
    {v u : Fin n} {j : ℕ} (hj : j+1 < k) (hu : G.dist u v = j+1) :
    #(nbrIn (G := G) u v (j+2)) = d-1 := by
  obtain ⟨a,ha,da,rest⟩ := branches G conn girth hu hj
  have eq : nbrIn (G := G) u v (j+2) = (G.neighborFinset u).erase a := by
    ext w
    simp only [mem_nbrIn,mem_erase,mem_neighborFinset]
    exact ⟨fun ⟨hw,dw⟩ => ⟨by rintro rfl; omega,hw⟩,fun ⟨ne,hw⟩ => ⟨hw,rest _ hw ne⟩⟩
  rw [eq,card_erase_of_mem ((G.mem_neighborFinset u a).mpr ha),card_neighborFinset_eq_degree,reg]

private lemma sizes (conn : G.Connected) (reg : ∀ i, G.degree i = d) (girth : G.egirth = 2*k+1)
    (v : Fin n) (j : ℕ) (hj : j < k) : #(layer G v (j+1)) = d*(d-1)^j := by
  induction j with
  | zero => simp [layer_one,reg]
  | succ j ih =>
    have h := sum_down_eq_sum_up (G := G) v (j+1)
    rw [sum_congr rfl (fun w hw => down G conn girth hj (mem_layer.mp hw)),
      sum_congr rfl (fun w hw => up G conn reg girth (by omega) (mem_layer.mp hw))] at h
    simpa [ih (by omega),pow_succ,Nat.mul_assoc] using h

private noncomputable def outside (v : Fin n) : Finset (Fin n) := univ.filter fun u => k < G.dist u v

private lemma outside_size (conn : G.Connected) (reg : ∀ i, G.degree i = d)
    (girth : G.egirth = 2*k+1) (v : Fin n) : moore d k + #(outside (k := k) G v) = n := by
  classical
  let L := univ.filter fun u => G.dist u v ≤ k
  have cnt : #L = ∑ i ∈ range (k+1), #(layer G v i) := by
    rw [card_eq_sum_card_fiberwise (f := fun u => G.dist u v) (s := L) (t := range (k+1))
      (by intro u hu; have h : G.dist u v ≤ k := (mem_filter.mp hu).2; exact mem_range.mpr (show G.dist u v < k+1 by omega))]
    apply sum_congr rfl
    intro i hi
    have eq : L.filter (fun u => G.dist u v = i) = layer G v i := by
      ext u
      simp only [L,mem_filter,mem_univ,true_and,mem_layer]
      have := mem_range.mp hi
      constructor
      · exact And.right
      · intro h; exact ⟨by omega,h⟩
    rw [eq]
  rw [sum_range_succ',layer_zero conn,card_singleton,
    sum_congr rfl fun j hj => sizes G conn reg girth v j (mem_range.mp hj),←mul_sum] at cnt
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun u => G.dist u v ≤ k)
  simp only [not_le,card_univ,Fintype.card_fin] at split
  change #L + #(outside (k := k) G v) = n at split
  unfold moore
  omega

private lemma boundary (conn : G.Connected) (reg : ∀ i, G.degree i = d) (hd : 0 < d)
    (girth : G.egirth = 2*k+1) (v : Fin n) (small : n ≤ moore d k + 1) :
    #(layer G v (k+1)) = #(outside (k := k) G v) ∧
      ∀ u ∈ layer G v (k+1), #(nbrIn (G := G) u v k) = d := by
  have cs := outside_size G conn reg girth v
  have unique := Finset.card_le_one.mp (show #(outside (k := k) G v) ≤ 1 by omega)
  have no {u w : Fin n} (far : k < G.dist u v) (e : G.Adj u w) : G.dist w v ≤ k := by
    by_contra! h
    exact e.ne (unique u (mem_filter.mpr ⟨mem_univ _,far⟩) w (mem_filter.mpr ⟨mem_univ _,h⟩))
  constructor
  · have eq : layer G v (k+1) = outside (k := k) G v := by
      ext u
      simp only [mem_layer,outside,mem_filter,mem_univ,true_and]
      refine ⟨by omega,fun far => ?_⟩
      have pos : 0 < #(G.neighborFinset u) := by simpa [reg] using hd
      obtain ⟨w,hw⟩ := card_pos.mp pos
      have e := (G.mem_neighborFinset u w).mp hw
      have := no far e
      have tr := conn.dist_triangle (u := u) (v := w) (w := v)
      rw [dist_eq_one_iff_adj.mpr e] at tr
      omega
    rw [eq]
  · intro u hu
    have dist := mem_layer.mp hu
    have eq : nbrIn (G := G) u v k = G.neighborFinset u := by
      ext w
      simp only [mem_nbrIn,mem_neighborFinset,and_iff_left_iff_imp]
      intro e
      have := no (by omega : k < G.dist u v) e
      have step := conn.dist_triangle (u := u) (v := w) (w := v)
      rw [dist_eq_one_iff_adj.mpr e] at step
      omega
    rw [eq,card_neighborFinset_eq_degree,reg]

private lemma outer_degree (conn : G.Connected) (reg : ∀ i, G.degree i = d)
    (girth : G.egirth = 2*k+1) (hk : 1 ≤ k) {u v : Fin n} (hu : G.dist u v = k) :
    #(nbrIn (G := G) u v k) + #(nbrIn (G := G) u v (k+1)) = d-1 := by
  classical
  have lower := down G conn girth (j := k-1) (by omega) (by omega : G.dist u v = k-1+1)
  have total : #(nbrIn (G := G) u v k) + #(nbrIn (G := G) u v (k+1)) +
      #(nbrIn (G := G) u v (k-1)) = d := by
    simp only [nbrIn,card_filter]
    rw [← sum_add_distrib,← sum_add_distrib,← reg u,← card_neighborFinset_eq_degree,card_eq_sum_ones]
    apply sum_congr rfl
    intro w hw
    have e := (G.mem_neighborFinset u w).mp hw
    have poss := nbr_dist u v w e
    rw [hu] at poss
    split_ifs <;> omega
  omega

/-- At excess zero or one the trace at the girth is fixed. Each outside
vertex removes exactly `d` oriented choices for the middle edge per root. -/
public theorem diagonal {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (conn : G.Connected) (reg : ∀ i, G.degree i = d) (hd : 0 < d) (hk : 1 ≤ k)
    (girth : G.egirth = 2*k+1) (small : n ≤ moore d k+1) (v : Fin n) :
    (G.adjMatrix ℕ ^ (2*k+1)) v v + (n-moore d k)*d = d*(d-1)^k := by
  classical
  obtain ⟨card,full⟩ := boundary G conn reg hd girth v small
  have count := outside_size G conn reg girth v
  have outer := sum_down_eq_sum_up (G := G) v k
  rw [sum_congr rfl (fun w hw => full w hw),sum_const,smul_eq_mul,card] at outer
  have os : #(outside (k := k) G v) = n-moore d k := by omega
  rw [os] at outer
  have last : #(layer G v k)*(d-1) = d*(d-1)^k := by
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    rw [sizes G conn reg girth v j (by omega),pow_succ,mul_assoc]
  rw [walk_count G conn girth v,outer,←sum_add_distrib]
  rw [sum_congr rfl (fun u hu => outer_degree G conn reg girth hk (mem_layer.mp hu)),sum_const,
    smul_eq_mul,last]

/-- A necessary arithmetic condition for a regular graph of odd prime girth
on the Moore order or one additional vertex. -/
public theorem prime_dvd {n d k : ℕ} [Nonempty (Fin n)] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (reg : ∀ i, G.degree i = d) (hd : 0 < d) (hk : 1 ≤ k)
    (girth : G.egirth = 2*k+1) (small : n ≤ moore d k+1) (overlap : n < 2*moore d k)
    (prime : Nat.Prime (2*k+1)) :
    2*k+1 ∣ n*(d*(d-1)^k - (n-moore d k)*d) := by
  let p := 2*k+1
  let f := Nat.castRingHom (ZMod p)
  let : Fact (Nat.Prime p) := ⟨prime⟩
  have diag (v : Fin n) : (A G ^ p) v v = d*(d-1)^k - (n-moore d k)*d := by
    have := diagonal G (connected G hk reg girth overlap) reg hd hk girth small v
    exact Nat.eq_sub_of_add_eq this
  have tr : (A G ^ p).trace = n*(d*(d-1)^k - (n-moore d k)*d) := by
    simp [Matrix.trace,Matrix.diag,diag]
  have h0 : (f.mapMatrix (A G)).trace = 0 := by
    change ((G.adjMatrix ℕ).map f).trace = 0
    rw [← AddMonoidHom.map_trace,G.trace_adjMatrix ℕ,map_zero]
  have hp := ZMod.trace_pow_card (p := p) (f.mapMatrix (A G))
  rw [← map_pow,h0,zero_pow prime.ne_zero] at hp
  change ((A G^p).map f).trace = 0 at hp
  rw [← AddMonoidHom.map_trace,tr] at hp
  exact (ZMod.natCast_eq_zero_iff _ _).mp hp

/-- The order meets the known lower bound for the `(8,11)`-cage. -/
public theorem lower_eight_eleven : Cage.LowerBound 8 11 22411 := by
  intro n hn G spec
  classical
  have base : 22409 ≤ n := by
    by_contra! h
    exact MooreBound.odd 8 5 n h G spec
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have reg (v : Fin n) : G.degree v = 8 := by
    rw [← spec.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have m : moore 8 5 = 22409 := by decide
  have div := prime_dvd (k := 5) G reg (by decide) (by decide) spec.2
    (by omega) (by omega) (by decide)
  rw [m] at div
  interval_cases n <;> norm_num at div

end LeapsInBounds.Proofs.CagePrimeGirth
