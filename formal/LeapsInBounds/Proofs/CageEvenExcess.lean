module

public import LeapsInBounds.Proofs.CageRegularPentagon
import all LeapsInBounds.Proofs.CageEvenLayers
import all LeapsInBounds.Proofs.MooreBound
import all LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic

/-!
# Excess one is impossible at even girth

Around a vertex, the complement of the radius-`k` ball has only `d/2`
internal edges at excess one. For each of its edges, the distances to
its endpoints force the sum of their internal degrees to be at least
`d`, whereas any adjacent pair is incident to at most one common edge.
This rules out excess one for regular degrees at least three.
-/

namespace LeapsInBounds.Proofs.CageEvenExcess

open SimpleGraph Finset Matrix DegreeDiameterDamerell
open MooreBound (starts paths card_starts sum_card_paths mem_paths eq_of_isPath eq_snd)
variable {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma connected [Nonempty (Fin n)] (hk : 2 ≤ k) (reg : ∀ i, G.degree i = d+1)
    (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    (small : n < 2*(1+(d+1)*∑ j ∈ range k, d^j)) : G.Connected := by
  let S := ∑ j ∈ range k, d^j
  change n < 2*(1+(d+1)*S) at small
  have cover (v : Fin n) : 1+(d+1)*S ≤ #(starts G v ∅ k) := by
    have hc := sum_card_paths reg (v := v) (F := ∅) (by simp) (by simp) (D := k)
      (by rw [girth]; norm_cast; omega)
    rw [← card_starts (by rw [girth]; norm_cast; omega)] at hc
    simpa [S] using hc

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
  have := cover u
  have := cover v
  omega

omit [DecidableRel G.Adj] in
private lemma branches {u v : Fin n} (conn : G.Connected) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    {j : ℕ} (dist : G.dist u v = j+1) (hj : j+1 ≤ k) :
    ∃ a, G.Adj u a ∧ G.dist a v = j ∧
      ∀ w, G.Adj u w → w ≠ a → G.dist w v = j+2 := by
  obtain ⟨p,hp,len⟩ := conn.exists_path_of_dist u v
  cases p with
  | nil => simp at dist
  | @cons _ a _ ha p =>
    have lp : p.length = j := by simp at len; omega
    have da : G.dist a v = j := by
      have := CageEvenLayers.geodesic p ((Walk.cons_isPath_iff _ _).mp hp).1 girth (by omega)
      omega
    refine ⟨a,ha,da,?_⟩
    intro w hw hwa
    have miss : w ∉ (p.cons ha).support := by
      intro hw'
      have eq := eq_snd (F := (∅ : Finset (Fin n))) (fun _ h => by simp at h)
        (i := j+1) (by rw [girth]; norm_cast; omega) (p.cons ha) hp (by simp [lp])
        (by omega) (fun _ h => by simp at h) hw (Or.inl hw')
      exact hwa (by simpa using eq)
    have ext := CageEvenLayers.geodesic ((p.cons ha).cons hw.symm)
      ((Walk.cons_isPath_iff _ _).mpr ⟨hp,miss⟩) girth (by simp [lp]; omega)
    simpa [lp,Nat.add_assoc] using ext

private lemma up (conn : G.Connected) (reg : ∀ i, G.degree i = d) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    {v u : Fin n} {j : ℕ} (hj : j+1 ≤ k) (hu : G.dist u v = j+1) :
    #(nbrIn (G := G) u v (j+2)) = d-1 := by
  obtain ⟨a,ha,da,rest⟩ := branches G conn girth hu hj
  have eq : nbrIn (G := G) u v (j+2) = (G.neighborFinset u).erase a := by
    ext w
    simp only [mem_nbrIn,mem_erase,mem_neighborFinset]
    exact ⟨fun ⟨hw,dw⟩ => ⟨by rintro rfl; omega,hw⟩,fun ⟨ne,hw⟩ => ⟨hw,rest _ hw ne⟩⟩
  rw [eq,card_erase_of_mem ((G.mem_neighborFinset u a).mpr ha),card_neighborFinset_eq_degree,reg]

private lemma sizes (conn : G.Connected) (reg : ∀ i, G.degree i = d) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    (v : Fin n) (j : ℕ) (hj : j < k) : #(layer G v (j+1)) = d*(d-1)^j := by
  induction j with
  | zero => simp [layer_one,reg]
  | succ j ih =>
    have h := sum_down_eq_sum_up (G := G) v (j+1)
    rw [sum_congr rfl (fun w hw => CageEvenLayers.unique_down conn girth (mem_layer.mp hw) (by omega)),
      sum_congr rfl (fun w hw => up G conn reg girth (by omega) (mem_layer.mp hw))] at h
    simpa [ih (by omega),pow_succ,Nat.mul_assoc] using h

private noncomputable def outside (v : Fin n) : Finset (Fin n) := univ.filter fun u => k < G.dist u v

private lemma outside_size (conn : G.Connected) (reg : ∀ i, G.degree i = d)
    (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞)) (v : Fin n) : (1+d*∑ j ∈ range k, (d-1)^j) + #(outside (k := k) G v) = n := by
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
  omega

private abbrev A := G.adjMatrix ℕ
private def nb (u : Fin n) (S : Finset (Fin n)) := ∑ w ∈ S, A G u w

private lemma sym (u v : Fin n) : A G u v = A G v u := (G.isSymm_adjMatrix (α := ℕ)).apply _ _

private lemma cross (S T : Finset (Fin n)) : ∑ u ∈ S, nb G u T = ∑ w ∈ T, nb G w S := by
  simp only [nb]
  rw [Finset.sum_comm (f := fun u w => A G u w)]
  exact sum_congr rfl fun w _ => sum_congr rfl fun u _ => sym G u w

private lemma nb_layer (u v : Fin n) (i : ℕ) : nb G u (layer G v i) = #(nbrIn (G := G) u v i) := by
  classical
  simp only [nb,A,adjMatrix_apply,sum_boole]
  apply congrArg Finset.card
  ext w
  simp [mem_layer,mem_nbrIn,and_comm]

private lemma partition (u : Fin n) (s : Finset (Fin n)) : nb G u s + nb G u sᶜ = G.degree u := by
  unfold nb
  rw [sum_add_sum_compl]
  simp [A,adjMatrix_apply,sum_boole,←card_neighborFinset_eq_degree,neighborFinset_eq_filter]

private lemma nb_far (conn : G.Connected) (reg : ∀ i, G.degree i = d+1) (hk : 2 ≤ k)
    (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞)) (v u : Fin n) (inside : G.dist u v ≤ k) :
    nb G u (outside (k := k) G v) = if G.dist u v = k then d else 0 := by
  classical
  have eq : nb G u (outside (k := k) G v) = #(nbrIn (G := G) u v (k+1)) := by
    simp only [nb,A,adjMatrix_apply,sum_boole]
    apply congrArg Finset.card
    ext w
    simp only [outside,mem_filter,mem_univ,true_and,mem_nbrIn]
    by_cases hw : G.Adj u w
    · have h := nbr_dist u v w hw
      simp only [hw,and_true,true_and]; omega
    · simp [hw]
  rw [eq]
  split_ifs with h
  · have upper := up G conn reg girth (j := k-1) (by omega) (by omega : G.dist u v = k-1+1)
    simpa [show k-1+2 = k+1 by omega] using upper
  · rw [card_eq_zero]
    ext w
    simp only [mem_nbrIn,notMem_empty,iff_false,not_and]
    intro hw hv
    have := nbr_dist u v w hw
    omega

private lemma internal {e : ℕ} (conn : G.Connected) (reg : ∀ i, G.degree i = d+1) (hk : 2 ≤ k)
    (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    (ord : n = 2*(1+d*∑ j ∈ range k, d^j)+e) (v : Fin n) :
    let F := outside (k := k) G v
    ∑ u ∈ F, nb G u F = e*(d+1) := by
  classical
  let F := outside (k := k) G v
  let S := ∑ j ∈ range k, d^j
  have sz := outside_size G conn reg girth v
  simp only [Nat.add_sub_cancel] at sz
  change 1+(d+1)*S+#F = n at sz
  change n = 2*(1+d*S)+e at ord
  have geom : d*S+1 = S+d^k := by
    have h := sum_range_succ' (fun j => d^j) k
    rw [sum_range_succ] at h
    simpa [S,pow_succ',←mul_sum] using h.symm
  have fs : #F = d^k+e := by nlinarith only [sz,ord,geom]
  have cut : ∑ u ∈ Fᶜ, nb G u F = #(layer G v k)*d := by
    have sub (u : Fin n) (hu : u ∈ Fᶜ) : G.dist u v ≤ k := by simpa [F,outside] using hu
    rw [sum_congr rfl (fun u hu => nb_far G conn reg hk girth v u (sub u hu)),←sum_filter,sum_const,smul_eq_mul]
    apply congrArg (fun s : Finset (Fin n) => #s*d)
    ext w
    simp [F,outside,mem_layer]; omega
  have size := sizes G conn reg girth v (k-1) (by omega)
  rw [show k-1+1 = k by omega] at size
  have last : #(layer G v k)*d = (d+1)*d^k := by
    rw [size,Nat.add_sub_cancel,mul_assoc,←pow_succ,show k-1+1 = k by omega]
  have count : (∑ u ∈ F, nb G u F) + ∑ u ∈ F, nb G u Fᶜ = #F*(d+1) := by
    rw [←sum_add_distrib,sum_congr rfl (fun u _ => (partition G u F).trans (reg u)),sum_const,smul_eq_mul]
  rw [cross G F Fᶜ,cut,last,fs] at count
  change (∑ u ∈ F, nb G u F) = e*(d+1)
  nlinarith only [count]

private lemma outward_symm (conn : G.Connected) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    {u v : Fin n} (far : k < G.dist u v) :
    #(nbrIn (G := G) u v k) = #(nbrIn (G := G) v u k) := by
  classical
  have count {a b : Fin n} (gt : k < G.dist a b) : (A G^(k+1)) a b = #(nbrIn (G := G) a b k) := by
    rw [pow_succ',adjMatrix_mul_apply]
    have term (w : Fin n) (hw : w ∈ G.neighborFinset a) :
        (A G^k) w b = if G.dist w b = k then 1 else 0 := by
      have e := (G.mem_neighborFinset a w).mp hw
      have tri := conn.dist_triangle (u := a) (v := w) (w := b)
      rw [dist_eq_one_iff_adj.mpr e] at tri
      rw [adjMatrix_pow_apply_eq_card_walk]
      split_ifs with h
      · obtain ⟨p,hp,len⟩ := conn.exists_path_of_dist w b
        let z : {p : G.Walk w b | p.length = k} := ⟨p,len.trans h⟩
        let : Unique {p : G.Walk w b | p.length = k} :=
          { default := z, uniq := fun ⟨q,hq⟩ => Subtype.ext (eq_of_isPath (n := 2*k)
              (by rw [girth]; norm_cast; omega) (q.isPath_of_length_eq_dist (hq.trans h.symm)) hp (by
                change q.length = k at hq; change q.length+p.length ≤ 2*k; omega)) }
        exact Fintype.card_unique
      · have : IsEmpty {p : G.Walk w b | p.length = k} := ⟨by
          rintro ⟨p,hp⟩
          change p.length = k at hp
          have := dist_le p
          omega⟩
        simp
    rw [sum_congr rfl term,sum_boole]
    rfl
  rw [←count far,←count (by simpa [dist_comm (u := v) (v := u)] using far)]
  exact ((G.isSymm_adjMatrix (α := ℕ)).pow (k+1)).apply _ _

private lemma inward (conn : G.Connected) (v u : Fin n) (far : k < G.dist u v) :
    nb G u (outside (k := k) G v)ᶜ = #(nbrIn (G := G) u v k) := by
  classical
  simp only [nb,A,adjMatrix_apply,sum_boole]
  apply congrArg Finset.card
  ext w
  simp only [mem_filter,mem_compl,outside,mem_univ,true_and,not_lt,mem_nbrIn]
  by_cases e : G.Adj u w
  · have tr := conn.dist_triangle (u := u) (v := w) (w := v)
    rw [dist_eq_one_iff_adj.mpr e] at tr
    simp [e]; omega
  · simp [e]

private lemma endpoint_degrees (conn : G.Connected) (reg : ∀ i, G.degree i = d+1) (hk : 2 ≤ k)
    (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞)) (x u v : Fin n)
    (hu : k < G.dist u x) (hv : k < G.dist v x) (edge : G.Adj u v) :
    let F := outside (k := k) G x
    d+1 ≤ nb G u F + nb G v F := by
  classical
  let S := nbrIn (G := G) x u k
  let T := nbrIn (G := G) x v k
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro w ws wt
    have du : G.dist u w = k := dist_comm.trans (mem_nbrIn.mp ws).2
    have dv : G.dist v w = k := dist_comm.trans (mem_nbrIn.mp wt).2
    obtain ⟨a,ha,da,rest⟩ := branches G conn girth (j := k-1) (by omega : G.dist u w = k-1+1) (by omega)
    by_cases av : v = a
    · subst v; omega
    · have := rest _ edge av; omega
  have sub : S ∪ T ⊆ G.neighborFinset x := by
    intro w hw
    rcases mem_union.mp hw with h | h <;> exact (G.mem_neighborFinset x w).mpr (mem_nbrIn.mp h).1
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,card_neighborFinset_eq_degree,reg] at le
  have ucount := partition G u (outside (k := k) G x)
  have vcount := partition G v (outside (k := k) G x)
  rw [inward G conn x u hu,outward_symm G conn girth hu,reg] at ucount
  rw [inward G conn x v hv,outward_symm G conn girth hv,reg] at vcount
  change _ + #S = _ at ucount
  change _ + #T = _ at vcount
  dsimp only
  omega

private lemma incident_pair (F : Finset (Fin n)) {u v : Fin n} (hu : u ∈ F) (hv : v ∈ F)
    (edge : G.Adj u v) : 2*(nb G u F+nb G v F) ≤ (∑ w ∈ F, nb G w F)+2 := by
  classical
  let T := F \ {u,v}
  have sub : {u,v} ⊆ F := by
    intro w hw
    rcases (show w = u ∨ w = v by simpa using hw) with rfl | rfl <;> assumption
  have split (f : Fin n → ℕ) : (∑ w ∈ F, f w) = f u + f v + ∑ w ∈ T, f w := by
    have h := Finset.sum_sdiff sub (f := f)
    simpa [T,sum_pair edge.ne,add_comm] using h.symm
  have bound (w : Fin n) : A G w u + A G w v ≤ nb G w F := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => A G w z) sub (fun _ _ _ => Nat.zero_le _)
    simpa [nb,sum_pair edge.ne] using h
  have low := sum_le_sum (s := T) (fun w _ => bound w)
  rw [sum_add_distrib] at low
  have su := split (A G u)
  have sv := split (A G v)
  have alter (y : Fin n) : (∑ w ∈ T, A G w y) = nb G y T :=
    sum_congr rfl fun w _ => sym G w y
  rw [alter,alter] at low
  change nb G u F = _ + _ + nb G u T at su
  change nb G v F = _ + _ + nb G v T at sv
  have uv : A G u v = 1 := by simp [A,adjMatrix_apply,edge]
  have vu : A G v u = 1 := (sym G v u).trans uv
  have uu : A G u u = 0 := by simp [A]
  have vv : A G v v = 0 := by simp [A]
  rw [uu,uv] at su
  rw [vu,vv] at sv
  rw [split]
  omega

/-- The even-girth Moore bound plus one is impossible for every regular
degree at least three and every even girth at least six (Biggs and Ito). -/
public theorem no_excess_one {d r n : ℕ} (hd : 3 ≤ d) (hr : 3 ≤ r)
    (ord : n = 2*(1+(d-1)*∑ j ∈ range (r-1), (d-1)^j)+1)
    (G : SimpleGraph (Fin n)) (regular : Cage.IsRegularOfGirth G d (2*r)) : False := by
  classical
  obtain ⟨q,rfl⟩ : ∃ q, d = q+1 := ⟨d-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, r = k+1 := ⟨r-1,by omega⟩
  simp only [Nat.add_sub_cancel] at ord
  have reg (u : Fin n) : G.degree u = q+1 := by
    rw [←regular.1 u,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  have girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞) := by exact_mod_cast regular.2
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let x : Fin n := ⟨0,hn⟩
  let F := outside (k := k) G x
  have s1 : 1 ≤ ∑ j ∈ range k, q^j := by
    simpa using (single_le_sum (f := fun i => q^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < k)))
  have conn := connected G (by omega : 2 ≤ k) reg girth (by nlinarith only [ord,s1])
  have total : ∑ u ∈ F, nb G u F = q+1 := by simpa using internal G conn reg (by omega) girth ord x
  have some : ∃ u ∈ F, ∃ v ∈ F, G.Adj u v := by
    by_contra! h
    have zero (u : Fin n) (hu : u ∈ F) : nb G u F = 0 := by
      exact sum_eq_zero fun w hw => by simp [A,adjMatrix_apply,h u hu w hw]
    rw [sum_eq_zero zero] at total
    omega
  obtain ⟨u,hu,v,hv,edge⟩ := some
  have upper := incident_pair G F hu hv edge
  rw [total] at upper
  have lower := endpoint_degrees G conn reg (by omega) girth x u v
    (mem_filter.mp hu).2 (mem_filter.mp hv).2 edge
  change q+1 ≤ nb G u F + nb G v F at lower
  omega

/-- The excluded orders are 242 by the regular-pentagon obstruction and
243 by the even-girth excess-one obstruction. -/
public theorem lower_four_ten : Cage.LowerBound 4 10 244 := by
  intro n hn G spec
  have base : 242 ≤ n := by
    by_contra! h
    exact MooreBound.even 4 5 (by decide) n h G spec
  by_cases eq : n = 242
  · exact CageRegularPentagon.no_moore (d := 4) (by decide) eq G spec
  · apply no_excess_one (d := 4) (r := 5) (by decide) (by decide) _ G spec
    have : n = 243 := by omega
    exact this

end LeapsInBounds.Proofs.CageEvenExcess
