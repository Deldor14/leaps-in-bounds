module

public import LeapsInBounds.Proofs.CageEvenExcess
import all LeapsInBounds.Proofs.CageEvenExcess
import all LeapsInBounds.Proofs.CageEvenLayers
import all LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# Girth-ten cages at excess two

For degree at least four the edges outside each radius-four ball form a
star. Its center is the antipodal vertex at distance six. A recurrence
for traces of even walks and antipodal walks contradicts Frobenius in
characteristic seven for three residue classes of the degree.
-/

namespace LeapsInBounds.Proofs.CageEvenTwo

open SimpleGraph Finset Matrix Polynomial DegreeDiameterDamerell CageEvenExcess
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma forest_four {k : ℕ} (hk : 2 ≤ k) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞)) (S : Finset (Fin n)) (cs : #S = 4) :
    ∑ u ∈ S, nb G u S ≤ 6 := by
  classical
  let H := G.induce (↑S : Set (Fin n))
  have card : Fintype.card (↑S : Set (Fin n)) = 4 := by simpa using cs
  have : Nonempty (↑S : Set (Fin n)) := Fintype.card_pos_iff.mp (by omega)
  have ac : H.IsAcyclic := by
    intro v p hp
    have le := hp.length_le_natCard
    rw [Nat.card_eq_fintype_card,card] at le
    have emb : H ⊑ G := ⟨(SimpleGraph.Embedding.induce (G := G) (↑S : Set (Fin n))).toCopy⟩
    have l := emb.egirth_le.trans hp.egirth_le_length
    rw [girth] at l
    have : 2*(k+1) ≤ p.length := by exact_mod_cast l
    omega
  have bound := ac.ncard_edgeSet_add_one_le_card
  rw [Set.ncard_eq_toFinset_card',Nat.card_eq_fintype_card,card] at bound
  change #H.edgeFinset + 1 ≤ 4 at bound
  have sum := H.sum_degrees_eq_twice_card_edges
  have deg (u : S) : H.degree u = nb G u S := by
    have hsum : ∑ w : S, (H.adjMatrix ℕ) u w = H.degree u := by
      simp [adjMatrix_apply,sum_boole,←card_neighborFinset_eq_degree,neighborFinset_eq_filter]
    rw [←hsum]
    change (∑ w : S, if G.Adj u (w : Fin n) then 1 else 0) = nb G u S
    simpa [nb,A,adjMatrix_apply] using (Finset.sum_coe_sort S (fun w => if G.Adj u w then (1 : ℕ) else 0))
  simp only [deg] at sum
  have equiv := Finset.sum_coe_sort S (fun w => nb G w S)
  change (∑ w : S, nb G w S) = _ at sum
  rw [equiv] at sum
  omega

private lemma intersecting {degree : ℕ} (minDeg : 4 ≤ degree) {k : ℕ} (hk : 2 ≤ k) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞)) (F : Finset (Fin n))
    (total : ∑ u ∈ F, nb G u F = 2*degree)
    (weight : ∀ a ∈ F, ∀ b ∈ F, G.Adj a b → degree ≤ nb G a F+nb G b F)
    {a b c d : Fin n} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (ab : G.Adj a b) (cd : G.Adj c d) : a = c ∨ a = d ∨ b = c ∨ b = d := by
  classical
  by_contra! diff
  let S : Finset (Fin n) := {a,b,c,d}
  have ab' := ab.ne
  have cd' := cd.ne
  have cs : #S = 4 := by simp [S,ab',cd',diff.1,diff.2.1,diff.2.2.1,diff.2.2.2]
  have sub : S ⊆ F := by
    intro w hw
    simp only [S,mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  let T := F \ S
  have split (f : Fin n → ℕ) : (∑ w ∈ S, f w)+(∑ w ∈ T, f w) = ∑ w ∈ F, f w := by
    simpa [T,add_comm] using Finset.sum_sdiff sub (f := f)
  have nod (w : Fin n) : nb G w S+nb G w T = nb G w F := split _
  have heavy : 2*degree ≤ ∑ u ∈ S, nb G u F := by
    simp [S,ab',cd',diff.1,diff.2.1,diff.2.2.1,diff.2.2.2]
    have := weight _ ha _ hb ab
    have := weight _ hc _ hd cd
    omega
  have part := split (fun w => nb G w F)
  rw [total] at part
  have low : (∑ w ∈ T, nb G w S) ≤ ∑ w ∈ T, nb G w F :=
    sum_le_sum fun w _ => by have := nod w; omega
  have cross := CageEvenExcess.cross G S T
  have inner : (∑ w ∈ S, nb G w S)+(∑ w ∈ S, nb G w T) = ∑ w ∈ S, nb G w F := by
    rw [←sum_add_distrib]; exact sum_congr rfl fun w _ => nod w
  have := forest_four G hk girth S cs
  omega

private lemma star {degree : ℕ} (minDeg : 4 ≤ degree) {k : ℕ} (hk : 2 ≤ k) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞)) (F : Finset (Fin n)) (total : ∑ u ∈ F, nb G u F = 2*degree)
    (weight : ∀ a ∈ F, ∀ b ∈ F, G.Adj a b → degree ≤ nb G a F+nb G b F) :
    ∃ a ∈ F, nb G a F = degree ∧ (∀ w ∈ F, w ≠ a → nb G w F ≤ 1) ∧
      ∀ u ∈ F, ∀ v ∈ F, G.Adj u v → u = a ∨ v = a := by
  classical
  have some : ∃ a ∈ F, ∃ b ∈ F, G.Adj a b := by
    by_contra! h
    have zero (u : Fin n) (hu : u ∈ F) : nb G u F = 0 := by
      exact sum_eq_zero fun w hw => by simp [A,adjMatrix_apply,h u hu w hw]
    rw [sum_eq_zero zero] at total
    omega
  obtain ⟨p,hp,q,hq,pq⟩ := some
  obtain ⟨a,ha,deg⟩ : ∃ w ∈ F, 2 ≤ nb G w F := by
    have := weight _ hp _ hq pq
    by_cases h : 2 ≤ nb G p F
    · exact ⟨p,hp,h⟩
    · exact ⟨q,hq,by omega⟩
  have nbcard : nb G a F = #(F.filter (G.Adj a)) := by simp [nb,A,adjMatrix_apply,sum_boole]
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp (show 1 < #(F.filter (G.Adj a)) by omega)
  obtain ⟨hb,ab⟩ := mem_filter.mp hb
  obtain ⟨hc,ac⟩ := mem_filter.mp hc
  have no : ¬ G.Adj b c := by
    intro e
    have p : (Walk.cons ab.symm (Walk.cons ac Walk.nil)).IsPath := by simp [bc,ab.ne.symm,ac.ne]
    have geod := CageEvenLayers.geodesic _ p (k := k+1) girth (by simp; omega)
    rw [dist_eq_one_iff_adj.mpr e] at geod
    simp at geod
  have all_inc (u : Fin n) (hu : u ∈ F) (v : Fin n) (hv : v ∈ F) (uv : G.Adj u v) : u = a ∨ v = a := by
    have e1 := intersecting G minDeg hk girth F total weight hu hv ha hb uv ab
    have e2 := intersecting G minDeg hk girth F total weight hu hv ha hc uv ac
    have no' : ¬ G.Adj c b := fun h => no h.symm
    grind
  have tail (w : Fin n) (hw : w ∈ F) (wa : w ≠ a) : nb G w F = A G w a := by
    unfold nb
    apply Finset.sum_eq_single a
    · intro z hz za
      by_cases e : G.Adj w z
      · exact False.elim ((all_inc w hw z hz e).elim wa za)
      · simp [A,adjMatrix_apply,e]
    · exact fun h => False.elim (h ha)
  have st : nb G a F + (∑ w ∈ F.erase a, nb G w F) = 2*degree := (add_sum_erase _ _ ha).trans total
  rw [sum_congr rfl fun w hw => (tail w (mem_erase.mp hw).2 (mem_erase.mp hw).1).trans (sym G w a)] at st
  have other := add_sum_erase F (A G a) ha
  change _ = nb G a F at other
  rw [show A G a a = 0 by simp [A],zero_add] at other
  have twice : nb G a F + nb G a F = 2*degree := by
    change nb G a F + (∑ w ∈ F.erase a, A G a w) = 2*degree at st
    rw [other] at st
    exact st
  refine ⟨a,ha,by omega,?_,all_inc⟩
  intro w hw hwa
  rw [tail w hw hwa]
  simp [A,adjMatrix_apply]; split <;> omega

private lemma pos_neighbor {F : Finset (Fin n)} {u : Fin n} (pos : 0 < nb G u F) :
    ∃ w ∈ F, G.Adj u w := by
  by_contra! h
  have zero : nb G u F = 0 := sum_eq_zero fun w hw => by simp [A,adjMatrix_apply,h w hw]
  omega

private lemma layers_general {q k : ℕ} (hq : 3 ≤ q) (hk : 2 ≤ k) (conn : G.Connected) (reg : ∀ i, G.degree i = q+1) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    (ord : n = 2*(1+q*∑ j ∈ range k, q^j)+2) (x : Fin n) :
    ∃ a : Fin n, G.dist a x = k+2 ∧ (∀ w, w ≠ a → G.dist w x ≤ k+1) ∧
      ∀ u v, G.Adj u v → G.dist u x ≠ G.dist v x := by
  classical
  let F := outside (k := k) G x
  have total : ∑ u ∈ F, nb G u F = 2*(q+1) :=
    internal G (d := q) (k := k) (e := 2) conn reg hk girth ord x
  have weight (u : Fin n) (hu : u ∈ F) (v : Fin n) (hv : v ∈ F) (e : G.Adj u v) :=
    endpoint_degrees G (d := q) (k := k) conn reg hk girth x u v
      (mem_filter.mp hu).2 (mem_filter.mp hv).2 e
  obtain ⟨a,ha,adeg,other,all_inc⟩ := star G (by omega : 4 ≤ q+1) hk girth F total weight
  have radius (w : Fin n) (wa : w ≠ a) : G.dist w x ≤ k+1 := by
    by_cases wf : w ∈ F
    · have h := partition G w F
      rw [reg] at h
      have := other w wf wa
      obtain ⟨z,hz,wz⟩ := pos_neighbor G (show 0 < nb G w Fᶜ by omega)
      have dz : G.dist z x ≤ k := by simpa [F,outside] using hz
      have tri := conn.dist_triangle (u := w) (v := z) (w := x)
      rw [dist_eq_one_iff_adj.mpr wz] at tri
      omega
    · have : G.dist w x ≤ k := by simpa [F,outside] using wf
      omega
  have acount := partition G a F
  rw [reg,adeg] at acount
  have aoutside : k < G.dist a x := (mem_filter.mp ha).2
  have da : G.dist a x = k+2 := by
    obtain ⟨w,hw,aw⟩ := pos_neighbor G (show 0 < nb G a F by omega)
    have rw' := radius _ aw.ne.symm
    have tri := conn.dist_triangle (u := a) (v := w) (w := x)
    rw [dist_eq_one_iff_adj.mpr aw] at tri
    by_contra h
    obtain ⟨b,ab,db⟩ := exists_down conn (show G.dist a x = k+1 by omega)
    have bin : b ∈ Fᶜ := by simp [F,outside,db]
    have one : A G a b ≤ nb G a Fᶜ := single_le_sum (fun _ _ => Nat.zero_le _) bin
    rw [show A G a b = 1 by simp [A,adjMatrix_apply,ab]] at one
    omega
  refine ⟨a,da,radius,?_⟩
  intro u v e duv
  by_cases uf : u ∈ F
  · have vf : v ∈ F := mem_filter.mpr ⟨mem_univ _,duv ▸ (mem_filter.mp uf).2⟩
    rcases all_inc u uf v vf e with rfl | rfl
    · have := radius v e.ne.symm; omega
    · have := radius u e.ne; omega
  · have lim : G.dist u x ≤ k := by simpa [F,outside] using uf
    by_cases ux : u = x
    · subst u; simp [dist_eq_one_iff_adj.mpr e.symm] at duv
    · have pos : 0 < G.dist u x := by
        by_contra! h; exact ux (conn.dist_eq_zero_iff.mp (by omega))
      obtain ⟨j,dj⟩ : ∃ j, G.dist u x = j+1 := ⟨G.dist u x-1,by omega⟩
      obtain ⟨b,eb,db,rest⟩ := branches G (k := k) conn girth dj (by omega)
      by_cases vb : v = b
      · subst v; omega
      · have := rest _ e vb; omega

private lemma layers {q : ℕ} (hq : 3 ≤ q) (conn : G.Connected) (reg : ∀ i, G.degree i = q+1) (girth : G.egirth = 10)
    (ord : n = 2*(1+q*∑ j ∈ range 4, q^j)+2) (x : Fin n) :
    ∃ a : Fin n, G.dist a x = 6 ∧ (∀ w, w ≠ a → G.dist w x ≤ 5) ∧
      ∀ u v, G.Adj u v → G.dist u x ≠ G.dist v x :=
  layers_general G hq (by decide : 2 ≤ 4) conn reg girth ord x

private abbrev Z := ZMod 7
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) Z
private abbrev Sq (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R

section Matrices
variable {R : Type*} [CommRing R]

private noncomputable def D (i : ℕ) : Sq R n := .of fun u v => if G.dist u v = i then 1 else 0
private noncomputable def K : Sq R n := .of fun u v => if G.dist u v % 2 = 0 then 1 else 0
private noncomputable def P : Sq R n := D (R := R) G 6

private lemma rec_layer {q : ℕ} (hq : 3 ≤ q) (conn : G.Connected) (reg : ∀ i, G.degree i = q+1) (girth : G.egirth = 10)
    (ord : n = 2*(1+q*∑ j ∈ range 4, q^j)+2) {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ 3) :
    G.adjMatrix R * D (R := R) G i = D (R := R) G (i+1) + (if i=1 then ((q+1 : ℕ) : R) else (q : R)) • D (R := R) G (i-1) := by
  classical
  ext u v
  have count : #(nbrIn (G := G) u v i) = (if G.dist u v = i+1 then 1 else 0) +
      (if G.dist u v + 1 = i then (if i=1 then q+1 else q) else 0) := by
    by_cases h : G.dist u v = i+1
    · rw [CageEvenLayers.unique_down conn (k := 5) girth h (by omega),ite_eq_left h,
        ite_eq_right (by omega),add_zero]
    rw [ite_eq_right h,zero_add]
    by_cases up' : G.dist u v+1 = i
    · rw [ite_eq_left up']
      by_cases uv : u = v
      · subst v
        have i1 : i = 1 := by simpa using up'.symm
        have eq : nbrIn (G := G) u u 1 = G.neighborFinset u := by ext w; simp [mem_nbrIn,dist_eq_one_iff_adj,G.adj_comm]
        simp [i1,eq,reg]
      · have pos : 0 < G.dist u v := by
          by_contra! h'; exact uv (conn.dist_eq_zero_iff.mp (by omega))
        obtain ⟨j,dj⟩ : ∃ j, G.dist u v = j+1 := ⟨G.dist u v-1,by omega⟩
        rw [ite_eq_right (by omega),show i=j+2 by omega]
        exact up G (k := 4) conn reg girth (by omega) dj
    · rw [ite_eq_right up',card_eq_zero]
      ext w
      simp only [mem_nbrIn,notMem_empty,iff_false,not_and]
      intro e dw
      obtain ⟨a,da,rad,flip⟩ := layers G hq conn reg girth ord v
      have ne := flip u w e
      have step := nbr_dist u v w e
      omega
  rw [adjMatrix_mul_apply]
  simp only [D,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_boole]
  unfold nbrIn at count
  rw [count]
  split_ifs <;> simp_all <;> omega

private lemma distance_eq_general {q : ℕ} (hq : 3 ≤ q) (conn : G.Connected)
    (reg : ∀ i, G.degree i = q+1) (girth : G.egirth = 10) (ord : n = 2*(1+q*∑ j ∈ range 4, q^j)+2) :
    let A := G.adjMatrix R
    (A^2)^2 - (3*(q : R)) • A^2 + ((q : R)^2) • (1 : Sq R n) = K (R := R) G-P (R := R) G ∧
      (A^2).trace = ((q+1 : ℕ) : R)*(n : R) := by
  classical
  let A := G.adjMatrix R
  have d0 : D (R := R) G 0 = 1 := by ext u v; simp [D,Matrix.one_apply,conn.dist_eq_zero_iff]
  have d1 : D (R := R) G 1 = A := by ext u v; simp [D,A,dist_eq_one_iff_adj,adjMatrix_apply]
  have step (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) := rec_layer (R := R) G hq conn reg girth ord lo hi
  have s1 := step 1 (by decide) (by decide)
  have s2 := step 2 (by decide) (by decide)
  have s3 := step 3 (by decide) (by decide)
  change A * D (R := R) G 1 = D (R := R) G 2 + ((q+1 : ℕ) : R) • D (R := R) G 0 at s1
  change A * D (R := R) G 2 = D (R := R) G 3 + (q : R) • D (R := R) G 1 at s2
  change A * D (R := R) G 3 = D (R := R) G 4 + (q : R) • D (R := R) G 2 at s3
  have d2 : D (R := R) G 2 = A^2-((q+1 : ℕ) : R) • (1 : Sq R n) := by
    rw [d0,d1,←pow_two] at s1
    exact eq_sub_of_add_eq s1.symm
  have d3 : D (R := R) G 3 = A^3-(2*(q : R)+1) • A := by
    rw [d1,d2] at s2
    rw [eq_sub_of_add_eq s2.symm,mul_sub,Matrix.mul_smul,mul_one,←pow_succ',Nat.cast_add_one]
    module
  have d4 : D (R := R) G 4 = A^4-(3*(q : R)+1) • A^2 + ((q : R)*((q : R)+1)) • (1 : Sq R n) := by
    rw [d2,d3] at s3
    rw [eq_sub_of_add_eq s3.symm,mul_sub,Matrix.mul_smul,←pow_succ',←pow_two,smul_sub,smul_smul,Nat.cast_add_one]
    module
  have eq : D (R := R) G 0 + D (R := R) G 2 + D (R := R) G 4 = K (R := R) G - P (R := R) G := by
    ext u v
    obtain ⟨a,da,rad,-⟩ := layers G hq conn reg girth ord v
    have du : G.dist u v ≤ 6 := by by_cases h : u = a; subst u; omega; have := rad u h; omega
    simp only [P,D,K,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply]
    interval_cases h : G.dist u v <;> norm_num
  rw [d0,d2,d4,Nat.cast_add_one] at eq
  refine ⟨?_,?_⟩
  · rw [←eq]; change (A^2)^2 - _ + _ = _
    rw [←pow_mul]; norm_num; module
  · have td : (D (R := R) G 2).trace = 0 := by simp [D,Matrix.trace,Matrix.diag]
    change (A^2).trace = _
    rw [eq_add_of_sub_eq d2.symm,trace_add,td,zero_add,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]

private lemma antipode_eqs {q : ℕ} (hq : 3 ≤ q) (conn : G.Connected) (reg : ∀ i, G.degree i = q+1) (girth : G.egirth = 10)
    (ord : n = 2*(1+q*∑ j ∈ range 4, q^j)+2) :
    let A := G.adjMatrix R
    let B := A^2
    P (R := R) G ^ 2 = 1 ∧ P (R := R) G*K (R := R) G = K (R := R) G ∧ K (R := R) G*P (R := R) G = K (R := R) G ∧
      B*K (R := R) G = (((q+1 : ℕ) : R)^2) • K (R := R) G ∧ (P (R := R) G).trace = 0 ∧ (P (R := R) G*B).trace = 0 := by
  classical
  let A := G.adjMatrix R
  choose s dist rad diff using layers G hq conn reg girth ord
  have far (i j : Fin n) : G.dist i j = 6 ↔ j = s i := by
    refine ⟨fun h => ?_,fun h => h ▸ dist_comm.trans (dist i)⟩
    by_contra ne
    have := rad i j ne
    rw [dist_comm, h] at this
    omega
  have inv (i : Fin n) : s (s i) = i := ((far (s i) i).mp (dist i)).symm
  have pentry (u v : Fin n) : P (R := R) G u v = if v = s u then 1 else 0 := by simp only [P,D,Matrix.of_apply,far]
  have left (T : Sq R n) (i j : Fin n) : (P (R := R) G*T) i j = T (s i) j := by simp [Matrix.mul_apply,pentry]
  have right (T : Sq R n) (i j : Fin n) : (T*P (R := R) G) i j = T i (s j) := by
    have eq (w : Fin n) : j = s w ↔ w = s j := by constructor <;> rintro rfl <;> simp [inv]
    simp [Matrix.mul_apply,pentry,eq]
  have flip {u w : Fin n} (e : G.Adj u w) (v : Fin n) :
      G.dist u v % 2 ≠ G.dist w v % 2 := by
    have ne := diff v u w e
    have step := nbr_dist u v w e
    rcases step with h | h | h <;> omega
  have parity {u w : Fin n} (p : G.Walk u w) (v : Fin n) :
      G.dist u v % 2 = (p.length + G.dist w v) % 2 := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have := flip e v
      simp only [Walk.length_cons]; omega
  have same (i v : Fin n) : G.dist (s i) v % 2 = G.dist i v % 2 := by
    obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist (s i) i
    have := parity p v
    rw [hp,dist] at this
    omega
  have row (i v : Fin n) : (A*K (R := R) G) i v = if G.dist i v % 2 = 0 then 0 else ((q+1 : ℕ) : R) := by
    rw [adjMatrix_mul_apply]
    have term (w : Fin n) (hw : w ∈ G.neighborFinset i) :
        K (R := R) G w v = if G.dist i v % 2 = 0 then 0 else 1 := by
      have ne := flip ((G.mem_neighborFinset i w).mp hw) v
      simp only [K,Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    rw [sum_congr rfl term,sum_const,card_neighborFinset_eq_degree,reg]
    split_ifs <;> simp [nsmul_eq_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · ext i j; rw [pow_two,left,pentry,inv]; simp [Matrix.one_apply,eq_comm]
  · ext i j; rw [left]; simp only [K,Matrix.of_apply,same]
  · ext i j; rw [right]; simp only [K,Matrix.of_apply,dist_comm (u := i) (v := s j),same,dist_comm (u := j) (v := i)]
  · change A^2 * K (R := R) G = _
    ext i v
    rw [pow_two,mul_assoc,adjMatrix_mul_apply]
    have term (w : Fin n) (hw : w ∈ G.neighborFinset i) :
        (A*K (R := R) G) w v = if G.dist i v % 2 = 0 then ((q+1 : ℕ) : R) else 0 := by
      rw [row]
      have := flip ((G.mem_neighborFinset i w).mp hw) v
      split_ifs <;> first | rfl | omega
    rw [sum_congr rfl term,sum_const,card_neighborFinset_eq_degree,reg]
    simp only [Matrix.smul_apply,K,Matrix.of_apply]
    split_ifs <;> simp [pow_two,nsmul_eq_mul,smul_eq_mul]
    ring
  · simp [Matrix.trace,Matrix.diag,P,D]
  · change (P (R := R) G*A^2).trace = 0
    have diag (i : Fin n) : (A^2) (s i) i = 0 := by
      rw [adjMatrix_pow_apply_eq_card_walk]
      have : IsEmpty {p : G.Walk (s i) i | p.length = 2} := ⟨by
        rintro ⟨p,hp⟩
        have h := dist_le p
        rw [dist i] at h
        change p.length = 2 at hp; omega⟩
      simp
    simp [Matrix.trace,Matrix.diag,left,diag]

end Matrices

/-- Consecutive ordinary and antipodal trace moments, and the even-class trace. -/
private def moments (q n : Z) : ℕ → Z × Z × Z × Z × Z
  | 0 => (n,(q+1)*n,0,0,n)
  | j+1 =>
    let (a,b,u,v,c) := moments q n j
    (b,3*q*b-q^2*a+c-u,v,3*q*v-q^2*u+c-a,(q+1)^2*c)

private lemma trace_moments (q : Z) (B Q C : Mat n)
    (bsq : B^2 = (3*q) • B - (q^2) • (1 : Mat n) + C-Q)
    (tb : B.trace = (q+1)*(n : Z)) (tq : Q.trace = 0) (tqb : (Q*B).trace = 0)
    (tc : C.trace = n) (qc : C*Q = C) (qq : Q^2 = 1) (bc : B*C = (q+1)^2 • C)
    (i : ℕ) :
    moments q n i =
      ((B^i).trace,(B^(i+1)).trace,(B^i*Q).trace,(B^(i+1)*Q).trace,(B^i*C).trace) := by
  induction i with
  | zero => simp [moments,tb,tq,tc,trace_mul_comm B Q,tqb]
  | succ i ih =>
    let T := B^i
    have one : B^(i+1) = T*B := pow_succ _ _
    have two : B^(i+1+1) = (3*q) • (T*B) - (q^2) • T + T*C-T*Q := by
      change B^(i+2) = _
      rw [pow_add,bsq]; simp only [mul_sub,mul_add,Matrix.mul_smul,mul_one,T]
    have twoQ : B^(i+1+1)*Q = (3*q) • (T*B*Q) - (q^2) • (T*Q) + T*C-T := by
      rw [two]; simp only [sub_mul,add_mul,Matrix.smul_mul,mul_assoc,qc,←pow_two Q,qq,mul_one]
    have oneC : B^(i+1)*C = (q+1)^2 • (T*C) := by rw [one,mul_assoc,bc,Matrix.mul_smul]
    simp only [moments,ih]
    rw [twoQ,oneC,two]
    simp only [trace_sub,trace_add,trace_smul,smul_eq_mul,one,T]

/-- At excess two, the trace of the seventh power must agree with Frobenius. -/
private lemma required_trace [Nonempty (Fin n)] {q : ℕ} (hq : 3 ≤ q)
    (reg : ∀ i, G.degree i = q+1) (girth : G.egirth = 10)
    (ord : n = 2*(1+q*∑ j ∈ range 4, q^j)+2) :
    (moments q n 7).1 = (((q : Z)+1)*(n : Z))^7 := by
  classical
  have large : 2 ≤ ∑ j ∈ range 4, q^j := by simp [sum_range_succ]; omega
  have small : n < 2*(1+(q+1)*∑ j ∈ range 4, q^j) := by
    rw [ord,add_mul,one_mul]; omega
  have conn := CageEvenExcess.connected G (d := q) (k := 4) (by decide) reg girth small
  let B := (G.adjMatrix Z)^2
  obtain ⟨bf,tb⟩ := distance_eq_general (R := Z) G hq conn reg girth ord
  obtain ⟨qq,-,qc,bc,tq,tqb⟩ := antipode_eqs (R := Z) G hq conn reg girth ord
  have bsq : B^2 = (3*(q : Z)) • B - ((q : Z)^2) • (1 : Mat n) + K (R := Z) G-P (R := Z) G := by
    change B^2 - _ + _ = _ at bf
    calc
      B^2 = (3*(q : Z)) • B - ((q : Z)^2) • (1 : Mat n) + (B^2 - (3*(q : Z)) • B + ((q : Z)^2) • (1 : Mat n)) := by abel
      _ = _ := by rw [bf]; abel
  have tc : (K (R := Z) G).trace = n := by simp [K,Matrix.trace,Matrix.diag]
  rw [Nat.cast_add_one] at tb bc
  have eq := congrArg Prod.fst (trace_moments (q : Z) B (P (R := Z) G) (K (R := Z) G) bsq tb tq tqb tc qc qq bc 7)
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact eq.trans ((ZMod.trace_pow_card (p := 7) B).trans (congrArg (·^7) tb))

/-- The order at excess two is impossible in these three degree classes modulo seven. -/
public theorem no_excess_two [Nonempty (Fin n)] {q : ℕ} (hq : 3 ≤ q)
    (residue : q%7 = 3 ∨ q%7 = 4 ∨ q%7 = 5)
    (reg : ∀ i, G.degree i = q+1) (girth : G.egirth = 10)
    (ord : n = 2*(1+q*∑ j ∈ range 4, q^j)+2) : False := by
  have eq := required_trace G hq reg girth ord
  have val : (q : Z) = ((q%7 : ℕ) : Z) := (ZMod.natCast_mod q 7).symm
  have en : (n : Z) = 2*(1+(q : Z)*(1+q+q^2+q^3))+2 := by
    rw [ord]; simp [sum_range_succ]
  rw [en,val] at eq
  rcases residue with h | h | h <;> rw [h] at eq
  all_goals exact (by decide : ¬ _) eq

/-- This reaches the Biggs–Ito lower bound for four-regular graphs of girth ten. -/
public theorem lower_four_ten : Cage.LowerBound 4 10 245 := by
  intro n hn G spec
  classical
  by_cases small : n < 244
  · exact CageEvenExcess.lower_four_ten n small G spec
  have ord : n = 244 := by omega
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  apply no_excess_two G (q := 3) (by decide) (by decide) _ spec.2 ord
  intro v
  change G.degree v = 4
  rw [←spec.1 v,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]

end LeapsInBounds.Proofs.CageEvenTwo
