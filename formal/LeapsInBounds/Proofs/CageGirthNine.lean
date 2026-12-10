module

public import LeapsInBounds.Proofs.DegreeDiameterMooreQuartic
public import LeapsInBounds.Proofs.CageMooreDiameter
import all LeapsInBounds.Proofs.MooreBound
import all LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# Excess one in a four-regular graph of girth nine

A potential graph on 162 vertices has exactly one vertex outside each
radius-four ball. The resulting permutation changes the Moore
polynomial by a sign. Counting closed walks of length eleven then
contradicts the trace identity in characteristic eleven.
-/

namespace LeapsInBounds.Proofs.CageGirthNine

open SimpleGraph Finset Matrix Polynomial DegreeDiameterDamerell
open MooreBound (starts paths card_starts sum_card_paths mem_paths eq_of_isPath eq_snd)

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma cover (reg : ∀ i, G.degree i = 4) (girth : G.egirth = 9) (v : Fin n) :
    161 ≤ #(starts G v ∅ 4) := by
  have hc := sum_card_paths reg (v := v) (F := ∅) (by simp) (by simp) (D := 4)
    (by rw [girth]; decide)
  rw [← card_starts (by rw [girth]; decide)] at hc
  norm_num [sum_range_succ] at hc
  exact hc

private lemma connected [Nonempty (Fin n)] (reg : ∀ i, G.degree i = 4)
    (girth : G.egirth = 9) (order : n = 162) : G.Connected := by
  constructor
  intro u v
  have mem {a b : Fin n} (h : a ∈ starts G b ∅ 4) : G.Reachable a b := by
    simp only [starts,mem_image,mem_biUnion,mem_range] at h
    obtain ⟨⟨w,p⟩,-,rfl⟩ := h
    exact p.reachable
  by_contra h
  have dis : Disjoint (starts G u ∅ 4) (starts G v ∅ 4) :=
    Finset.disjoint_left.mpr fun _ hu hv => h ((mem hu).symm.trans (mem hv))
  have le := card_le_univ (starts G u ∅ 4 ∪ starts G v ∅ 4)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at le
  have := cover G reg girth u
  have := cover G reg girth v
  omega

omit [DecidableRel G.Adj] in
private lemma short_path {u v : Fin n} (girth : G.egirth = 9) (p : G.Walk u v)
    (hp : p.IsPath) (len : p.length ≤ 4) : G.dist u v = p.length := by
  obtain ⟨s,hs,eq⟩ := p.reachable.exists_path_of_dist
  have le := dist_le p
  have same := eq_of_isPath (n := 8) (by rw [girth]; decide) hp hs (by omega)
  simpa [same] using eq.symm

omit [DecidableRel G.Adj] in
private lemma parent {u v : Fin n} (conn : G.Connected) (girth : G.egirth = 9)
    {j : ℕ} (dist : G.dist u v = j+1) (hj : j ≤ 3) :
    ∃ a, G.Adj u a ∧ G.dist a v = j ∧
      ∀ w, G.Adj u w → G.dist w v = j → w = a := by
  obtain ⟨a,ha,da⟩ := exists_down conn dist
  obtain ⟨pa,hpa,la⟩ := conn.exists_path_of_dist a v
  refine ⟨a,ha,da,?_⟩
  intro w hw dw
  obtain ⟨pw,hpw,lw⟩ := conn.exists_path_of_dist w v
  have aw : (pw.cons hw).length = G.dist u v := by simp [lw,dw,dist]
  have aa : (pa.cons ha).length = G.dist u v := by simp [la,da,dist]
  have same := eq_of_isPath (n := 8) (by rw [girth]; decide)
    ((pw.cons hw).isPath_of_length_eq_dist aw) ((pa.cons ha).isPath_of_length_eq_dist aa) (by omega)
  simpa using congrArg Walk.snd same

omit [DecidableRel G.Adj] in
private lemma branches {u v : Fin n} (conn : G.Connected) (girth : G.egirth = 9)
    {j : ℕ} (dist : G.dist u v = j+1) (hj : j ≤ 2) :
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

private lemma profile (conn : G.Connected) (reg : ∀ i, G.degree i = 4) (girth : G.egirth = 9)
    (u v : Fin n) {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ 3) :
    #(nbrIn (G := G) u v i) = (if G.dist u v = i+1 then 1 else 0) +
      (if G.dist u v + 1 = i then (if i=1 then 4 else 3) else 0) := by
  classical
  by_cases down : G.dist u v = i+1
  · obtain ⟨a,ha,da,uniq⟩ := parent G conn girth down hi
    have eq : nbrIn (G := G) u v i = {a} := by
      ext w
      simp only [mem_nbrIn,mem_singleton]
      exact ⟨fun h => uniq _ h.1 h.2,fun h => h ▸ ⟨ha,da⟩⟩
    rw [eq,card_singleton,ite_eq_left down,ite_eq_right (by omega),add_zero]
  rw [ite_eq_right down,zero_add]
  by_cases up : G.dist u v+1 = i
  · rw [ite_eq_left up]
    by_cases start : u = v
    · subst v
      have i1 : i = 1 := by simpa using up.symm
      have eq : nbrIn (G := G) u u 1 = G.neighborFinset u := by
        ext w; simp [mem_nbrIn,dist_eq_one_iff_adj,G.adj_comm]
      simp [i1,eq,reg]
    · have pos : 0 < G.dist u v := by
        by_contra! h
        exact start (conn.dist_eq_zero_iff.mp (by omega))
      obtain ⟨j,dj⟩ : ∃ j, G.dist u v = j+1 := ⟨G.dist u v-1,by omega⟩
      obtain ⟨a,ha,da,rest⟩ := branches G conn girth dj (by omega)
      have eq : nbrIn (G := G) u v i = (G.neighborFinset u).erase a := by
        ext w
        simp only [mem_nbrIn,mem_erase,mem_neighborFinset]
        exact ⟨fun ⟨hw,dw⟩ => ⟨by rintro rfl; omega,hw⟩,
          fun ⟨ne,hw⟩ => ⟨hw, by have := rest _ hw ne; omega⟩⟩
      rw [eq,card_erase_of_mem ((G.mem_neighborFinset u a).mpr ha),card_neighborFinset_eq_degree,
        reg,ite_eq_right (by omega)]
  · rw [ite_eq_right up,card_eq_zero]
    ext w
    simp only [mem_nbrIn,notMem_empty,iff_false,not_and]
    intro hw dw
    have poss := nbr_dist u v w hw
    have same : G.dist u v = i := by omega
    obtain ⟨a,ha,da,rest⟩ := branches G conn girth (j := i-1) (by omega : G.dist u v = i-1+1) (by omega)
    by_cases wa : w = a
    · subst w; omega
    · have := rest _ hw wa; omega

private abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
private noncomputable def D (R : Type) [Zero R] [One R] (i : ℕ) : Mat n R :=
  .of fun u v => if G.dist u v = i then 1 else 0

private lemma recurrence (R : Type) [CommRing R] (conn : G.Connected) (reg : ∀ i, G.degree i = 4)
    (girth : G.egirth = 9) {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ 3) :
    G.adjMatrix R * D G R i = D G R (i+1) + (if i=1 then (4 : R) else 3) • D G R (i-1) := by
  classical
  ext u v
  rw [adjMatrix_mul_apply]
  have count := profile G conn reg girth u v lo hi
  simp only [D,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_boole]
  unfold nbrIn at count
  rw [count]
  split_ifs <;> first | omega | norm_num

private noncomputable def far (u : Fin n) : Finset (Fin n) :=
  univ.filter fun v => 4 < G.dist u v

private lemma one_far (reg : ∀ i, G.degree i = 4) (girth : G.egirth = 9)
    (order : n = 162) (conn : G.Connected) (v : Fin n) : #(far G v) = 1 := by
  classical
  let B := univ.filter fun u => G.dist u v ≤ 4
  have sub : starts G v ∅ 4 ⊆ B := by
    intro w hw
    simp only [starts,mem_image,mem_biUnion,mem_range,mem_paths] at hw
    obtain ⟨⟨u,p⟩,⟨j,hj,len,-,-⟩,rfl⟩ := hw
    have := dist_le p
    change p.length = j at len
    exact mem_filter.mpr ⟨mem_univ _,show G.dist u v ≤ 4 by omega⟩
  have blo := (cover G reg girth v).trans (card_le_card sub)
  have fbr : #B = ∑ i ∈ range 5, #(layer G v i) := by
    rw [card_eq_sum_card_fiberwise (f := fun u => G.dist u v) (s := B) (t := range 5)
      (by intro u hu; have h : G.dist u v ≤ 4 := (mem_filter.mp hu).2; exact mem_range.mpr (show G.dist u v < 5 by omega))]
    apply sum_congr rfl
    intro i hi
    have eq : B.filter (fun u => G.dist u v = i) = layer G v i := by
      ext u
      simp only [B,mem_filter,mem_univ,true_and,mem_layer]
      have := mem_range.mp hi
      constructor
      · exact And.right
      · intro h; exact ⟨by omega,h⟩
    rw [eq]
  have bound (j : ℕ) := card_layer_le conn (fun u => (reg u).le) v j
  simp only [reg] at bound
  have b1 := bound 0
  have b2 := bound 1
  have b3 := bound 2
  have b4 := bound 3
  norm_num [sum_range_succ,layer_zero conn] at fbr b1 b2 b3 b4
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun u => G.dist u v ≤ 4)
  have flip : univ.filter (fun u => ¬ G.dist u v ≤ 4) = far G v := by
    ext w; simp [far,dist_comm (u := w) (v := v)]
  rw [flip,card_univ,Fintype.card_fin] at split
  change #B + _ = n at split
  omega

private abbrev Z := ZMod 11
private noncomputable def J : Mat n Z := .of fun _ _ => 1
private noncomputable def P : Mat n Z := .of fun u v => if v ∈ far G u then 1 else 0

private lemma ball_eq (conn : G.Connected) (reg : ∀ i, G.degree i = 4) (girth : G.egirth = 9) :
    let A := G.adjMatrix Z
    A^4+A^3-9*A^2-6*A+9 = J-P G ∧ D G Z 2 = A^2-4 ∧ D G Z 3 = A^3-7*A := by
  classical
  let A := G.adjMatrix Z
  have d0 : D G Z 0 = 1 := by ext u v; simp [D,Matrix.one_apply,conn.dist_eq_zero_iff]
  have d1 : D G Z 1 = A := by ext u v; simp [D,A,dist_eq_one_iff_adj,adjMatrix_apply]
  have step (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) := recurrence G Z conn reg girth lo hi
  have s1 := step 1 (by decide) (by decide)
  have s2 := step 2 (by decide) (by decide)
  have s3 := step 3 (by decide) (by decide)
  change A * D G Z 1 = D G Z 2 + (4 : Z) • D G Z 0 at s1
  change A * D G Z 2 = D G Z 3 + (3 : Z) • D G Z 1 at s2
  change A * D G Z 3 = D G Z 4 + (3 : Z) • D G Z 2 at s3
  have scal (k : ℕ) (B : Mat n Z) : (k : Z) • B = (k : Mat n Z)*B := by
    rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
  have d2 : D G Z 2 = A^2-4 := by
    rw [d0,d1,show (4 : Z) = ((4 : ℕ) : Z) by rfl,scal] at s1
    rw [eq_sub_of_add_eq s1.symm]; noncomm_ring
  have d3 : D G Z 3 = A^3-7*A := by
    rw [d1,d2,show (3 : Z) = ((3 : ℕ) : Z) by rfl,scal] at s2
    rw [eq_sub_of_add_eq s2.symm]; push_cast; noncomm_ring
  have d4 : D G Z 4 = A^4-10*A^2+12 := by
    rw [d2,d3,show (3 : Z) = ((3 : ℕ) : Z) by rfl,scal] at s3
    rw [eq_sub_of_add_eq s3.symm]; push_cast; noncomm_ring; norm_num
  have summ : D G Z 0 + D G Z 1 + D G Z 2 + D G Z 3 + D G Z 4 = J-P G := by
    ext u v
    simp only [D,J,P,far,mem_filter,mem_univ,true_and,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply]
    by_cases h : G.dist u v ≤ 4
    · interval_cases hdist : G.dist u v <;> simp
    · have h' : 4 < G.dist u v := by omega
      simp [h',show G.dist u v ≠ 0 by omega,show G.dist u v ≠ 1 by omega,
        show G.dist u v ≠ 2 by omega,show G.dist u v ≠ 3 by omega,show G.dist u v ≠ 4 by omega]
  rw [d0,d1,d2,d3,d4] at summ
  refine ⟨?_,d2,d3⟩
  change A^4+A^3-9*A^2-6*A+9 = _
  rw [← summ]; noncomm_ring; norm_num

private lemma antipodes (sing : ∀ i, #(far G i) = 1) :
    P G ^ 2 = 1 ∧ P G*J = J ∧ J*P G = J ∧
      ∀ j ≤ 3, (P G * G.adjMatrix Z ^ j).trace = 0 := by
  classical
  choose s hs using fun i => card_eq_one.mp (sing i)
  have iff_s (i j : Fin n) : j = s i ↔ 4 < G.dist i j := by
    have := Finset.ext_iff.mp (hs i) j
    simpa [far] using this.symm
  have inv (i : Fin n) : s (s i) = i := by
    apply Eq.symm
    rw [iff_s,dist_comm]
    exact (iff_s i (s i)).mp rfl
  have left (T : Mat n Z) (i j : Fin n) : (P G*T) i j = T (s i) j := by
    simp [Matrix.mul_apply,P,hs]
  have right (T : Mat n Z) (i j : Fin n) : (T*P G) i j = T i (s j) := by
    have flip (k : Fin n) : j ∈ far G k ↔ k = s j := by simp [far,iff_s,dist_comm (u := k) (v := j)]
    simp [Matrix.mul_apply,P,flip]
  refine ⟨?_,?_,?_,?_⟩
  · ext i j; rw [pow_two,left]; simp [P,hs,inv,Matrix.one_apply,eq_comm]
  · ext i j; simp [left,J]
  · ext i j; simp [right,J]
  · intro j hj
    have diag (i : Fin n) : (G.adjMatrix Z^j) (s i) i = 0 := by
      rw [adjMatrix_pow_apply_eq_card_walk]
      have hfar := (iff_s i (s i)).mp rfl
      have : IsEmpty {p : G.Walk (s i) i | p.length = j} := ⟨by
        rintro ⟨p,hp⟩
        have h := dist_le p.reverse
        simp only [Walk.length_reverse] at h
        change p.length = j at hp
        omega⟩
      simp
    simp [Matrix.trace,Matrix.diag,left,diag]

private def cubic (a b c d : ℤ) (M : Mat n Z) : Mat n Z :=
  a • (1 : Mat n Z) + b • M + c • M^2 + d • M^3

private lemma polynomial_identity (M : Mat n Z) :
    let F := M^4+M^3-9*M^2-6*M+9
    M^11 = cubic 12005 (-14853) (-6269) 6572 M +
      cubic (-925) 295 (-406) 302 M * F + cubic (-46) 21 (-2) 1 M * (F^2-1) := by
  let f : ℤ[X] := X^4+X^3-9*X^2-6*X+9
  let g (a b c d : ℤ) : ℤ[X] := (a : ℤ[X])+(b : ℤ[X])*X+(c : ℤ[X])*X^2+(d : ℤ[X])*X^3
  have poly : (X : ℤ[X])^11 = g 12005 (-14853) (-6269) 6572 +
      g (-925) 295 (-406) 302 * f + g (-46) 21 (-2) 1 * (f^2-1) := by
    dsimp [g,f]; push_cast; ring
  have ev (a b c d : ℤ) : aeval M (g a b c d) = cubic a b c d M := by
    simp [g,cubic,zsmul_eq_mul]
  have evf : aeval M f = M^4+M^3-9*M^2-6*M+9 := by simp [f,map_ofNat]
  simpa only [map_add,map_sub,map_mul,map_pow,map_one,aeval_X,ev,evf] using congrArg (aeval M) poly

private theorem exclude [Nonempty (Fin n)] (reg : ∀ i, G.degree i = 4) (girth : G.egirth = 9)
    (order : n = 162) : False := by
  classical
  let A := G.adjMatrix Z
  let B := P G
  let F := A^4+A^3-9*A^2-6*A+9
  obtain ⟨bf,d2,d3⟩ := ball_eq G (connected G reg girth order) reg girth
  change F = J-B at bf
  obtain ⟨bsq,bj,jb,btr⟩ := antipodes G (one_far G reg girth order (connected G reg girth order))
  change B^2 = 1 at bsq
  change B*J = J at bj
  change J*B = J at jb
  have jsq : (J : Mat n Z)*J = (162 : ℤ) • J := by
    ext i j; simp [J,Matrix.mul_apply,order]
  have aj : A*J = (4 : ℤ) • J := by
    ext i j; simp [A,J,adjMatrix_mul_apply,reg]
  have fj : F^2-1 = (160 : ℤ) • J := by
    rw [bf,pow_two,sub_mul,mul_sub,mul_sub,←pow_two B,bsq,jsq,jb,bj]
    abel
  have a2j : A^2*J = (16 : ℤ) • J := by
    rw [pow_two,mul_assoc,aj,Matrix.mul_smul,aj,smul_smul]; norm_num
  have a3j : A^3*J = (64 : ℤ) • J := by
    rw [pow_succ',mul_assoc,a2j,Matrix.mul_smul,aj,smul_smul]; norm_num
  have cj (a b c d : ℤ) : cubic a b c d A * J =
      (a+4*b+16*c+64*d) • J := by
    simp only [cubic,add_mul,Matrix.smul_mul,one_mul,aj,a2j,a3j,smul_smul]
    simp only [add_smul]; rw [mul_comm b,mul_comm c,mul_comm d]
  have cb (a b c d : ℤ) : (cubic a b c d A * B).trace = 0 := by
    rw [trace_mul_comm]
    have z (i : ℕ) (h : i ≤ 3) : (B*A^i).trace = 0 := btr _ h
    have z0 := z 0 (by decide)
    have z1 := z 1 (by decide)
    simp only [pow_zero,mul_one] at z0
    simp only [pow_one] at z1
    simp only [cubic,mul_add,Matrix.mul_smul,mul_one,trace_add,trace_smul,z0,z1,z 2 (by decide),
      z 3 (by decide),smul_zero,add_zero]
  have trj : (J : Mat n Z).trace = n := by simp [J,Matrix.trace,Matrix.diag]
  have tr1 : A.trace = 0 := G.trace_adjMatrix Z
  have tr2 : (A^2).trace = 4*(n : Z) := by
    have dist2 : (D G Z 2).trace = 0 := by simp [D,Matrix.trace,Matrix.diag]
    change D G Z 2 = A^2-4 at d2
    have me : A^2 = D G Z 2 + 4 := eq_add_of_sub_eq d2.symm
    rw [me,trace_add,dist2,zero_add]
    rw [show (4 : Mat n Z) = (4 : ℕ) • (1 : Mat n Z) by rw [nsmul_eq_mul]; norm_num,trace_smul]
    simp [nsmul_eq_mul]
  have tr3 : (A^3).trace = 0 := by
    have dist3 : (D G Z 3).trace = 0 := by simp [D,Matrix.trace,Matrix.diag]
    change D G Z 3 = A^3-7*A at d3
    rw [eq_add_of_sub_eq d3.symm,trace_add,dist3,zero_add]
    rw [show (7 : Mat n Z)*A = (7 : ℕ) • A by rw [nsmul_eq_mul]; norm_num,trace_smul,tr1,smul_zero]
  have eq := polynomial_identity A
  change A^11 = _ + _ * F + _ * (F^2-1) at eq
  have te := congrArg Matrix.trace eq
  rw [fj,bf,mul_sub,Matrix.mul_smul,cj,cj,trace_add,trace_add,trace_sub,cb,sub_zero] at te
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have prime := ZMod.trace_pow_card (p := 11) A
  rw [tr1] at prime
  rw [prime] at te
  simp only [cubic,trace_add,trace_smul,tr1,tr2,tr3,trj,trace_one,Fintype.card_fin,order] at te
  norm_num [zsmul_eq_mul] at te
  exact (by decide : (0 : Z) ≠ 1816992) te

/-- A four-regular graph of girth nine has at least 163 vertices. -/
public theorem lower_four_nine : Cage.LowerBound 4 9 163 := by
  intro n hn G spec
  classical
  have weak := CageMooreDiameter.lower_of_diameter (k := 4) (m := 161) (by decide)
    (DegreeDiameterMooreQuartic.upper (d := 4) (by decide)) (by decide)
  by_cases small : n < 162
  · exact weak n small G spec
  have order : n = 162 := by omega
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  apply exclude G _ spec.2 order
  intro v
  rw [← spec.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

end LeapsInBounds.Proofs.CageGirthNine
