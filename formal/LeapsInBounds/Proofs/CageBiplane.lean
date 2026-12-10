module

public import LeapsInBounds.Proofs.CagePlaneSix
public import LeapsInBounds.Proofs.CageSmallExcessBipartite
import LeapsInBounds.Proofs.CageRationalSpectrum
import LeapsInBounds.Proofs.CageMooreDiameter
import all LeapsInBounds.Proofs.CageEvenLayers
import all LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# The seven-regular cage of girth six

The incidence matrix at half-order 43 would give a projective plane
of order six. At half-order 44 each point has a unique noncollinear
partner. The corresponding involution makes the Gram determinant a
nonsquare. These two obstructions establish the O'Keefe–Wong bound.
-/

namespace LeapsInBounds.Proofs.CageBiplane

open Finset Matrix Polynomial SimpleGraph
private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℚ
private def J {m : ℕ} : Mat m := .of fun _ _ => 1

private lemma rank_one_det : (1+(1/5 : ℚ) • (J : Mat 44)).det = 49/5 := by
  let U : Matrix (Fin 44) (Fin 1) ℚ := .of fun _ _ => 1
  let V : Matrix (Fin 1) (Fin 44) ℚ := .of fun _ _ => 1/5
  have uv : U*V = (1/5 : ℚ) • J := by ext i j; simp [U,V,J,Matrix.mul_apply]
  rw [←uv,det_one_add_mul_comm,det_fin_one]
  norm_num [U,V,Matrix.mul_apply]

private lemma impossible_matching_gram (A P : Mat 44) (qq : P^2=1) (tr : P.trace=0)
    (pj : P*J=J) (gram : A*Aᵀ = (6 : ℚ) • (1 : Mat 44)-P+J) : False := by
  let p : ℚ[X] := X-C 1
  let q : ℚ[X] := X-C (-1)
  have ann : aeval P (p*q) = 0 := by
    have pq : p*q = X^2-1 := by dsimp [p,q]; simp; ring
    rw [pq,map_sub,map_pow,aeval_X,map_one,qq,sub_self]
  obtain ⟨i,j,hc⟩ := CageRationalSpectrum.two_factors P p q (monic_X_sub_C _) (monic_X_sub_C _)
    (irreducible_X_sub_C _) (irreducible_X_sub_C _) ann
  have len := congrArg natDegree hc
  rw [charpoly_natDegree_eq_dim,natDegree_mul (pow_ne_zero _ (monic_X_sub_C _).ne_zero)
    (pow_ne_zero _ (monic_X_sub_C _).ne_zero),natDegree_pow,natDegree_pow] at len
  simp only [natDegree_X_sub_C,Fintype.card_fin,mul_one] at len
  have te := P.trace_eq_neg_charpoly_nextCoeff
  rw [tr,hc,((monic_X_sub_C _).pow i).nextCoeff_mul ((monic_X_sub_C _).pow j),
    (monic_X_sub_C _).nextCoeff_pow,(monic_X_sub_C _).nextCoeff_pow] at te
  simp only [nextCoeff_X_sub_C,nsmul_eq_mul,neg_neg,mul_one,mul_neg,neg_add_rev] at te
  have eq : i = j := by exact_mod_cast (show (i : ℚ) = j by linarith)
  have i22 : i = 22 := by omega
  have j22 : j = 22 := by omega
  let S := (6 : ℚ) • (1 : Mat 44)-P
  have sd : S.det = (35 : ℚ)^22 := by
    have h := P.eval_charpoly 6
    rw [hc,i22,j22] at h
    change ((6 : ℚ) • (1 : Mat 44)-P).det = _
    have six : Matrix.scalar (Fin 44) (6 : ℚ) = (6 : ℚ) • (1 : Mat 44) := by
      ext a b; by_cases e : a=b <;> simp [Matrix.scalar_apply,e]
    rw [←six,←h]; norm_num [p,q]
  have sj : S*J = (5 : ℚ) • J := by
    dsimp [S]; rw [sub_mul,Matrix.smul_mul,one_mul,pj]; module
  have fact : A*Aᵀ = S*(1+(1/5 : ℚ) • J) := by
    rw [mul_add,mul_one,Matrix.mul_smul,sj,smul_smul]; norm_num [gram,S]
  have det := congrArg Matrix.det fact
  rw [det_mul,det_transpose,det_mul,sd,rank_one_det] at det
  have nz : A.det ≠ 0 := by intro z; rw [z] at det; norm_num at det
  have square : IsSquare ((5 : ℕ) : ℚ) := by
    refine ⟨7*35^11/A.det,?_⟩
    field_simp [nz]; norm_num; norm_num at det; nlinarith only [det]
  exact Nat.prime_five.not_isSquare (Rat.isSquare_natCast_iff.mp square)

private lemma common_unique {n : ℕ} (G : SimpleGraph (Fin n)) (girth : G.egirth=6)
    {x y a b : Fin n} (xy : x≠y) (xa : G.Adj x a) (ya : G.Adj y a)
    (xb : G.Adj x b) (yb : G.Adj y b) : a=b := by
  let p := SimpleGraph.Walk.cons xa (SimpleGraph.Walk.cons ya.symm SimpleGraph.Walk.nil)
  let r := SimpleGraph.Walk.cons xb (SimpleGraph.Walk.cons yb.symm SimpleGraph.Walk.nil)
  have hp : p.IsPath := by simp [p,xy,xa.ne,ya.ne.symm]
  have hr : r.IsPath := by simp [r,xy,xb.ne,yb.ne.symm]
  have eq := MooreBound.eq_of_isPath (n := 4) (by rw [girth]; decide) hp hr (by simp [p,r])
  simpa [p,r] using congrArg SimpleGraph.Walk.snd eq

private lemma incidence {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (reg : ∀ i, G.degree i = 7) (girth : G.egirth=6) (bip : G.IsBipartite) (ord : n=m+m) :
    ∃ B : Matrix (Fin m) (Fin m) ℕ, (∀ i j, B i j ≤ 1) ∧ (∀ i, ∑ j,B i j=7) ∧
      (∀ j, ∑ i,B i j=7) ∧ ∀ i j, i≠j → (B*Bᵀ) i j ≤ 1 := by
  classical
  obtain ⟨col⟩ := bip
  let S := univ.filter (fun v => col v = 0)
  let T := Sᶜ
  have part : G.IsBipartiteWith (S : Set (Fin n)) (T : Set (Fin n)) := by
    constructor
    · dsimp [T]; rw [coe_compl]; exact disjoint_compl_right
    · intro u v uv
      have ne := col.valid uv
      simp only [T,mem_coe,mem_compl,S,mem_filter,mem_univ,true_and]
      have hu := (col u).isLt
      have hv := (col v).isLt
      by_cases h : col u = 0
      · exact Or.inl ⟨h,fun hv => ne (h.trans hv.symm)⟩
      · refine Or.inr ⟨h,?_⟩
        apply Fin.ext; change (col v).val = 0
        have hu' : (col u).val ≠ 0 := fun h' => h (Fin.ext h')
        have ne' : (col u).val ≠ (col v).val := fun h' => ne (Fin.ext h')
        omega
  have deg := G.isBipartiteWith_sum_degrees_eq (s := S) (t := T) part
  simp only [reg,sum_const,nsmul_eq_mul] at deg
  have bal : #S = #T := Nat.eq_of_mul_eq_mul_right (by decide : 0<7) deg
  have sizes := card_add_card_compl S
  change #S+#T = _ at sizes
  rw [Fintype.card_fin] at sizes
  let f : Fin m ≃ ↑S := Fintype.equivOfCardEq (by simp; omega)
  let g : Fin m ≃ ↑T := Fintype.equivOfCardEq (by simp; omega)
  let B : Matrix (Fin m) (Fin m) ℕ := .of fun i j => if G.Adj (f i) (g j) then 1 else 0
  have total {U : Finset (Fin n)} (h : Fin m ≃ ↑U) {v : Fin n} (sub : G.neighborFinset v ⊆ U) :
      (∑ i, if G.Adj v (h i) then (1 : ℕ) else 0) = 7 := by
    rw [h.sum_comp (fun j => if G.Adj v (j : Fin n) then 1 else 0),
      Finset.sum_coe_sort U (fun j => if G.Adj v j then (1 : ℕ) else 0),sum_boole]
    have eq : U.filter (G.Adj v) = G.neighborFinset v := by
      ext w; simp only [mem_filter,mem_neighborFinset]
      exact ⟨And.right,fun e => ⟨sub ((G.mem_neighborFinset v w).mpr e),e⟩⟩
    rw [eq,card_neighborFinset_eq_degree,reg]; norm_num
  have neighbors {u v : Fin n} (uv : G.Adj u v) : u∈S ↔ v∈T := by
    rcases part.mem_of_adj uv with h | h
    · exact ⟨fun _ => h.2,fun _ => h.1⟩
    · have h' : u ∉ S ∧ v ∉ T := by simpa [T] using h
      tauto
  refine ⟨B,fun i j => by simp [B]; split <;> decide,?_,?_,?_⟩
  · intro i
    apply total g
    intro w hw; exact (neighbors ((G.mem_neighborFinset _ w).mp hw)).mp (f i).property
  · intro j
    change (∑ i, if G.Adj (f i) (g j) then (1 : ℕ) else 0) = 7
    simp_rw [G.adj_comm (u := (f _ : Fin n)) (v := (g j : Fin n))]
    apply total f
    intro w hw; exact (neighbors ((G.mem_neighborFinset _ w).mp hw).symm).mpr (g j).property
  · intro i j ij
    have eq : (B*Bᵀ) i j = #(univ.filter (fun t => G.Adj (f i) (g t) ∧ G.Adj (f j) (g t))) := by
      have prod (t : Fin m) : B i t * Bᵀ t j =
          if G.Adj (f i) (g t) ∧ G.Adj (f j) (g t) then 1 else 0 := by
        simp only [B,of_apply,transpose_apply]; split_ifs <;> simp_all
      simp only [Matrix.mul_apply,prod,sum_boole,Nat.cast_id]
    rw [eq]; apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ia,ja⟩ := (mem_filter.mp ha).2
    obtain ⟨ib,jb⟩ := (mem_filter.mp hb).2
    exact g.injective (Subtype.ext (common_unique G girth (fun h => ij (f.injective (Subtype.ext h))) ia ja ib jb))

private lemma missing {m : ℕ} (B : Matrix (Fin m) (Fin m) ℕ) (bit : ∀ i j,B i j ≤ 1)
    (row : ∀ i, ∑ j,B i j=7) (col : ∀ j, ∑ i,B i j=7)
    (overlap : ∀ i j,i≠j → (B*Bᵀ) i j ≤ 1) :
    ∃ C : Mat m, ∃ E : Fin m → Finset (Fin m), (∀ i, #(E i)+49 = m+6) ∧
      (∀ i, i ∉ E i) ∧ (∀ i j, j ∈ E i ↔ i ∈ E j) ∧
      C*Cᵀ = (6 : ℚ) • (1 : Mat m) + J - .of (fun i j => if j ∈ E i then 1 else 0) := by
  let M := B*Bᵀ
  let E (i : Fin m) := univ.filter (fun j => j≠i ∧ M i j=0)
  have diagonal (i : Fin m) : M i i = 7 := by
    change (B*Bᵀ) i i=7
    rw [Matrix.mul_apply,←row i]
    apply sum_congr rfl; intro j _
    rw [transpose_apply]
    have := bit i j; interval_cases h : B i j <;> decide
  have sums (i : Fin m) : ∑ j,M i j = 49 := by
    dsimp [M]; simp only [Matrix.mul_apply,transpose_apply]
    rw [sum_comm]
    simp only [←mul_sum,col,←sum_mul,row]; decide
  have entry (i j : Fin m) :
      M i j + (if j ∈ E i then 1 else 0) = (if i=j then 6 else 0)+1 := by
    by_cases ij : i=j
    · subst j; simp [E,diagonal]
    · have h := overlap i j ij
      change M i j ≤ 1 at h
      by_cases zero : M i j = 0 <;> simp [E,zero,ij,Ne.symm ij]
      omega
  let C := (Nat.castRingHom ℚ).mapMatrix B
  refine ⟨C,E,?_,by simp [E],?_,?_⟩
  · intro i
    have h := sum_congr (s₁ := univ) rfl fun j _ => entry i j
    simp [sum_add_distrib,sums] at h
    omega
  · intro i j
    have hs : M i j = M j i := by
      change (B*Bᵀ) i j = (B*Bᵀ) j i
      rw [Matrix.mul_apply,Matrix.mul_apply]; simp [mul_comm]
    simp [E,hs,ne_comm]
  · ext i j
    have cm : (C*Cᵀ) i j = (M i j : ℚ) := by
      change ((Nat.castRingHom ℚ).mapMatrix B * (Nat.castRingHom ℚ).mapMatrix Bᵀ) i j = _
      rw [←map_mul]
      rfl
    rw [cm,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply]
    simp only [J,of_apply,smul_eq_mul]
    have h := entry i j
    split_ifs at h ⊢ <;> norm_num at h ⊢ <;> exact_mod_cast (by omega : M i j = _)

private lemma exclude_size {m n : ℕ} (size : m=43 ∨ m=44) (ord : n=m+m)
    (G : SimpleGraph (Fin n)) (spec : Cage.IsRegularOfGirth G 7 6) : False := by
  classical
  have reg (i : Fin n) : G.degree i = 7 := by
    rw [←spec.1 i,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  have bip : G.IsBipartite := by
    rcases size with h | h
    · exact (CageSmallExcessBipartite.bipartite_and_even (r := 3) (d := 7) (e := 0)
        (by decide) (by decide) ((show n = 86 by omega).trans (by decide)) G spec).1
    · exact (CageSmallExcessBipartite.bipartite_and_even (r := 3) (d := 7) (e := 2)
        (by decide) (by decide) ((show n = 88 by omega).trans (by decide)) G spec).1
  obtain ⟨B,bit,row,col,overlap⟩ := incidence G reg spec.2 bip ord
  obtain ⟨C,E,ec,loopless,sym,gram⟩ := missing B bit row col overlap
  rcases size with rfl | rfl
  · have zero (i : Fin 43) : E i = ∅ := card_eq_zero.mp (by have := ec i; omega)
    apply CagePlaneSix.no_plane_matrix C
    ext i j
    simpa [zero,J,Matrix.add_apply,Matrix.sub_apply] using congrArg (fun T : Mat 43 => T i j) gram
  · have single (i : Fin 44) : ∃ w, E i = {w} := card_eq_one.mp (by have := ec i; omega)
    choose s hs using single
    have inv (i : Fin 44) : s (s i) = i := by
      have m : s i ∈ E i := by simp [hs]
      have r := (sym i (s i)).mp m
      simpa [hs,eq_comm] using r
    let P : Mat 44 := .of fun i j => if j ∈ E i then 1 else 0
    have left (T : Mat 44) (i j : Fin 44) : (P*T) i j = T (s i) j := by
      simp [P,Matrix.mul_apply,hs]
    apply impossible_matching_gram C P
    · ext i j
      rw [pow_two,left]
      simp [P,hs,inv,Matrix.one_apply,eq_comm]
    · simp [P,Matrix.trace,Matrix.diag,loopless]
    · ext i j; rw [left]; rfl
    · change C*Cᵀ = _+_-P at gram; rw [gram]; abel

/-- Together with the 90-vertex construction, this gives the exact
order of the seven-regular cage of girth six. -/
public theorem lower_seven_six : Cage.LowerBound 7 6 90 := by
  apply CageMooreDiameter.round_odd (by decide : Odd 7) (by decide : Odd 89)
  intro n hn G spec
  by_cases lo : n < 88
  · have h : Cage.LowerBound 7 6 88 := by
      apply CageMooreDiameter.round_odd (by decide : Odd 7) (by decide : Odd 87)
      intro n hn G spec
      by_cases small : n < 86
      · exact MooreBound.lower_7_6 n small G spec
      · exact exclude_size (m := 43) (Or.inl rfl) (by omega) G spec
    exact h n lo G spec
  · exact exclude_size (m := 44) (Or.inr rfl) (by omega) G spec

end LeapsInBounds.Proofs.CageBiplane
