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
# Arithmetic obstructions for regular cages of girth six

The incidence matrix at half-order 43 would give a projective plane
of order six. At half-order 44 each point has a unique noncollinear
partner. The corresponding involution makes the Gram determinant a
nonsquare. These two obstructions establish the O'Keefe–Wong bound.
-/

namespace LeapsInBounds.Proofs.CageBiplane

open Finset Matrix Polynomial SimpleGraph
private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℚ
private def J {m : ℕ} : Mat m := .of fun _ _ => 1

private lemma rank_one_det {m : ℕ} (b : ℚ) :
    (1+b • (J : Mat m)).det = 1+m*b := by
  let U : Matrix (Fin m) (Fin 1) ℚ := .of fun _ _ => 1
  let V : Matrix (Fin 1) (Fin m) ℚ := .of fun _ _ => b
  have uv : U*V = b • J := by ext i j; simp [U,V,J,Matrix.mul_apply]
  rw [←uv,det_one_add_mul_comm,det_fin_one]
  simp [U,V,Matrix.mul_apply,nsmul_eq_mul]

/-- At excess two in girth six, the antipodal matching gives an exact
determinant identity. The two sides of the graph have size `2*h`. -/
private lemma matching_determinant {m h q : ℕ} (hq : 2 ≤ q) (size : m = 2*h)
    (order : m = q*(q+1)+2) (A P : Mat m) (qq : P^2=1) (tr : P.trace=0)
    (pj : P*J=J) (gram : A*Aᵀ = (q : ℚ) • (1 : Mat m)-P+J) :
    ((q : ℚ)-1)*A.det^2 = (((q : ℚ)-1)*(q+1))^h * (q+1)^2 := by
  let p : ℚ[X] := X-C 1
  let r : ℚ[X] := X-C (-1)
  have ann : aeval P (p*r) = 0 := by
    have pr : p*r = X^2-1 := by dsimp [p,r]; simp; ring
    rw [pr,map_sub,map_pow,aeval_X,map_one,qq,sub_self]
  obtain ⟨i,j,hc⟩ := CageRationalSpectrum.two_factors P p r (monic_X_sub_C _) (monic_X_sub_C _)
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
  have ih : i = h := by omega
  have jh : j = h := by omega
  let S := (q : ℚ) • (1 : Mat m)-P
  have sd : S.det = (((q : ℚ)-1)*(q+1))^h := by
    have cp := P.eval_charpoly (q : ℚ)
    rw [hc,ih,jh] at cp
    have scalar : Matrix.scalar (Fin m) (q : ℚ) = (q : ℚ) • (1 : Mat m) := by
      rw [Matrix.scalar_apply]
      ext a b; by_cases e : a=b <;> simp [e]
    change ((q : ℚ) • (1 : Mat m)-P).det = _
    rw [←scalar,←cp]; simp [p,r,mul_pow]
  have sj : S*J = ((q : ℚ)-1) • J := by
    dsimp [S]; rw [sub_mul,Matrix.smul_mul,one_mul,pj]; module
  have nq : (q : ℚ)-1 ≠ 0 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have fact : A*Aᵀ = S*(1+(1/((q : ℚ)-1)) • J) := by
    rw [mul_add,mul_one,Matrix.mul_smul,sj,smul_smul,one_div,inv_mul_cancel₀ nq,one_smul,gram]
  have det := congrArg Matrix.det fact
  rw [det_mul,det_transpose,det_mul,sd,rank_one_det] at det
  have order' : (m : ℚ) = (q : ℚ)*(q+1)+2 := by exact_mod_cast order
  rw [order'] at det
  rw [pow_two A.det,det]; field_simp [nq]; ring

/-- If the half-order is divisible by four, the degree minus two is a square. -/
private lemma even_matching_square {m h q : ℕ} (hq : 2 ≤ q) (size : m = 4*h)
    (order : m = q*(q+1)+2) (A P : Mat m) (qq : P^2=1) (tr : P.trace=0)
    (pj : P*J=J) (gram : A*Aᵀ = (q : ℚ) • (1 : Mat m)-P+J) :
    IsSquare (q-1) := by
  have det := matching_determinant hq (h := 2*h) (by omega) order A P qq tr pj gram
  let z : ℚ := (q+1)*(((q : ℚ)-1)*(q+1))^h
  have pos : (0 : ℚ) < (q : ℚ)-1 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have nz : z ≠ 0 := by dsimp [z]; positivity
  have eq : ((q : ℚ)-1)*A.det^2 = z^2 := by
    rw [det,show 2*h = h*2 by omega,pow_mul]; dsimp [z]; ring
  have da : A.det ≠ 0 := by
    intro zero; rw [zero] at eq; simp at eq
    exact (pow_ne_zero 2 nz) eq.symm
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨z/A.det,?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  field_simp [da]; nlinarith only [eq]

private lemma common_unique {n : ℕ} (G : SimpleGraph (Fin n)) (girth : G.egirth=6)
    {x y a b : Fin n} (xy : x≠y) (xa : G.Adj x a) (ya : G.Adj y a)
    (xb : G.Adj x b) (yb : G.Adj y b) : a=b := by
  let p := SimpleGraph.Walk.cons xa (SimpleGraph.Walk.cons ya.symm SimpleGraph.Walk.nil)
  let r := SimpleGraph.Walk.cons xb (SimpleGraph.Walk.cons yb.symm SimpleGraph.Walk.nil)
  have hp : p.IsPath := by simp [p,xy,xa.ne,ya.ne.symm]
  have hr : r.IsPath := by simp [r,xy,xb.ne,yb.ne.symm]
  have eq := MooreBound.eq_of_isPath (n := 4) (by rw [girth]; decide) hp hr (by simp [p,r])
  simpa [p,r] using congrArg SimpleGraph.Walk.snd eq

private lemma incidence {n m d : ℕ} (hd : 0 < d) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (reg : ∀ i, G.degree i = d) (girth : G.egirth=6) (bip : G.IsBipartite) (ord : n=m+m) :
    ∃ B : Matrix (Fin m) (Fin m) ℕ, (∀ i j, B i j ≤ 1) ∧ (∀ i, ∑ j,B i j=d) ∧
      (∀ j, ∑ i,B i j=d) ∧ ∀ i j, i≠j → (B*Bᵀ) i j ≤ 1 := by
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
  have bal : #S = #T := Nat.eq_of_mul_eq_mul_right hd deg
  have sizes := card_add_card_compl S
  change #S+#T = _ at sizes
  rw [Fintype.card_fin] at sizes
  let f : Fin m ≃ ↑S := Fintype.equivOfCardEq (by simp; omega)
  let g : Fin m ≃ ↑T := Fintype.equivOfCardEq (by simp; omega)
  let B : Matrix (Fin m) (Fin m) ℕ := .of fun i j => if G.Adj (f i) (g j) then 1 else 0
  have total {U : Finset (Fin n)} (h : Fin m ≃ ↑U) {v : Fin n} (sub : G.neighborFinset v ⊆ U) :
      (∑ i, if G.Adj v (h i) then (1 : ℕ) else 0) = d := by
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
    change (∑ i, if G.Adj (f i) (g j) then (1 : ℕ) else 0) = d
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

private lemma missing {m q : ℕ} (B : Matrix (Fin m) (Fin m) ℕ) (bit : ∀ i j,B i j ≤ 1)
    (row : ∀ i, ∑ j,B i j=q+1) (col : ∀ j, ∑ i,B i j=q+1)
    (overlap : ∀ i j,i≠j → (B*Bᵀ) i j ≤ 1) :
    ∃ C : Mat m, ∃ E : Fin m → Finset (Fin m), (∀ i, #(E i)+(q+1)^2 = m+q) ∧
      (∀ i, i ∉ E i) ∧ (∀ i j, j ∈ E i ↔ i ∈ E j) ∧
      C*Cᵀ = (q : ℚ) • (1 : Mat m) + J - .of (fun i j => if j ∈ E i then 1 else 0) := by
  let M := B*Bᵀ
  let E (i : Fin m) := univ.filter (fun j => j≠i ∧ M i j=0)
  have diagonal (i : Fin m) : M i i = q+1 := by
    change (B*Bᵀ) i i=q+1
    rw [Matrix.mul_apply,←row i]
    apply sum_congr rfl; intro j _
    rw [transpose_apply]
    have := bit i j; interval_cases h : B i j <;> decide
  have sums (i : Fin m) : ∑ j,M i j = (q+1)^2 := by
    dsimp [M]; simp only [Matrix.mul_apply,transpose_apply]
    rw [sum_comm]
    simp only [←mul_sum,col,←sum_mul,row]; ring
  have entry (i j : Fin m) :
      M i j + (if j ∈ E i then 1 else 0) = (if i=j then q else 0)+1 := by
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

/-- A bipartite graph at either of the first two even orders forces
the projective-plane parameter to be a sum of two squares. -/
public theorem incidence_necessary {m n q : ℕ} (hq : 2 ≤ q) (div4 : 4 ∣ q*(q+1)+2)
    (size : m=q*(q+1)+1 ∨ m=q*(q+1)+2) (ord : n=m+m)
    (G : SimpleGraph (Fin n)) (spec : Cage.IsRegularOfGirth G (q+1) 6)
    (bip : G.IsBipartite) : ∃ a b : ℕ, q=a^2+b^2 := by
  classical
  have reg (i : Fin n) : G.degree i = q+1 := by
    rw [←spec.1 i,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  obtain ⟨B,bit,row,col,overlap⟩ := incidence (by omega : 0<q+1) G reg spec.2 bip ord
  obtain ⟨C,E,ec,loopless,sym,gram⟩ := missing (q := q) B bit row col overlap
  rcases size with size | size
  · have zero (i : Fin m) : E i = ∅ := card_eq_zero.mp (by nlinarith only [ec i,size])
    apply CagePlaneSix.bruck_ryser (by omega) (by simpa [size,Nat.add_assoc] using div4) C
    ext i j
    simpa [zero,J,Matrix.add_apply,Matrix.sub_apply] using congrArg (fun T : Mat m => T i j) gram
  · have single (i : Fin m) : ∃ w, E i = {w} := card_eq_one.mp (by nlinarith only [ec i,size])
    choose s hs using single
    have inv (i : Fin m) : s (s i) = i := by
      have mem : s i ∈ E i := by simp [hs]
      simpa [hs,eq_comm] using (sym i (s i)).mp mem
    let P : Mat m := .of fun i j => if j ∈ E i then 1 else 0
    have left (T : Mat m) (i j : Fin m) : (P*T) i j = T (s i) j := by
      simp [P,Matrix.mul_apply,hs]
    obtain ⟨h,hh⟩ := div4
    have square : IsSquare (q-1) := by
      apply even_matching_square hq (size.trans hh) size C P
      · ext i j; rw [pow_two,left]; simp [P,hs,inv,Matrix.one_apply,eq_comm]
      · simp [P,Matrix.trace,Matrix.diag,loopless]
      · ext i j; rw [left]; rfl
      · change C*Cᵀ = _+_-P at gram; rw [gram]; abel
    obtain ⟨w,hw⟩ := square
    exact ⟨1,w,by simp [pow_two]; omega⟩

private lemma exclude_size {m n : ℕ} (size : m=43 ∨ m=44) (ord : n=m+m)
    (G : SimpleGraph (Fin n)) (spec : Cage.IsRegularOfGirth G 7 6) : False := by
  have bip : G.IsBipartite := by
    rcases size with h | h
    · exact (CageSmallExcessBipartite.bipartite_and_even (r := 3) (d := 7) (e := 0)
        (by decide) (by decide) ((show n = 86 by omega).trans (by decide)) G spec).1
    · exact (CageSmallExcessBipartite.bipartite_and_even (r := 3) (d := 7) (e := 2)
        (by decide) (by decide) ((show n = 88 by omega).trans (by decide)) G spec).1
  obtain ⟨a,b,eq⟩ := incidence_necessary (q := 6) (by decide) (by decide) size ord G spec bip
  have ha : a≤2 := by nlinarith
  have hb : b≤2 := by nlinarith
  interval_cases a <;> interval_cases b <;> contradiction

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
