module

public import LeapsInBounds.Proofs.ChromaticParityGrid
public import LeapsInBounds.Proofs.ChromaticParityEstimate
import Mathlib.Tactic

/-! # Rounding and parity repair in two shifted layers -/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.ChromaticParityGrid

open Finset ChromaticTripleLattice

private def rounded (x : ℝ) : ℤ := ⌊x+1/2⌋

private def residual (x : ℝ) : ℝ := x-rounded x

private theorem abs_residual (x : ℝ) : |residual x| ≤ 1/2 := by
  apply abs_le.mpr
  have lo := Int.floor_le (x+1/2)
  have hi := Int.lt_floor_add_one (x+1/2)
  dsimp [residual,rounded]
  constructor <;> linarith

private def halfBase (x : ℝ) : ℤ := if 0 ≤ residual x then rounded x else rounded x - 1

private theorem half_error (x : ℝ) :
    |x - ((halfBase x : ℝ) + 1/2)| = 1/2 - |residual x| := by
  obtain ⟨lo,hi⟩ := abs_le.mp (abs_residual x)
  by_cases h : 0 ≤ residual x
  · rw [halfBase,ite_eq_left h,abs_of_nonneg h,abs_of_nonpos (by dsimp [residual] at hi; linarith)]
    dsimp [residual]; ring
  · rw [halfBase,ite_eq_right h,Int.cast_sub,Int.cast_one,abs_of_nonpos (le_of_not_ge h),
      abs_of_nonneg (by dsimp [residual] at lo; linarith)]
    dsimp [residual]; ring

private def site {n} (A : Finset (Fin n)) (u : Grid n) (k : ℤ) : Grid n :=
  fun i => 2*u i + k*shift A i

private def err {n} (A : Finset (Fin n)) (y : Fin n → ℝ) (u : Grid n) (k : ℤ) (i : Fin n) :=
  y i - ((u i : ℝ)+(k : ℝ)*shift A i/2)

private theorem site_err {n} (A : Finset (Fin n)) (y : Fin n → ℝ) (u : Grid n) (k : ℤ) (i) :
    y i - (site A u k i : ℝ)/2 = err A y u k i := by
  simp [site,err]; ring

private theorem repair {n} (A : Finset (Fin n)) (y : Fin n → ℝ) (u : Grid n) (k : ℤ)
    (j : Fin n) (hj : |err A y u k j| ≤ 1/2) :
    ∃ z ∈ lattice A, (∑ i, (y i - (z i : ℝ)/2)^2) ≤
      (∑ i, (err A y u k i)^2) + 1 - 2*|err A y u k j| := by
  classical
  by_cases even : Even (∑ i, u i)
  · refine ⟨site A u k, ⟨u,k,even,fun _ => rfl⟩, ?_⟩
    simp only [site_err]; linarith only [hj]
  let d : ℤ := if 0 ≤ err A y u k j then 1 else -1
  let v : Grid n := fun i => u i + if j=i then d else 0
  have ev : Even (∑ i, v i) := by
    simp only [v,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    rw [Int.even_iff] at even ⊢
    dsimp [d]; split <;> omega
  refine ⟨site A v k,⟨v,k,ev,fun _ => rfl⟩,?_⟩
  have sq (i) : (y i-(site A v k i : ℝ)/2)^2 =
      (err A y u k i)^2 + (if j=i then 1-2*|err A y u k j| else 0) := by
    rw [site_err]
    by_cases same : j=i
    · subst i; simp only [ite_true]
      have E : err A y v k j = err A y u k j - d := by
        simp [err,v]; ring
      rw [E]
      by_cases pos : 0 ≤ err A y u k j
      · simp [d,pos,abs_of_nonneg pos]; ring
      · simp [d,pos,abs_of_nonpos (le_of_not_ge pos)]; ring
    · simp [err,v,same]
  simp only [sq,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  linarith

/-- Covering estimate for a half-shift on at most twelve coordinates.
Unshifted coordinates count twice toward the dimension budget. -/
theorem covering {n} (A : Finset (Fin n)) (ne : A.Nonempty)
    (hs : A.card ≤ 12) (hc : Aᶜ.card ≤ 2) (dim : A.card + 2*Aᶜ.card ≤ 12)
    (p : Space n) : ∃ z ∈ lattice A, dist p (point z) < (113:ℝ)/40 := by
  classical
  let y (i : Fin n) := p i / 2
  let a (i : Fin n) := |residual (y i)|
  let u : Grid n := fun i => rounded (y i)
  let v : Grid n := fun i => if i ∈ A then halfBase (y i) else rounded (y i)
  let tail := ∑ i ∈ Aᶜ, (a i)^2
  have ha (i) : 0 ≤ a i ∧ a i ≤ 1/2 := ⟨abs_nonneg _,abs_residual _⟩
  have htail : tail ≤ (Aᶜ.card:ℝ)/4 := by
    calc tail ≤ ∑ _i ∈ Aᶜ, (1/2:ℝ)^2 :=
           sum_le_sum (fun i _ => (sq_le_sq₀ (ha i).1 (by norm_num)).mpr (ha i).2)
         _ = _ := by simp; ring
  have hc' : (Aᶜ.card:ℝ) ≤ 2 := by exact_mod_cast hc
  have dim' : (A.card:ℝ) + 2*(Aᶜ.card:ℝ) ≤ 12 := by exact_mod_cast dim
  have ordinary (i) : |err A y u 0 i| = a i := by simp [err,u,a,residual]
  have shifted (i) : |err A y v 1 i| = if i ∈ A then 1/2-a i else a i := by
    by_cases h : i ∈ A
    · simpa [err,v,h,shift,a] using half_error (y i)
    · simp [err,v,h,shift,a,residual]
  have sum₀ : (∑ i, (err A y u 0 i)^2) = (∑ i ∈ A, (a i)^2) + tail := by
    simp_rw [← sq_abs (err A y u 0 _),ordinary]
    exact (sum_add_sum_compl A _).symm
  have sum₁ : (∑ i, (err A y v 1 i)^2) = (∑ i ∈ A, (1/2-a i)^2) + tail := by
    simp_rw [← sq_abs (err A y v 1 _),shifted]
    rw [← sum_add_sum_compl A]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [ite_eq_left hi]
    · exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_compl.mp hi)]
  obtain h | h := choose_repair A ne a (fun i _ => ha i) tail
    (by linarith) (by exact_mod_cast hs) (by linarith)
  all_goals
    suffices good : ∃ z ∈ lattice A, (∑ i, (y i-(z i:ℝ)/2)^2) ≤ 127/64 by
      obtain ⟨z,hz,sz⟩ := good
      refine ⟨z,hz,?_⟩
      have total : dist p (point z)^2 = 4*(∑ i, (y i-(z i:ℝ)/2)^2) := by
        rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
        apply sum_congr rfl; intro i _; dsimp [y]; ring
      nlinarith only [sz,total,dist_nonneg (x := p) (y := point z),
        sq_nonneg (dist p (point z) - 113/40)]
  · obtain ⟨j,hj,b⟩ := h
    obtain ⟨z,hz,d⟩ := repair A y u 0 j (by rw [ordinary]; exact (ha _).2)
    rw [sum₀,ordinary] at d
    exact ⟨z,hz,d.trans b⟩
  · obtain ⟨j,hj,b⟩ := h
    obtain ⟨z,hz,d⟩ := repair A y v 1 j (by rw [shifted,ite_eq_left hj]; linarith [(ha j).1])
    rw [sum₁,shifted,ite_eq_left hj] at d
    exact ⟨z,hz,by linarith only [d,b]⟩

/-- In dimension eight the two rounding layers have covering radius one
in undoubled coordinates. The estimate uses the smallest and the
largest of the eight rounding errors. -/
theorem covering_eight (p : Space 8) :
    ∃ z ∈ lattice (univ : Finset (Fin 8)), dist p (point z) ≤ 2 := by
  let A : Finset (Fin 8) := univ
  let y (i : Fin 8) := p i / 2
  let a (i : Fin 8) := |residual (y i)|
  let u : Grid 8 := fun i => rounded (y i)
  let v : Grid 8 := fun i => halfBase (y i)
  let S := ∑ i, a i
  let Q := ∑ i, (a i)^2
  obtain ⟨j,_,hj⟩ := univ.exists_max_image a univ_nonempty
  obtain ⟨k,_,hk⟩ := univ.exists_min_image a univ_nonempty
  let m := a k
  let M := a j
  have ha (i) : 0 ≤ a i ∧ a i ≤ 1/2 := ⟨abs_nonneg _,abs_residual _⟩
  have lo (i) : m ≤ a i := hk i (mem_univ _)
  have hi (i) : a i ≤ M := hj i (mem_univ _)
  have nonneg : 0 ≤ m+M := add_nonneg (ha k).1 (ha j).1
  have width : 0 ≤ M-m ∧ M-m ≤ 1/2 := ⟨sub_nonneg.mpr (lo j),by linarith [(ha j).2,(ha k).1]⟩
  have scale : m+M ≤ 1 := by linarith [(ha j).2,(ha k).2]
  have quadratic : Q ≤ (m+M)*S - 8*m*M := by
    calc Q ≤ ∑ i, ((m+M)*a i - m*M) := sum_le_sum (fun i _ => by
           nlinarith only [mul_nonneg (sub_nonneg.mpr (lo i)) (sub_nonneg.mpr (hi i))])
         _ = _ := by simp [S,sum_sub_distrib,← Finset.mul_sum]; ring
  have convex := mul_nonneg width.1 (show 0 ≤ 1-2*(M-m) by linarith [width.2])
  have sq₀ : (∑ i, (err A y u 0 i)^2) = Q := by
    simp only [A,u,err,Q,a,residual,Int.cast_zero,zero_mul,zero_div,add_zero,sq_abs]
  have abs₁ (i) : |err A y v 1 i| = 1/2 - a i := by
    simpa [A,v,err,shift,a] using half_error (y i)
  have sq₁ : (∑ i, (err A y v 1 i)^2) = Q-S+2 := by
    simp_rw [← sq_abs (err A y v 1 _),abs₁]
    calc (∑ i, (1/2-a i)^2) = ∑ i, ((a i)^2-a i+1/4) := by
           apply sum_congr rfl; intro i _; ring
         _ = _ := by simp [Q,S,sum_add_distrib,sum_sub_distrib]; ring
  suffices hh : ∃ z ∈ lattice A, (∑ i, (y i-(z i:ℝ)/2)^2) ≤ 1 by
    obtain ⟨z,hz,d⟩ := hh
    refine ⟨z,hz,(sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 2)).mp ?_⟩
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
    have eq : (∑ i,(p-point z) i ^ 2) = 4*∑ i,(y i-(z i:ℝ)/2)^2 := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; dsimp [y]; ring
    linarith only [eq,d]
  by_cases small : S ≤ 1+2*(m+M)
  · have mult := mul_le_mul_of_nonneg_left small nonneg
    have H : Q ≤ 2*M := by nlinarith only [quadratic,convex,mult]
    have E : |err A y u 0 j| = M := by simp [u,err,M,a,residual]
    obtain ⟨z,hz,d⟩ := repair A y u 0 j (by rw [E]; exact (ha j).2)
    rw [sq₀,E] at d
    exact ⟨z,hz,by linarith⟩
  · have mult := mul_le_mul_of_nonpos_left (le_of_not_ge small) (sub_nonpos.mpr scale)
    have H : Q - S + 1 + 2*m ≤ 0 := by nlinarith only [quadratic,convex,mult]
    obtain ⟨z,hz,d⟩ := repair A y v 1 k (by rw [abs₁]; linarith [(ha k).1])
    rw [sq₁,abs₁] at d
    exact ⟨z,hz,by dsimp [m] at H; linarith⟩

end LeapsInBounds.Proofs.ChromaticParityGrid
