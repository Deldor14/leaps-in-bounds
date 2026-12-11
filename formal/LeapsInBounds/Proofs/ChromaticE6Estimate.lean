module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # A weighted rounding estimate in dimension six

In the projected E₈ lattice the first five coordinates have unit weight
and the last has weight one third. The extrema of the first five
absolute errors and the last error determine a three-variable upper
bound. Rational interval arithmetic on 32 bins per variable bounds it
by 73/100. All endpoint inequalities are checked by the Lean kernel. -/

namespace LeapsInBounds.Proofs.ChromaticE6Estimate

private def numerator (i j k : ℤ) : ℤ :=
  -15*i*j + (k+1)^2 + (64-i-j)*min (192-6*j) (64-2*k) +
    (i+j+2)*(256-k+min (6*(i+1)) (2*(k+1)))

private theorem table : ∀ i j k : Fin 32, i.val ≤ j.val+1 →
    100 * numerator i.val j.val k.val ≤ 73*3*64^2 := by decide +kernel

private theorem bin {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1/2) :
    ∃ i : Fin 32, (i.val:ℝ) ≤ 64*x ∧ 64*x ≤ (i.val:ℝ)+1 := by
  by_cases top : 64*x ≥ 32
  · exact ⟨31,by norm_num; linarith,by norm_num; linarith [h.2]⟩
  let k := ⌊64*x⌋₊
  have K : (k:ℝ) ≤ 64*x := Nat.floor_le (by linarith [h.1])
  have K' : 64*x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have small : (k:ℝ) < 32 := lt_of_le_of_lt K (lt_of_not_ge top)
  exact ⟨⟨k,by exact_mod_cast small⟩,K,K'.le⟩

/-- Upper bound on the weighted combination of the two repair costs. -/
public theorem envelope {m M d : ℝ} (m0 : 0 ≤ m) (order : m ≤ M) (M1 : M ≤ 1/2)
    (d0 : 0 ≤ d) (d1 : d ≤ 1/2) :
    -5*m*M+d^2/3+(1-m-M)*min (1-2*M) ((1-2*d)/3) +
      (m+M)*(4/3-d/3+min (2*m) (2*d/3)) ≤ 73/100 := by
  obtain ⟨i,il,iu⟩ := bin ⟨m0,order.trans M1⟩
  obtain ⟨j,jl,ju⟩ := bin ⟨m0.trans order,M1⟩
  obtain ⟨k,kl,ku⟩ := bin ⟨d0,d1⟩
  have ij : i.val ≤ j.val+1 := by
    exact_mod_cast (show (i.val:ℝ) ≤ (j.val:ℝ)+1 by linarith)
  have T := table i j k ij
  let I : ℝ := i.val
  let J : ℝ := j.val
  let K : ℝ := k.val
  let U := min (1-2*M) ((1-2*d)/3)
  let V := min (2*m) (2*d/3)
  let X := min (192-6*J) (64-2*K)
  let Y := min (6*(I+1)) (2*(K+1))
  have tx : 192*U ≤ X := by
    apply le_min
    · have h : U ≤ 1-2*M := min_le_left _ _; dsimp [J]; linarith only [h,jl]
    · have h : U ≤ (1-2*d)/3 := min_le_right _ _; dsimp [K]; linarith only [h,kl]
  have ty : 192*V ≤ Y := by
    apply le_min
    · have h : V ≤ 2*m := min_le_left _ _; dsimp [I]; linarith only [h,iu]
    · have h : V ≤ 2*d/3 := min_le_right _ _; dsimp [K]; linarith only [h,ku]
  have hU : 0 ≤ U := le_min (by linarith) (by linarith)
  have hV : 0 ≤ V := le_min (by linarith) (by linarith)
  have a : I*J ≤ (64*m)*(64*M) := mul_le_mul il jl (by dsimp [J]; positivity) (by positivity)
  have b := (sq_le_sq₀ (show 0 ≤ 64*d by positivity) (show 0 ≤ K+1 by dsimp [K]; positivity)).mpr ku
  have c : (64-64*m-64*M)*(192*U) ≤ (64-I-J)*X :=
    mul_le_mul (by dsimp [I,J]; linarith only [il,jl]) tx (by positivity) (by
      dsimp [I,J]; linarith only [il,jl,order,M1])
  have e : (64*m+64*M)*(256-64*d+192*V) ≤ (I+J+2)*(256-K+Y) :=
    mul_le_mul (by dsimp [I,J]; linarith only [iu,ju])
      (by dsimp [K]; linarith only [ty,kl]) (by linarith only [d1,hV]) (by dsimp [I,J]; positivity)
  have T' : 100*(-15*I*J+(K+1)^2+(64-I-J)*X+(I+J+2)*(256-K+Y)) ≤ 73*3*64^2 := by
    dsimp [I,J,K,X,Y]
    unfold numerator at T
    exact_mod_cast T
  change -5*m*M+d^2/3+(1-m-M)*U+(m+M)*(4/3-d/3+V) ≤ _
  nlinarith only [a,b,c,e,T']

open Finset

/-- Either layer has an affordable parity repair. In the first five
coordinates use a largest (or smallest) error; the light coordinate
of weight one third gives another candidate in either layer. -/
public theorem choose_six (a : Fin 5 → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1/2)
    (d : ℝ) (hd : 0 ≤ d ∧ d ≤ 1/2) :
    (∃ j, (∑ i, (a i)^2) + d^2/3 + (1-2*a j) ≤ 73/100) ∨
    (∑ i, (a i)^2) + d^2/3 + (1-2*d)/3 ≤ 73/100 ∨
    (∃ k, (∑ i, (1/2-a i)^2) + (1/2-d)^2/3 + 2*a k ≤ 73/100) ∨
    (∑ i, (1/2-a i)^2) + (1/2-d)^2/3 + 2*d/3 ≤ 73/100 := by
  classical
  obtain ⟨j,_,hj⟩ := univ.exists_max_image a univ_nonempty
  obtain ⟨k,_,hk⟩ := univ.exists_min_image a univ_nonempty
  let m := a k
  let M := a j
  let S := ∑ i, a i
  let Q := ∑ i, (a i)^2
  let V := ∑ i, (1/2-a i)^2
  let U₀ := min (1-2*M) ((1-2*d)/3)
  let U₁ := min (2*m) (2*d/3)
  have width : m ≤ M := hj k (mem_univ _)
  have norm : Q ≤ (m+M)*S - 5*m*M := by
    calc Q ≤ ∑ i, ((m+M)*a i - m*M) := sum_le_sum (fun i _ => by
           nlinarith only [mul_nonneg (sub_nonneg.mpr (hk i (mem_univ _))) (sub_nonneg.mpr (hj i (mem_univ _)))])
         _ = _ := by simp [S,sum_sub_distrib,← Finset.mul_sum]; ring
  have V' : V=Q-S+5/4 := by
    calc V = ∑ i, ((a i)^2-a i+1/4) := by apply sum_congr rfl; intro i _; ring
         _ = _ := by simp [Q,S,sum_add_distrib,sum_sub_distrib]; ring
  have env := envelope (ha k).1 width (ha j).2 hd.1 hd.2
  change -5*m*M+d^2/3+(1-m-M)*U₀+(m+M)*(4/3-d/3+U₁) ≤ 73/100 at env
  let lo := Q+d^2/3+U₀
  let hi := V+(1/2-d)^2/3+U₁
  have mix : (1-m-M)*lo+(m+M)*hi ≤ 73/100 := by
    dsimp [lo,hi]; rw [V']; nlinarith only [env,norm]
  have choice : lo ≤ 73/100 ∨ hi ≤ 73/100 := by
    have a₀ : 0 ≤ m+M := add_nonneg (ha k).1 (ha j).1
    have a₁ : 0 ≤ 1-m-M := by linarith [(ha k).2,(ha j).2]
    by_cases h : lo ≤ hi
    · exact Or.inl (by nlinarith only [mix,mul_nonneg a₀ (sub_nonneg.mpr h)])
    · exact Or.inr (by nlinarith only [mix,mul_nonneg a₁ (sub_nonneg.mpr (le_of_not_ge h))])
  rcases choice with h | h
  · by_cases c : 1-2*M ≤ (1-2*d)/3
    · exact Or.inl ⟨j, by simpa [lo,U₀,min_eq_left c] using h⟩
    · exact Or.inr (Or.inl (by simpa [lo,U₀,min_eq_right (le_of_not_ge c)] using h))
  · by_cases c : 2*m ≤ 2*d/3
    · exact Or.inr (Or.inr (Or.inl ⟨k,by simpa [hi,U₁,min_eq_left c,V,m] using h⟩))
    · exact Or.inr (Or.inr (Or.inr (by simpa [hi,U₁,min_eq_right (le_of_not_ge c),V] using h)))

end LeapsInBounds.Proofs.ChromaticE6Estimate
