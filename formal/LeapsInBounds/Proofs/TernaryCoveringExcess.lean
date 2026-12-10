module

public import LeapsInBounds.Proofs.TernaryCoveringShellCG
import Mathlib.Tactic

/-! Ternary excess bounds for radius-one coverings, after
L. Habsieger, *Some new lower bounds for ternary covering codes* (1996),
Theorems 9 and 11. Shell intersection numbers come from the registry's existing
ternary Hamming scheme. -/
namespace LeapsInBounds.Proofs.TernaryCoveringExcess
open Finset TernaryCoveringShellCG TernaryCoveringCode
private abbrev W := Word3
private def K {n : ℕ} (r : ℕ) (x y : W n) : ℤ := if hammingDist x y = r then 1 else 0
private def sh {n : ℕ} (r : ℕ) (f : W n → ℤ) (x : W n) : ℤ := ∑ y, K r x y * f y

private theorem ksym {n : ℕ} (r : ℕ) (x y : W n) : K r x y = K r y x := by
  simp only [K,hammingDist_comm x y]

private theorem sh0 {n : ℕ} (f : W n → ℤ) (x : W n) : sh 0 f x = f x := by
  classical
  simp [sh,K,hammingDist_eq_zero,ite_mul]

private theorem positive {n : ℕ} (r : ℕ) (f : W n → ℤ) (hf : ∀ x, 0 ≤ f x) (x : W n) :
    0 ≤ sh r f x := by
  exact sum_nonneg fun y _ => mul_nonneg (by unfold K; split <;> decide) (hf y)

private theorem row {n : ℕ} (r : ℕ) (x : W n) : ∑ y, K r x y = (sphereVol3 n r : ℤ) := by
  have h := card_sphere3 x r
  rw [sphere3,card_filter] at h
  simp only [K,hammingDist_comm x]
  exact_mod_cast h

private theorem adjoint {n : ℕ} (r : ℕ) (f g : W n → ℤ) :
    ∑ x, f x * sh r g x = ∑ x, g x * sh r f x := by
  unfold sh; simp_rw [mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ksym r y x]; ring

private theorem sum_sh {n : ℕ} (r : ℕ) (f : W n → ℤ) :
    ∑ x, sh r f x = (sphereVol3 n r : ℤ) * ∑ x, f x := by
  have h := adjoint r (fun _ => 1) f
  simp only [one_mul, sh, mul_one, row, ← sum_mul] at h
  exact h.trans (mul_comm _ _)

private theorem gram {n : ℕ} (r : ℕ) (x z : W n) :
    ∑ y, K r x y * K 1 y z = (shellInterVol3 n (hammingDist x z) r 1 : ℤ) := by
  have h := card_sphere3_inter x z r 1
  have h' : (sphere3 x r ∩ sphere3 z 1) = univ.filter (fun y => hammingDist x y = r ∧ hammingDist y z = 1) := by
    ext y; simp [mem_sphere3,hammingDist_comm x y]
  rw [h',card_filter] at h
  suffices H : (∑ y, K r x y * K 1 y z) =
      ∑ y, (if hammingDist x y = r ∧ hammingDist y z = 1 then (1:ℤ) else 0) by
    rw [H]; exact_mod_cast h
  exact sum_congr rfl fun y _ => by unfold K; split_ifs <;> simp_all

private theorem sh_sh {n : ℕ} (r : ℕ) (f : W n → ℤ) (x : W n) :
    sh r (sh 1 f) x = ∑ z, (shellInterVol3 n (hammingDist x z) r 1 : ℤ) * f z := by
  unfold sh; simp_rw [mul_sum,← mul_assoc]; rw [sum_comm]; simp_rw [← sum_mul,gram]

/-- The two Hamming-scheme coefficient rows needed below. Only integers
indexed by possible distances are checked when instantiating the argument. -/
private def Rows (n : ℕ) : Prop := ∀ i : Fin (n+1),
  shellInterVol3 n i 1 1 = (if i.val = 0 then 2*n else if i.val = 1 then 1 else if i.val = 2 then 2 else 0) ∧
  shellInterVol3 n i 2 1 = (if i.val = 1 then 2*(n-1) else if i.val = 2 then 2 else if i.val = 3 then 3 else 0)

private theorem expand {n : ℕ} (hn : 1 ≤ n) (rows : Rows n) (f : W n → ℤ) (x : W n) :
    sh 1 (sh 1 f) x = (2*n:ℤ)*f x + sh 1 f x + 2*sh 2 f x ∧
    sh 2 (sh 1 f) x = 2*((n:ℤ)-1)*sh 1 f x + 2*sh 2 f x + 3*sh 3 f x := by
  have pt (y : W n) := rows ⟨hammingDist x y,by have := hammingDist_le_card_fintype (x := x) (y := y); simp at this; omega⟩
  have p1 (y : W n) : (shellInterVol3 n (hammingDist x y) 1 1 : ℤ) =
      (2*n:ℤ)*K 0 x y + K 1 x y + 2*K 2 x y := by
    rw [(pt y).1]; simp only [K]; split_ifs <;> simp_all
  have p2 (y : W n) : (shellInterVol3 n (hammingDist x y) 2 1 : ℤ) =
      2*((n:ℤ)-1)*K 1 x y + 2*K 2 x y + 3*K 3 x y := by
    rw [(pt y).2]; simp only [K]; split_ifs <;> simp_all [Nat.cast_sub hn]
  rw [← sh0 f x]
  constructor
  · rw [sh_sh]; simp only [p1,add_mul,sum_add_distrib,mul_assoc,← mul_sum,sh]
  · rw [sh_sh]; simp only [p2,add_mul,sum_add_distrib,mul_assoc,← mul_sum,sh]

private theorem neighbor_shell {n : ℕ} (f : W n → ℤ) (hf : ∀ x, 0 ≤ f x)
    {x y : W n} (h : hammingDist x y = 1) :
    sh 1 f y ≤ f x + sh 1 f x + sh 2 f x := by
  rw [← sh0 f x]; unfold sh
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hf z)
  have := hammingDist_triangle x y z
  unfold K; split_ifs <;> omega

/-- The excess in the closed ball of radius two cannot be exactly one.
Each neighboring first-shell sum would be even and at most one. -/
private theorem not_one {n : ℕ} (hn : 1 ≤ n) (rows : Rows n) (e : W n → ℤ)
    (pos : ∀ x, 0 ≤ e x) (even : ∀ x, Even (sh 1 e x)) (x : W n) :
    e x + sh 1 e x + sh 2 e x ≠ 1 := by
  intro t
  have vanish : sh 1 (sh 1 e) x = 0 := by
    refine sum_eq_zero fun y _ => ?_
    by_cases h : hammingDist x y = 1
    · have h₁ := neighbor_shell e pos h
      obtain ⟨v,hv⟩ := even y
      have := positive 1 e pos y
      have hy : sh 1 e y = 0 := by omega
      simp [hy]
    · simp [K,h]
  rw [(expand hn rows e x).1] at vanish
  have h₀ := pos x; have h₁ := positive 1 e pos x; have h₂ := positive 2 e pos x
  have nn : (1:ℤ) ≤ n := by exact_mod_cast hn
  nlinarith only [t,vanish,h₀,h₁,h₂,mul_nonneg (sub_nonneg.mpr nn) h₀]

private def ind {n : ℕ} (C : Finset (W n)) (x : W n) : ℤ := if x ∈ C then 1 else 0
private def excess {n : ℕ} (a : W n → ℤ) (x : W n) := a x + sh 1 a x - 1
private theorem ex_shell {n : ℕ} (r : ℕ) (a : W n → ℤ) (x : W n) :
    sh r (excess a) x = sh r a x + sh r (sh 1 a) x - sphereVol3 n r := by
  unfold sh excess; simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,row]
  rfl

private theorem ex_nonneg {n : ℕ} (C : Finset (W n)) (cover : IsCovering 1 C) (x : W n) :
    0 ≤ excess (ind C) x := by
  obtain ⟨y,hy,hd⟩ := cover x
  have pos (v : W n) : 0 ≤ ind C v := by unfold ind; split <;> decide
  by_cases h : x ∈ C
  · have := positive 1 (ind C) pos x
    have hx : ind C x = 1 := by simp [ind,h]
    rw [excess,hx]; omega
  · have eq : hammingDist x y = 1 := by
      by_contra! hne
      have := eq_of_hammingDist_eq_zero (show hammingDist x y = 0 by omega); subst y; contradiction
    have le : K 1 x y * ind C y ≤ sh 1 (ind C) x := single_le_sum
      (f := fun z => K 1 x z * ind C z) (fun z _ => mul_nonneg (by unfold K; split <;> decide) (pos z)) (mem_univ y)
    simp [K,eq,ind,hy] at le
    unfold excess; have := pos x; omega

private theorem ex_eqs {n : ℕ} (hn : 1 ≤ n) (rows : Rows n)
    (v₁ : (sphereVol3 n 1 : ℤ) = 2*n)
    (v₂ : (sphereVol3 n 2 : ℤ) = 2*n*((n:ℤ)-1)) (a : W n → ℤ) (x : W n) :
    sh 1 (excess a) x = 2*((n:ℤ)*a x + sh 1 a x + sh 2 a x - n) ∧
    sh 2 (excess a) x = 2*((n:ℤ)-1)*sh 1 a x + 3*sh 2 a x + 3*sh 3 a x - 2*n*((n:ℤ)-1) := by
  obtain ⟨one,two⟩ := expand hn rows a x
  constructor
  · rw [ex_shell,one,v₁]; ring
  · rw [ex_shell,two,v₂]; ring

private def phi {n : ℕ} (e : W n → ℤ) (x : W n) := 4*e x + 3*sh 1 e x + 2*sh 2 e x
private def weight {n : ℕ} (a : W n → ℤ) (x : W n) := 4*a x + 3*sh 1 a x + 2*sh 2 a x

private theorem count_excess {n : ℕ} (hn : 3 ≤ n) (rows : Rows n) (k : ℤ) (hk : (n:ℤ) = 3*k)
    (v₁ : (sphereVol3 n 1 : ℤ) = 2*n)
    (v₂ : (sphereVol3 n 2 : ℤ) = 2*n*((n:ℤ)-1))
    (C : Finset (W n)) (hc : IsCovering 1 C) :
    8*((3:ℤ)^n - C.card) ≤
      (4*(n:ℤ)^2+2*n-3)*((2*n+1 : ℤ)*C.card - 3^n) := by
  let a := ind C
  let e := excess a
  have apos (x : W n) : 0 ≤ a x := by dsimp [a,ind]; split <;> decide
  have epos (x : W n) : 0 ≤ e x := ex_nonneg C hc x
  have eqs := ex_eqs (n := n) (by omega) rows v₁ v₂ a
  have even (x : W n) : Even (sh 1 e x) := ⟨_,(eqs x).1.trans (two_mul _)⟩
  have outside (x : W n) (hx : x ∉ C) : 8 ≤ phi e x := by
    have ax : a x = 0 := by simp [a,ind,hx]
    have ex : e x = sh 1 a x - 1 := by simp [e,excess,ax]
    obtain ⟨s,t⟩ := eqs x
    change sh 1 e x = _ at s; change sh 2 e x = _ at t
    rw [ax,hk] at s; rw [hk] at t
    have mod6 : phi e x = 6*((1+2*k)*sh 1 a x + 2*sh 2 a x + sh 3 a x - 6*k^2-k-1)+2 := by
      unfold phi; rw [ex,s,t]; ring
    have pos₀ := epos x
    have pos₁ := positive 1 e epos x
    have pos₂ := positive 2 e epos x
    obtain ⟨z,hz⟩ := even x
    by_contra! h
    have bad : phi e x = 2 := by
      have nz : 0 ≤ phi e x := by unfold phi; omega
      omega
    unfold phi at bad
    exact not_one (by omega) rows e epos even x (by omega)
  have weight_pos (x : W n) (hx : 0 < e x) : 7 ≤ weight a x := by
    have ex : e x = a x + sh 1 a x - 1 := rfl
    have sp := positive 1 e epos x
    have s := (eqs x).1
    change sh 1 e x = _ at s
    have one := positive 1 a apos x; have two := positive 2 a apos x
    have n₃ : (3:ℤ) ≤ n := by exact_mod_cast hn
    unfold weight
    by_cases hm : x ∈ C
    · have h : a x = 1 := by simp [a,ind,hm]
      omega
    · have h : a x = 0 := by simp [a,ind,hm]
      rw [h,mul_zero] at s; omega
  have local_lower (x : W n) : 8*(1-a x) + a x * phi e x ≤ phi e x := by
    by_cases hm : x ∈ C
    · simp [a,ind,hm]
    · have := outside x hm; simpa [a,ind,hm] using this
  have weighted : (∑ x, a x * phi e x) = ∑ x, e x * weight a x := by
    have same : (∑ x, a x * e x) = ∑ x, e x * a x := sum_congr rfl fun x _ => mul_comm _ _
    unfold phi weight
    simp only [mul_add,mul_left_comm (a _) (4:ℤ),mul_left_comm (a _) (3:ℤ),
      mul_left_comm (a _) (2:ℤ),mul_left_comm (e _) (4:ℤ),mul_left_comm (e _) (3:ℤ),
      mul_left_comm (e _) (2:ℤ),sum_add_distrib,← mul_sum,adjoint 1 a e,adjoint 2 a e,same]
  have credits : 7 * (∑ x, e x) ≤ ∑ x, e x * weight a x := by
    rw [mul_sum]; refine sum_le_sum fun x _ => ?_
    by_cases h : 0 < e x
    · rw [mul_comm 7]; exact mul_le_mul_of_nonneg_left (weight_pos x h) (epos x)
    · have hz : e x = 0 := by have := epos x; omega
      simp [hz]
  have sum_a : ∑ x, a x = (C.card:ℤ) := by
    simp [a,ind]
  have total : ∑ x, e x = (2*n+1:ℤ)*C.card - 3^n := by
    simp only [e,excess,sum_sub_distrib,sum_add_distrib,sum_sh,v₁,sum_a]
    simp [W,Word3]; ring
  have pop : ∑ _x : W n, (1:ℤ) = 3^n := by simp [W,Word3]
  have phi_total : ∑ x, phi e x = (4*(n:ℤ)^2+2*n+4)*∑ x, e x := by
    simp only [phi,sum_add_distrib,← mul_sum,sum_sh,v₁,v₂]; ring
  have lo := sum_le_sum (s := (univ : Finset (W n))) (fun x _ => local_lower x)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,pop,sum_a,weighted,phi_total] at lo
  rw [← total]
  linarith only [lo,credits]

private theorem same_small (s : ℕ) :
    sameVol3 s 0 0 = 1 ∧ sameVol3 s 0 1 = 0 ∧ sameVol3 s 1 0 = 0 ∧
    sameVol3 s 1 1 = 2*s ∧ sameVol3 s 2 0 = 0 ∧ sameVol3 s 2 1 = 0 := by
  induction s with
  | zero => decide
  | succ s ih => simp_all [sameVol3]; omega

private theorem diff_far (d a b : ℕ) (h : a+b < d) : diffVol3 d a b = 0 := by
  induction d generalizing a b with
  | zero => omega
  | succ d ih =>
    simp only [diffVol3]
    split_ifs <;> simp (disch := omega) only [ih,add_zero]

private theorem far_row (n d r : ℕ) (h : r+1 < d) : shellInterVol3 n d r 1 = 0 := by
  unfold shellInterVol3 twoPtVol3
  exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [diff_far _ _ _ (by omega),mul_zero]

private theorem rows_all (n : ℕ) : Rows n := by
  intro i
  generalize hd : i.val = d
  by_cases h : d ≤ 3
  · have H := same_small
    interval_cases d <;> norm_num [shellInterVol3,twoPtVol3,sum_range_succ,diffVol3,
      (H _).1,(H _).2.1,(H _).2.2.1,(H _).2.2.2.1,(H _).2.2.2.2.1,(H _).2.2.2.2.2]
  · rw [far_row n d 1 (by omega),far_row n d 2 (by omega)]
    split_ifs <;> omega

private theorem volumes {n : ℕ} (hn : 1 ≤ n) :
    (sphereVol3 n 1 : ℤ) = 2*n ∧ (sphereVol3 n 2 : ℤ) = 2*n*((n:ℤ)-1) := by
  constructor
  · simp [sphereVol3]; ring
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have h := Nat.add_one_mul_choose_eq m 1
    simp only [Nat.choose_one_right] at h
    have H : ((m:ℤ)+1)*m = ↑((m+1).choose 2)*(2:ℤ) := by exact_mod_cast h
    simp [sphereVol3]; nlinarith only [H]

/-- Habsieger's radius-one lower bound for every ternary length divisible
by three, as a cross-multiplied integer inequality. The proof sums excess
over the complement of the code and counts the same contributions from
the centers. -/
public theorem habsieger_multiple_three {n : ℕ} (hn : 3 ≤ n) (hm : 3 ∣ n)
    (C : Finset (Word3 n)) (hc : IsCovering 1 C) :
    8*((3:ℤ)^n - C.card) ≤
      (4*(n:ℤ)^2+2*n-3)*((2*n+1 : ℤ)*C.card - 3^n) := by
  obtain ⟨k,hk⟩ := hm
  obtain ⟨v₁,v₂⟩ := volumes (n := n) (by omega)
  exact count_excess hn (rows_all n) (k:ℤ) (by exact_mod_cast hk) v₁ v₂ C hc

/-- Habsieger's lower bound of 1060 for nine ternary coordinates and radius one. -/
public theorem lower_9_1 : LowerBound 9 1 1060 := by
  intro C hc
  have h := habsieger_multiple_three (n := 9) (by decide) (by decide) C hc
  norm_num at h
  omega

/-- The twelve-coordinate specialization of the same ternary excess bound. -/
public theorem lower_12_1 : LowerBound 12 1 21531 := by
  intro C hc
  have h := habsieger_multiple_three (n := 12) (by decide) (by decide) C hc
  norm_num at h
  omega

/-- Codewords at distance at least three from every other codeword. -/
public noncomputable def isolatedCenters {n : ℕ} (C : Finset (Word3 n)) : Finset (Word3 n) := by
  classical
  exact C.filter fun x => ∀ y ∈ C, y ≠ x → 3 ≤ hammingDist x y

private theorem shell_hit {n : ℕ} {C : Finset (W n)} (x y : W n) (hy : y ∈ C) (r : ℕ)
    (h : hammingDist x y = r) : 1 ≤ sh r (ind C) x := by
  have hp (z : W n) : 0 ≤ ind C z := by unfold ind; split <;> decide
  have le : K r x y * ind C y ≤ sh r (ind C) x := single_le_sum
    (f := fun z => K r x z * ind C z) (fun z _ => mul_nonneg (by unfold K; split <;> decide) (hp z)) (mem_univ y)
  simpa only [K,h,ind,hy,ite_true,one_mul] using le

/-- Theorem 11 of Habsieger (1996), retaining the actual number of isolated
centers of the given code in place of a packing upper bound. -/
public theorem habsieger_two_mod_three {n : ℕ} (hm : n % 3 = 2)
    (C : Finset (Word3 n)) (hc : IsCovering 1 C) :
    4*(3:ℤ)^n + C.card - 3*(isolatedCenters C).card ≤
      (2*(n:ℤ)^2+n+1)*((2*n+1 : ℤ)*C.card - 3^n) := by
  classical
  let k : ℤ := (n/3 : ℕ)
  have hk : (n:ℤ) = 3*k+2 := by dsimp [k]; exact_mod_cast (show n = 3*(n/3)+2 by omega)
  have hn : 1 ≤ n := by omega
  obtain ⟨v₁,v₂⟩ := volumes hn
  let a := ind C
  let e := excess a
  let p (x : W n) := 2*e x + 3*sh 1 e x + 2*sh 2 e x
  have epos (x : W n) : 0 ≤ e x := ex_nonneg C hc x
  have eqs := ex_eqs hn (rows_all n) v₁ v₂ a
  have even (x : W n) : Even (sh 1 e x) := ⟨_,(eqs x).1.trans (two_mul _)⟩
  have local_bound (x : W n) :
      8 + 2*a x - 6*ind (isolatedCenters C) x ≤ p x := by
    have ex : e x = a x + sh 1 a x - 1 := rfl
    obtain ⟨s,t⟩ := eqs x
    change sh 1 e x = _ at s; change sh 2 e x = _ at t
    have mod6 : p x = 6*((2+3*k)*a x + (2+2*k)*sh 1 a x + 2*sh 2 a x + sh 3 a x -
        6*k^2-9*k-4) + 2 + 2*a x := by
      unfold p; rw [ex,s,t,hk]; ring
    obtain ⟨z,hz⟩ := even x
    have h₀ := epos x; have h₁ := positive 1 e epos x; have h₂ := positive 2 e epos x
    have p_eq : p x = 2*e x + 3*sh 1 e x + 2*sh 2 e x := rfl
    by_cases hx : x ∈ C
    · have ax : a x = 1 := by simp [a,ind,hx]
      by_cases hi : x ∈ isolatedCenters C
      · have si : ind (isolatedCenters C) x = 1 := by simp [ind,hi]
        omega
      · have si : ind (isolatedCenters C) x = 0 := by simp [ind,hi]
        simp only [isolatedCenters,mem_filter,hx,true_and,not_forall] at hi
        push Not at hi
        obtain ⟨y,hy,hne,hd⟩ := hi
        have dn : hammingDist x y ≠ 0 := fun h => hne (eq_of_hammingDist_eq_zero h).symm
        have apos (w : W n) : 0 ≤ a w := by dsimp [a,ind]; split <;> decide
        have b := positive 1 a apos x; have c := positive 2 a apos x
        have sum_pos : 1 ≤ sh 1 a x + sh 2 a x := by
          rcases (show hammingDist x y = 1 ∨ hammingDist x y = 2 by omega) with h | h
          · have H : 1 ≤ sh 1 a x := shell_hit x y hy 1 h; omega
          · have H : 1 ≤ sh 2 a x := shell_hit x y hy 2 h; omega
        rw [ax,mul_one] at s
        omega
    · have ax : a x = 0 := by simp [a,ind,hx]
      have si : ind (isolatedCenters C) x = 0 := by simp [ind,isolatedCenters,hx]
      have := not_one hn (rows_all n) e epos even x
      omega
  have sum_a (B : Finset (W n)) : ∑ x, ind B x = (B.card:ℤ) := by simp [ind]
  have total : ∑ x, e x = (2*n+1:ℤ)*C.card - 3^n := by
    simp only [e,excess,sum_sub_distrib,sum_add_distrib,sum_sh,v₁,a,sum_a]
    simp [W,Word3]; ring
  have ps : ∑ x, p x = 2*(2*(n:ℤ)^2+n+1)*∑ x, e x := by
    simp only [p,sum_add_distrib,← mul_sum,sum_sh,v₁,v₂]; ring
  have lo := sum_le_sum (s := (univ : Finset (W n))) (fun x _ => local_bound x)
  have constant : ∑ _x : W n, (8:ℤ) = 8*3^n := by simp [W,Word3]; ring
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,constant,a,sum_a,ps,total] at lo
  linarith only [lo]

/-- At eight coordinates the trivial upper bound on the number of isolated
centers suffices to obtain Habsieger's historical lower bound of 397. -/
public theorem lower_8_1 : LowerBound 8 1 397 := by
  classical
  intro C hc
  have h := habsieger_two_mod_three (n := 8) (by decide) C hc
  have hI : (isolatedCenters C).card ≤ C.card := card_le_card (filter_subset _ _)
  norm_num at h
  omega

end LeapsInBounds.Proofs.TernaryCoveringExcess
