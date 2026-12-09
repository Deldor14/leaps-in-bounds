module

public import LeapsInBounds.Proofs.BinaryCodeDelsarteOdd
import Mathlib.Tactic

/-! The second part of Theorem 4 of Agrell, Vardy and Zeger. For a code
of size two modulo four, a Walsh sum has absolute value at least two
whenever the corresponding product of signs is positive. -/

namespace LeapsInBounds.Proofs.BinaryCodeDelsarteModFour

open Finset BinaryCode BinaryCodeDelsarteOdd

private theorem signed_data {α : Type*} (C : Finset α) (f : α → ℤ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∃ k : ℕ, (∑ x ∈ C, f x) = (C.card : ℤ) - 2*k ∧ (∏ x ∈ C, f x) = (-1 : ℤ)^k := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert x C hx ih =>
    obtain ⟨k, s, p⟩ := ih
    rcases hf x with h | h
    · exact ⟨k, by rw [sum_insert hx, h, s, card_insert_of_notMem hx]; push_cast; ring,
              by rw [prod_insert hx, h, one_mul, p]⟩
    · exact ⟨k+1, by rw [sum_insert hx, h, s, card_insert_of_notMem hx]; push_cast; ring,
              by rw [prod_insert hx, h, p, pow_succ]; ring⟩

private theorem char_square {n : ℕ} (C : Finset (Fin n → Fin 2)) (size : C.card % 4 = 2)
    (S : Finset (Fin n)) :
    2 * (1 + ∏ x ∈ C, walshChar S x) ≤ (∑ x ∈ C, walshChar S x)^2 := by
  have pm (x : Fin n → Fin 2) := mul_self_eq_one_iff.mp
      (show walshChar S x * walshChar S x = 1 by simp [walshChar_mul])
  obtain ⟨k,h,kp⟩ := signed_data C (walshChar S) pm
  rw [h,kp]
  obtain ⟨i, rfl|rfl⟩ := Nat.even_or_odd' k
  · simp only [pow_mul, neg_one_sq, one_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hn : (C.card : ℤ) - 2*(2*i) ≤ -2 ∨ 2 ≤ (C.card : ℤ) - 2*(2*i) := by omega
    rcases hn with h | h
    · nlinarith [mul_self_nonneg ((C.card : ℤ) - 2*(2*i) + 2)]
    · nlinarith [mul_self_nonneg ((C.card : ℤ) - 2*(2*i) - 2)]
  · simp [pow_succ, pow_mul]
    exact mul_self_nonneg _

private theorem column_word {n : ℕ} (C : Finset (Fin n → Fin 2)) :
    ∃ z : Fin n → Fin 2, ∀ S : Finset (Fin n), walshChar S z = ∏ x ∈ C, walshChar S x := by
  classical
  let c (i : Fin n) : ℤ := ∏ x ∈ C, (if x i = 0 then (1:ℤ) else -1)
  have hc (i) : c i * c i = 1 := by
    simp only [c, ← prod_mul_distrib]
    apply prod_eq_one
    intro x _
    split <;> norm_num
  let z : Fin n → Fin 2 := fun i => if c i = 1 then 0 else 1
  refine ⟨z, fun S => ?_⟩
  unfold walshChar
  rw [prod_comm (s := C) (t := S)]
  apply prod_congr rfl
  intro i _
  rcases mul_self_eq_one_iff.mp (hc i) with h | h <;> change (if z i = 0 then (1:ℤ) else -1) = c i
  · simp [z,h]
  · simp [z,h]

private theorem pair_at_weight {n : ℕ} (C : Finset (Fin n → Fin 2))
    (size : C.card % 4 = 2) (z : Fin n → Fin 2)
    (hz : ∀ S, walshChar S z = ∏ x ∈ C, walshChar S x) (t : ℕ) :
    2 * (krawtchouk n t 0 + krawtchouk n t (hammingDist (fun _ => 0) z)) ≤
      ∑ x ∈ C, ∑ y ∈ C, krawtchouk n t (hammingDist x y) := by
  let zero : Fin n → Fin 2 := fun _ => 0
  let T := (univ : Finset (Fin n)).powersetCard t
  have wz (S : Finset (Fin n)) : walshChar S zero = 1 := by simp [walshChar,zero]
  have h₀ := sum_walshChar_mul_eq_krawtchouk t zero zero
  have h₁ := sum_walshChar_mul_eq_krawtchouk t zero z
  simp only [wz, one_mul, hammingDist_self] at h₀ h₁
  change 2 * (krawtchouk n t 0 + krawtchouk n t (hammingDist zero z)) ≤ _
  rw [← h₀, ← h₁, ← sum_add_distrib, mul_sum]
  simp_rw [← sum_walshChar_mul_eq_krawtchouk]
  calc
    _ ≤ ∑ S ∈ T, (∑ x ∈ C, walshChar S x)^2 :=
      sum_le_sum fun S _ => by rw [hz]; exact char_square C size S
    _ = ∑ S ∈ T, ∑ x ∈ C, ∑ y ∈ C, walshChar S x * walshChar S y := by
      simp only [pow_two, sum_mul]
      simp only [mul_sum]
    _ = _ := by
      rw [sum_comm (s := T) (t := C)]
      exact sum_congr rfl fun x _ => sum_comm

/-- For cardinality two modulo four, the degree inequalities all use the
same shell: the weight of the coordinatewise sum of the codewords. -/
public theorem polynomial_lower {n : ℕ} (C : Finset (Fin n → Fin 2))
    (size : C.card % 4 = 2) (p : List ℕ) :
    ∃ w : Fin (n+1), 2 * (evalKrawPoly n p 0 + evalKrawPoly n p w.val) ≤
      ∑ x ∈ C, ∑ y ∈ C, evalKrawPoly n p (hammingDist x y) := by
  obtain ⟨z,hz⟩ := column_word C
  let w := hammingDist (fun _ => 0) z
  have hw := hammingDist_le_card_fintype (x := fun _ => 0) (y := z)
  simp only [Fintype.card_fin] at hw
  refine ⟨⟨w, by dsimp [w]; omega⟩, ?_⟩
  unfold evalKrawPoly
  rw [← sum_add_distrib, mul_sum]
  calc
    _ ≤ ∑ t ∈ range p.length, (p.getD t 0 : ℤ) * (∑ x ∈ C, ∑ y ∈ C, krawtchouk n t (hammingDist x y)) := by
      apply sum_le_sum
      intro t _
      have ht := mul_le_mul_of_nonneg_left (pair_at_weight C size z hz t) (show (0:ℤ) ≤ p.getD t 0 by positivity)
      dsimp [w]
      linarith only [ht]
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm (s := range p.length) (t := C)]
      exact sum_congr rfl fun x _ => sum_comm

public theorem upper_of_mod_four {n e k a : ℕ} {p : List ℕ}
    (prev : UpperBound (n+1) (2*e) (k+1)) (he : 1 ≤ e) (hmod : (k+1)%4=2)
    (test : ∀ w : Fin (n+2), (k+1:ℤ) * (fastEvalKrawPoly (n+1) p 0 - (a:ℤ)*k)
       < 2*(fastEvalKrawPoly (n+1) p 0 + fastEvalKrawPoly (n+1) p w.val))
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 →
      (a : ℤ) + fastEvalKrawPoly (n+1) p i.val ≤ 0) :
    UpperBound (n+1) (2*e) k := by
  intro D hD
  have cap := prev D hD
  by_contra! h
  obtain ⟨C,hcard,hC,evenDist⟩ := exists_evenDist_code_eq_card he hD
  have card : C.card=k+1 := by omega
  obtain ⟨w,hw⟩ := polynomial_lower C (card ▸ hmod) p
  have hi := radial_pair_upper (a : ℤ) (evalKrawPoly (n+1) p) C hC evenDist
    (by simpa only [fastEvalKrawPoly_eq] using away)
  have htest := test w
  simp only [fastEvalKrawPoly_eq] at htest
  rw [card] at hi
  simp only [Nat.cast_add, Nat.cast_one] at hi
  nlinarith only [hw,hi,htest]

private abbrev tail28 := [0,840,560,420,252,180,90,60,20,12,0,0,0,0,1]

public theorem upper_28_6 : UpperBound 28 6 291269 :=
  @upper_of_mod_four 27 3 291269 1080 tail28
    (@upper_of_odd_rounding 27 3 291270 1080 tail28
      (@upperBound_of_fastDelsarteCWCert 27 3 291271
        [1080,840,560,420,252,180,90,60,20,12,0,0,0,0,1] [] 0 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- Symmetrize the nonconstant coefficients at degrees t and 24−t.
The off-diagonal constraints only involve even distances. For the new
polynomial the modulo-four inequality excludes 24,106 at every weight. -/
public theorem upper_24_6_improved : UpperBound 24 6 24105 :=
  @upper_of_mod_four 23 3 24105 1120
    [0,420,252,180,90,60,20,12,0,0,0,0,2,0,0,0,0,12,20,60,90,180,252,420,0]
    BinaryCodeDelsarteOdd.upper_24_6 (by decide) (by decide) (by decide) (by decide)

/-- The cardinality refinement excludes 32206. -/
public theorem upper_28_8 : UpperBound 28 8 32205 :=
  @upper_of_mod_four 27 4 32205 73500
    [0, 25284, 12960, 8428, 3500, 2107, 560, 301, 0, 0, 0, 0, 10, 0, 0, 0, 10, 0, 0, 0, 0, 301, 560, 2107, 3500, 8428, 12960, 25284]
    (@upperBound_of_fastDelsarteCWCert 27 4 32206
      [36750, 25284, 12960, 8428, 3500, 2107, 560, 301, 0, 0, 0, 0, 10] [] 0 (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- The cardinality refinement excludes 170. -/
public theorem upper_27_12 : UpperBound 27 12 169 :=
  @upper_of_mod_four 26 6 169 162
    [0, 41, 11, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 11, 41]
    (@upperBound_of_fastDelsarteCWCert 26 6 170
      [81, 41, 11, 3] [] 0 (by decide))
    (by decide) (by decide) (by decide) (by decide)

/-- Allow a positive value on selected distances. If at most `cap` neighbors
of each codeword have such a distance, their total allowance is at most `cap*b`. -/
public theorem radial_pair_upper_with_cap {n e : ℕ} (a : ℤ) (b cap : ℕ) (selected : ℕ → Bool) (P : ℕ → ℤ)
    (C : Finset (Fin (n+1) → Fin 2)) (hC : IsCode (2*e) C)
    (evenDist : ∀ x ∈ C, ∀ y ∈ C, hammingDist x y % 2 = 0)
    (capacity : ∀ x ∈ C, (C.filter (fun y => selected (hammingDist x y))).card ≤ cap)
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 →
      a + P i.val ≤ if selected i.val then (b:ℤ) else 0) :
    (C.card : ℤ) * (C.card * a) + (∑ x ∈ C, ∑ y ∈ C, P (hammingDist x y)) ≤
      C.card * (a + P 0 + cap*b) := by
  let gain (w : ℕ) : ℤ := if selected w then b else 0
  have pos (w) : 0 ≤ gain w := by dsimp [gain]; split <;> positivity
  have red := radial_pair_upper a (fun w => P w - gain w) C hC evenDist (by
    intro i hi he
    have := away i hi he
    change a + P i.val ≤ gain i.val at this
    linarith)
  have row (x : Fin (n+1) → Fin 2) (hx : x ∈ C) :
      ∑ y ∈ C, gain (hammingDist x y) ≤ (cap:ℤ)*b := by
    have h := capacity x hx
    simp only [gain, ← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have tot := sum_le_sum row
  simp only [sum_const,nsmul_eq_mul] at tot
  simp only [sum_sub_distrib] at red
  have h₀ := mul_nonneg (show (0:ℤ) ≤ C.card by positivity) (pos 0)
  linarith only [red,tot,h₀]

/-- For each center at most one codeword can be within distance strictly
less than half the minimum distance of its binary complement. A nonnegative
allowance on this part of each row therefore costs at most one allowance. -/
public theorem radial_pair_upper_with_tail {n e : ℕ} (a : ℤ) (b : ℕ) (P : ℕ → ℤ)
    (C : Finset (Fin (n+1) → Fin 2)) (hC : IsCode (2*e) C)
    (evenDist : ∀ x ∈ C, ∀ y ∈ C, hammingDist x y % 2 = 0)
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 →
      a + P i.val ≤ if 2*(n+1-i.val) < 2*e then (b:ℤ) else 0) :
    (C.card : ℤ) * (C.card * a) + (∑ x ∈ C, ∑ y ∈ C, P (hammingDist x y)) ≤
      C.card * (a + P 0 + b) := by
  simpa only [Nat.cast_one, one_mul] using
    radial_pair_upper_with_cap a b 1 (fun w => decide (2*(n+1-w) < 2*e)) P C hC evenDist
      (fun x _ => by simpa using card_high_dist_le_one hC x) (by simpa using away)

/-- Use a uniform bound on the number of selected neighbors together with
odd or modulo-four Walsh inequalities. -/
public theorem upper_of_parity_with_cap {n e k a b cap : ℕ} {p : List ℕ} (selected : ℕ → Bool)
    (prev : UpperBound (n+1) (2*e) (k+1)) (he : 1 ≤ e)
    (capacity : ∀ (C : Finset (Fin (n+1) → Fin 2)), IsCode (2*e) C → ∀ x ∈ C,
      (C.filter (fun y => selected (hammingDist x y))).card ≤ cap)
    (cut :
      ((k+1)%2=1 ∧ (k+1:ℤ)*(fastEvalKrawPoly (n+1) p 0 + (cap:ℤ)*b - (a:ℤ)*k)
        < fastEvalKrawPoly (n+1) p 0) ∨
      ((k+1)%4=2 ∧ ∀ w : Fin (n+2),
        (k+1:ℤ)*(fastEvalKrawPoly (n+1) p 0 + (cap:ℤ)*b - (a:ℤ)*k)
          < 2*(fastEvalKrawPoly (n+1) p 0 + fastEvalKrawPoly (n+1) p w.val)))
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 →
      (a : ℤ) + fastEvalKrawPoly (n+1) p i.val ≤ if selected i.val then (b:ℤ) else 0) :
    UpperBound (n+1) (2*e) k := by
  intro D hD
  have previous_bound := prev D hD
  by_contra! h
  obtain ⟨C,hcard,hC,evenDist⟩ := exists_evenDist_code_eq_card he hD
  have card : C.card=k+1 := by omega
  have hi := radial_pair_upper_with_cap (a:ℤ) b cap selected (evalKrawPoly (n+1) p) C hC evenDist (capacity C hC)
    (by simpa only [fastEvalKrawPoly_eq] using away)
  rw [card] at hi
  simp only [Nat.cast_add,Nat.cast_one] at hi
  simp only [fastEvalKrawPoly_eq] at cut
  rcases cut with ⟨odd,hcut⟩ | ⟨size,hcut⟩
  · have hlow := odd_polynomial_lower C (card ▸ odd) p
    nlinarith only [hlow,hcut,hi]
  · obtain ⟨w,hw⟩ := polynomial_lower C (card ▸ size) p
    have htest := hcut w
    nlinarith only [hw,htest,hi]

/-- Apply the parity constraint appropriate to a candidate cardinality
while retaining a complement-cap multiplier in the Delsarte polynomial. -/
public theorem upper_of_parity_with_tail {n e k a b : ℕ} {p : List ℕ}
    (prev : UpperBound (n+1) (2*e) (k+1)) (he : 1 ≤ e)
    (cut :
      ((k+1)%2=1 ∧ (k+1:ℤ)*(fastEvalKrawPoly (n+1) p 0 + b - (a:ℤ)*k)
        < fastEvalKrawPoly (n+1) p 0) ∨
      ((k+1)%4=2 ∧ ∀ w : Fin (n+2),
        (k+1:ℤ)*(fastEvalKrawPoly (n+1) p 0 + b - (a:ℤ)*k)
          < 2*(fastEvalKrawPoly (n+1) p 0 + fastEvalKrawPoly (n+1) p w.val)))
    (away : ∀ i : Fin (n+2), 2*e ≤ i.val → i.val % 2 = 0 →
      (a : ℤ) + fastEvalKrawPoly (n+1) p i.val ≤ if 2*(n+1-i.val)<2*e then (b:ℤ) else 0) :
    UpperBound (n+1) (2*e) k := by
  apply upper_of_parity_with_cap (a := a) (b := b) (cap := 1) (p := p)
    (fun w => decide (2*(n+1-w) < 2*e)) prev he
  · intro C hC x _
    simpa using card_high_dist_le_one hC x
  · simpa only [Nat.cast_one, one_mul] using cut
  · simpa using away

private abbrev tail22 := [0,252,180,90,60,20,12,0,0,0,0,1]
private abbrev symmetric22 := [0,252,180,90,60,20,12,0,0,0,0,2,0,0,0,0,12,20,60,90,180,252,0]

/-- The only positive off-diagonal allowance is needed near the antipode.
First exclude 6943 by odd cardinality, then 6942 modulo four. -/
public theorem upper_22_6 : UpperBound 22 6 6941 :=
  @upper_of_parity_with_tail 21 3 6941 840 327680 symmetric22
    (@upper_of_parity_with_tail 21 3 6942 420 163840 tail22
      (@upperBound_of_fastDelsarteCWCert 21 3 6943
        [420,252,180,90,60,20,12,0,0,0,0,1] [] 163840 (by decide))
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)

/-- The complement-cap dual gives 6355; the odd and modulo-four
inequalities exclude 6355 and 6354, respectively. -/
public theorem upper_25_8 : UpperBound 25 8 6353 :=
  @upper_of_parity_with_tail 24 4 6353 5280 2097152
    [0,1456,840,385,196,60,25,0,0,0,0,1,0,0,1,0,0,0,0,25,60,196,385,840,1456]
    (@upper_of_parity_with_tail 24 4 6354 2640 1048576
      [0,1456,840,385,196,60,25,0,0,0,0,1]
      (@upperBound_of_fastDelsarteCWCert 24 4 6355
        [2640,1456,840,385,196,60,25,0,0,0,0,1] [] 1048576 (by decide))
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)

/-- A single distance shell can use the registry's constant-weight Johnson bound.
For distance 22 in length 26 this gives at most six neighbors per center. -/
public theorem upper_26_8 : UpperBound 26 8 10336 := by
  apply upper_of_parity_with_cap (n := 25) (e := 4) (a := 4704) (b := 65536) (cap := 6)
    (p := [0,2752,1568,805,392,160,56,13,0,0,0,1]) (fun w => w == 22)
  · exact @upperBound_of_fastDelsarteCWCert 25 4 10337
      [4704,2752,1568,805,392,160,56,13,0,0,0,1]
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65536] 0 (by decide)
  · decide
  · intro C hC x _
    have bound := card_shell_le_cwRJ hC x 22
    have value : cwRJ 26 8 22 = 6 := by rw [← fastCW28_eq]; decide
    simpa only [beq_iff_eq, value] using bound
  · decide
  · decide

/-- The distance-24 shell of a length-27 code has at most nine neighbors
per center. The odd Walsh sums exclude the last size in the shell bound. -/
public theorem upper_27_6 : UpperBound 27 6 162400 := by
  apply upper_of_parity_with_cap (n := 26) (e := 3) (a := 820) (b := 524288) (cap := 9)
    (p := [0,560,420,266,186,105,65,30,14,4,0,0,0,1]) (fun w => w == 24)
  · exact @upperBound_of_fastDelsarteCWCert 26 3 162401
      [820,560,420,266,186,105,65,30,14,4,0,0,0,1]
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,524288] 0 (by decide)
  · decide
  · intro C hC x _
    have bound := card_shell_le_cwRJ hC x 24
    have value : cwRJ 27 6 24 = 9 := by rw [← fastCW28_eq]; decide
    simpa only [beq_iff_eq, value] using bound
  · decide
  · decide

end LeapsInBounds.Proofs.BinaryCodeDelsarteModFour
