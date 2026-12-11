module

public import LeapsInBounds.Proofs.CageExcessOneSpectrum
public import LeapsInBounds.Proofs.CageMooreDiameter
public import LeapsInBounds.Proofs.DegreeDiameterSmallDefect
import all LeapsInBounds.Proofs.CageRobertson
import Mathlib.Tactic

/-!
# Brown's obstruction to excess one

For girth five the radius-two ball contains `d²+1` vertices. At excess
one, the unique vertex outside each ball defines an antipodal matching.
Splitting the centered adjacency operator along this matching gives
incompatible square discriminants (W. G. Brown, Canad. J. Math. 19, 1967,
pp. 644–648, theorem 1.2).
-/

namespace LeapsInBounds.Proofs.CageBrown

open SimpleGraph Matrix Finset
open CageRobertson (A J Q Mat rows identity symmetric matching ones)

/-- No regular graph of degree at least three and girth five has precisely
one vertex more than the Moore bound. -/
public theorem no_excess_one {d n : ℕ} (hd : 3 ≤ d) (ord : n = d ^ 2 + 2)
    (G : SimpleGraph (Fin n)) (regular : Cage.IsRegularOfGirth G d 5) : False := by
  classical
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  change n = (a + 1) ^ 2 + 2 at ord
  change Cage.IsRegularOfGirth G (a + 1) 5 at regular
  have degree (i : Fin n) : G.degree i = a + 1 := by
    rw [← regular.1 i, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        card_neighborSet_eq_degree]
  have row (i : Fin n) : ∑ j, Q G a i j = 1 := by
    rw [rows G degree regular.2, ord]; omega
  let f := Nat.castRingHom ℝ
  let V := f.mapMatrix (A G)
  let H := f.mapMatrix (Q G a)
  let K := f.mapMatrix (J : Mat n)
  let R := (n : ℝ)⁻¹ • K
  let S := (2 : ℝ) • V + 1
  have hn : 0 < n := by omega
  have nz : (n : ℝ) ≠ 0 := by positivity
  have symV : V.IsHermitian := by
    apply IsHermitian.ext; intro i j
    change (↑(A G j i) : ℝ) = ↑(A G i j)
    exact_mod_cast (G.isSymm_adjMatrix (α := ℕ)).apply i j
  have symH : H.IsHermitian := by
    apply IsHermitian.ext; intro i j
    change (↑(Q G a j i) : ℝ) = ↑(Q G a i j)
    rw [symmetric G a j i]
  have symK : K.IsHermitian := by apply IsHermitian.ext; intro i j; rfl
  have symS : S.IsHermitian := (symV.smul (by simp [IsSelfAdjoint])).add isHermitian_one
  have symR : R.IsHermitian := symK.smul (by simp [IsSelfAdjoint])
  have ident : V ^ 2 + V + H = (a : ℝ) • 1 + K := by
    have h := congrArg f.mapMatrix (identity G degree regular.2)
    simpa only [V, H, K, map_add, map_pow, map_nsmul, map_one, Nat.cast_smul_eq_nsmul] using h
  have vk : V * K = (↑(a+1 : ℕ) : ℝ) • K := by
    have h := congrArg f.mapMatrix (ones G degree 1)
    simpa only [V, K, pow_one, map_mul, map_nsmul, Nat.cast_smul_eq_nsmul] using h
  have kv : K * V = (↑(a+1 : ℕ) : ℝ) • K := by
    simpa only [conjTranspose_mul, conjTranspose_smul, star_trivial, symV.eq, symK.eq]
      using congrArg conjTranspose vk
  have hh : H * H = 1 := by
    have h := congrArg f.mapMatrix (matching (Q G a) (symmetric G a) (by decide : 1 ≤ 1) row)
    simpa [H, pow_two] using h
  have hk : H * K = K := by
    have h : Q G a * J = (J : Mat n) := by ext i j; simpa [J, Matrix.mul_apply] using row i
    simpa only [H, K, map_mul] using congrArg f.mapMatrix h
  have kh : K * H = K := by
    simpa only [conjTranspose_mul, symH.eq, symK.eq] using congrArg conjTranspose hk
  have kk : K * K = (n : ℝ) • K := by
    ext i j; simp [K, f, J, Matrix.mul_apply]
  have vh : V * H = H * V := by
    have he : H = (a : ℝ) • 1 + K - (V ^ 2 + V) := by rw [← ident]; abel
    rw [he]
    simp [mul_sub, sub_mul, add_mul, mul_add, vk, kv, pow_two, Matrix.mul_assoc]
  have tr_cast (M : Mat n) : (f.mapMatrix M).trace = f M.trace :=
    (AddMonoidHom.map_trace f M).symm
  have tv : V.trace = 0 := by
    change (f.mapMatrix (A G)).trace = 0
    rw [tr_cast, G.trace_adjMatrix ℕ, map_zero]
  have th : H.trace = 0 := by
    have ht : (Q G a).trace = 0 := by
      apply sum_eq_zero
      intro i _
      have adj2 : (A G ^ 2) i i = a + 1 := by
        rw [pow_two, G.adjMatrix_mul_self_apply_self, degree]; rfl
      simp [Matrix.diag, Q, adj2, A]
    change (f.mapMatrix (Q G a)).trace = 0
    rw [tr_cast, ht, map_zero]
  have tvh : (V * H).trace = 0 := by
    have ht : (A G * Q G a).trace = 0 := by
      apply sum_eq_zero
      intro i _
      change (A G * Q G a) i i = 0
      rw [G.adjMatrix_mul_apply]
      apply sum_eq_zero
      intro j hj
      have adj := ((G.mem_neighborFinset i j).mp hj).symm
      simp [Q, Matrix.one_apply, adj.ne, A, adjMatrix_apply, adj]
    change (f.mapMatrix (A G) * f.mapMatrix (Q G a)).trace = 0
    rw [← map_mul, tr_cast, ht, map_zero]
  have tk : K.trace = n := by simp [K, f, J, Matrix.trace, Matrix.diag]
  have sk : S * K = (2 * (a + 1 : ℝ) + 1) • K := by
    simp only [S, add_mul, Matrix.smul_mul, vk, one_mul, Nat.cast_add, Nat.cast_one]; module
  have s2 : S ^ 2 = (4 * (↑(a + 1 : ℕ) : ℝ) - 3) • 1 + (4 * (n : ℝ)) • R -
      (4 : ℝ) • H := by
    have v2 : V * V = (a : ℝ) • 1 + K - H - V := by
      rw [← ident, pow_two]; abel
    have scale : (4 * (n : ℝ)) • R = (4 : ℝ) • K := by simp [R, smul_smul, nz]
    rw [scale]
    simp only [S, pow_two, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, one_mul,
      mul_one, v2, Nat.cast_add, Nat.cast_one]; module
  have tests := CageExcessOneSpectrum.square_tests hd hn symS symH symR
    (by simp [S, add_mul, mul_add, vh])
    (by simp [S, R, add_mul, mul_add, kv, vk, smul_smul, mul_comm, mul_assoc])
    hh (by simp [R, hk]) (by simp [R, kh])
    (by simp [R, kk, smul_smul, nz]) s2
    (by simp [S, Matrix.trace_add, Matrix.trace_smul, tv])
    (by simp [S, add_mul, Matrix.trace_add, Matrix.trace_smul, tvh, th])
    (by simp [R, sk, Matrix.trace_smul, smul_smul, tk, nz, mul_comm])
  apply CageExcessOneSpectrum.incompatible hd tests.1
  intro four
  apply tests.2
  intro h
  have factor : ((a : ℤ) + 1) * (a + 1 - 4) = 0 := by
    zify at ord h; nlinarith
  rcases mul_eq_zero.mp factor with l | r <;> omega

/-- In degree twenty a strict diameter-two bound also excludes the Moore
order 401. Brown's obstruction excludes the next order, 402. -/
public theorem lower_20_5 : Cage.LowerBound 20 5 403 := by
  have prior : Cage.LowerBound 20 5 402 := CageMooreDiameter.lower_of_diameter
    (k := 2) (m := 401) (by decide) DegreeDiameterSmallDefect.upper_20_two (by decide)
  intro n hn G hG
  by_cases small : n < 402
  · exact prior n small G hG
  · exact no_excess_one (by decide : 3 ≤ 20) (by omega) G hG

end LeapsInBounds.Proofs.CageBrown
