module

public import LeapsInBounds.Proofs.BookRamsey51031.NearBasics
public import LeapsInBounds.Proofs.BookRamseyGen.TightSet

/-!
# R(B_5, B_10) <= 31: ten tight vertices

For the cell `(5, 10, 31)` with reference degree `14` we have `κ = 10`, which is not a rational square. Let `t` be
the number of tight vertices. The first inequality of `tight_set_bounds` shows that `t >= 10` forces the even
dimension `m` of `U + M U` to be at least `18` (`dim_ge`). The second inequality then reads

  `(62 + sigma - (496 + 2 sigma)/31)^2 <=
     (30 - m) (558 + 5 sigma + Q - 10 m - 2 (7936 + 64 sigma + 4 Q)/31 + (496 + 2 sigma)^2/961)`,

which fails for every `18 <= m <= 30` for the values of `(sigma, Q)` of the histograms treated here
(`near_false`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

/-- A quadratic with negative discriminant and positive leading coefficient is positive. -/
theorem quad_pos (a b c x : ℚ) (ha : 0 < a) (hd : b ^ 2 < 4 * a * c) : 0 < a * x ^ 2 + b * x + c := by
  nlinarith [sq_nonneg (2 * a * x + b)]

/-- The first trace inequality, cleared of denominators. -/
theorem first_clear (t g z : ℚ) (ht : 0 < t)
    (I : ((t - 1) * 2 - z / t) ^ 2 ≤ g * (10 * g - 10 * (t - 1) + t * 2 ^ 2 + z - (t * 2 + z) ^ 2 / t ^ 2)) :
    (1 + g) * z ^ 2 + (4 * g * t - g * t ^ 2 - 4 * t * (t - 1)) * z +
      (4 * t ^ 2 * (t - 1) ^ 2 - g * t ^ 2 * (10 * g - 6 * t + 10) + 4 * g * t ^ 2) ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left I (sq_nonneg t)
  have e1 : t ^ 2 * ((t - 1) * 2 - z / t) ^ 2 = (2 * t * (t - 1) - z) ^ 2 := by field_simp
  have e2 : t ^ 2 * (g * (10 * g - 10 * (t - 1) + t * 2 ^ 2 + z - (t * 2 + z) ^ 2 / t ^ 2)) =
      g * (t ^ 2 * (10 * g - 10 * (t - 1) + 4 * t + z) - (2 * t + z) ^ 2) := by field_simp; ring
  rw [e1, e2] at h
  nlinarith

/-- With at least ten tight vertices, the even dimension `m` is at least `18`. -/
theorem dim_ge (t m : ℕ) (z : ℤ) (ht : 10 ≤ t) (hm : Even m) (hlo : (t : ℚ) - 1 ≤ m) (hz0 : 0 ≤ z)
    (hz1 : z ≤ (t : ℤ) ^ 2)
    (I : (((t : ℚ) - 1) * 2 - z / t) ^ 2 ≤
      ((m : ℚ) - (t - 1)) * (10 * ((m : ℚ) - (t - 1)) - 10 * (t - 1) + t * 2 ^ 2 + z - (t * 2 + z) ^ 2 / (t : ℚ) ^ 2)) :
    18 ≤ m := by
  by_contra hlt
  have hm16 : m ≤ 16 := by
    obtain ⟨k, hk⟩ := hm
    omega
  have hlo' : t ≤ m + 1 := by
    have : (t : ℚ) ≤ m + 1 := by linarith
    exact_mod_cast this
  have tpos : (0 : ℚ) < t := by positivity
  have c := first_clear t ((m : ℚ) - (t - 1)) z tpos I
  have z0 : (0 : ℚ) ≤ z := by exact_mod_cast hz0
  have z1 : (z : ℚ) ≤ (t : ℚ) ^ 2 := by exact_mod_cast hz1
  generalize (z : ℚ) = q at c z0 z1
  clear I hz0 hz1 hlo hlt
  obtain ⟨k, hk⟩ := hm
  subst hk
  have ht17 : t ≤ 17 := by omega
  have hk8 : k ≤ 8 := by omega
  have hk4 : 4 ≤ k := by omega
  have key := sq_nonneg (2 * (1 + (((k + k : ℕ) : ℚ) - (t - 1))) * q +
    (4 * (((k + k : ℕ) : ℚ) - (t - 1)) * t - (((k + k : ℕ) : ℚ) - (t - 1)) * (t : ℚ) ^ 2 - 4 * t * (t - 1)))
  have key2 : 0 ≤ ((t : ℚ) ^ 2 - q) * ((t : ℚ) ^ 2 - q) := mul_nonneg (by linarith) (by linarith)
  interval_cases t <;> interval_cases k <;> first
    | omega
    | (norm_num at c z1 key key2; nlinarith)

/-- The second trace inequality for the cell, cleared of denominators (multiplied by `31^2`). -/
def SecondIneq (σ Q : ℤ) (m : ℕ) : Prop :=
  (31 * (62 + σ) - (496 + 2 * σ)) ^ 2 ≤
    (30 - (m : ℤ)) * (961 * (558 + 5 * σ + Q - 10 * m) - 62 * (7936 + 64 * σ + 4 * Q) + (496 + 2 * σ) ^ 2)

instance (σ Q : ℤ) (m : ℕ) : Decidable (SecondIneq σ Q m) := by unfold SecondIneq; infer_instance

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

/-- With at least ten tight vertices, the second trace inequality holds for some `18 <= m <= 30`. -/
theorem near_bound (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (ht : 10 ≤ #(tightSet G)) :
    ∃ m : ℕ, 18 ≤ m ∧ m ≤ 30 ∧ SecondIneq (sgm G 14) (Qs G) m := by
  have hT : ∀ z ∈ tightSet G, Tight G 14 z := fun z hz => (mem_filter.mp hz).2
  obtain ⟨m, z, hev, hlo, hhi, hz0, hz1, I, II⟩ := tight_set_bounds G 14 2 4 hc5 hh5 red blue (tightSet G) hT
    (by omega) (by norm_num)
  have e : ((14 - 2 * 4 + 2 ^ 2 : ℤ) : ℚ) = 10 := by norm_num
  have cN : (Fintype.card (Fin Cell.N) : ℚ) = 31 := by exact_mod_cast cardN
  rw [e] at I II
  have cNz : ((Fintype.card (Fin Cell.N) : ℕ) : ℤ) = 31 := cardN
  rw [cN] at hhi II
  simp only [cNz] at II
  push_cast at I II
  have h18 := dim_ge _ m z ht hev hlo hz0 hz1 I
  have h30 : m ≤ 30 := by
    have : (m : ℚ) ≤ 30 := by linarith
    exact_mod_cast this
  refine ⟨m, h18, h30, ?_⟩
  have eQ : (Qsm G 14 : ℚ) = (Qs G : ℚ) := rfl
  rw [eQ] at II
  have h := mul_le_mul_of_nonneg_left II (by norm_num : (0 : ℚ) ≤ 961)
  have goal : ((31 * (62 + sgm G 14) - (496 + 2 * sgm G 14)) ^ 2 : ℚ) ≤
      (30 - (m : ℚ)) * (961 * (558 + 5 * sgm G 14 + Qs G - 10 * m) - 62 * (7936 + 64 * sgm G 14 + 4 * Qs G) +
        (496 + 2 * sgm G 14) ^ 2) := by
    linarith
  unfold SecondIneq
  exact_mod_cast goal

/-- A graph of the cell with at least ten tight vertices does not exist if the second trace inequality fails
for every `18 <= m <= 30`. -/
theorem near_false (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (σ Q : ℤ) (hs : sgm G 14 = σ) (hQ : Qs G = Q)
    (ht : 10 ≤ #(tightSet G)) (hob : ∀ m : ℕ, m ≤ 30 → 18 ≤ m → ¬ SecondIneq σ Q m) : False := by
  obtain ⟨m, h18, h30, h⟩ := near_bound G red blue ht
  rw [hs, hQ] at h
  exact hob m h30 h18 h

end LeapsInBounds.Proofs.BookRamsey51031
