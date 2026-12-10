module

public import LeapsInBounds.Proofs.BookRamseyGen.TriRows

/-!
# R(B_m, B_n) <= N, generic cell: the weighted triangle inequality on a degree histogram

Write `d_u` for red degrees and `c_uv` for red codegrees.

* A red triangle `uvw` has `d_u + d_v + d_w - c_uv - c_uw - c_vw ≤ N` (inclusion-exclusion, `tri_ie`). Summed over
  the ordered red triangles this gives `∑_{u,v} A_uv c_uv (3 (d_u + d_v) - 2N - 6 c_uv) ≤ 0` (`wtri`).
* For any weights `y : ℤ → ℤ` and `γ`, let `τ(uv) = 4 c (3(d_u + d_v) - 2N - 6c) - y(d_u) - y(d_v) + γ c` on a red pair
  and `τ(uv) = γ c` on a blue pair. Then `∑_{u ≠ v} τ = 4 ∑ (wtri) - 2 ∑_u d_u y(d_u) + γ ∑_u d_u (d_u - 1)`.
* The codegree of a pair lies in a range given by the two degrees: `max(0, i + j - N) ≤ c ≤ min(i - 1, j - 1, λ)` on a
  red pair and `max(0, i + j - N + 2) ≤ c ≤ min(i, j, i + j - b)` on a blue pair, `b = N - 1 - n`. `τ` is concave in
  `c` on a red pair and linear on a blue pair, so `τ(uv) ≥ μ(d_u, d_v)`, the least value at the end points
  (`tau_ge_mu`).
* Hence `Φ = ∑_{u ≠ v} μ(d_u, d_v) + 2 ∑_u d_u y(d_u) - γ ∑_u d_u (d_u - 1) ≤ 0` (`phi_le`). `phiCheck` rejects a
  histogram if `Φ > 0` for one of the given parameters `β`, with `y(i) = 2β(2i - b - λ) - Nλ` and `γ = 4(3λ - β)`
  (`phiCheck_sound`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-! ## The weighted triangle inequality -/

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Cell] [DecidableEq V] in
/-- Inclusion-exclusion for the red neighbourhoods of three vertices. -/
theorem tri_ie (x y z : V) :
    degR G x + degR G y + degR G z - cRR G x y - cRR G y z - cRR G x z ≤ Fintype.card V := by
  have pt : ∀ w, ar G x w + ar G y w + ar G z w - ar G x w * ar G y w - ar G y w * ar G z w -
      ar G x w * ar G z w ≤ 1 := by
    intro w
    rcases ar_zero_or_one G x w with a | a <;> rcases ar_zero_or_one G y w with b | b <;>
      rcases ar_zero_or_one G z w with c | c <;> rw [a, b, c] <;> norm_num
  have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at s
  simp only [degR, cRR]
  linarith

/-- The indicator of an ordered red triangle. -/
def triT (u v w : V) : ℤ := ar G u v * ar G u w * ar G v w

omit [Cell] [DecidableEq V] in
theorem sum_w_tri (f : V → V → ℤ) :
    ∑ u, ∑ v, ∑ w, triT G u v w * f u v = ∑ u, ∑ v, ar G u v * cRR G u v * f u v := by
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  simp only [triT, cRR, mul_sum, sum_mul]
  apply sum_congr rfl; intro w _
  ring

omit [Cell] [DecidableEq V] in
theorem sum_v_tri (g : V → V → ℤ) :
    ∑ u, ∑ v, ∑ w, triT G u v w * g u w = ∑ u, ∑ v, ar G u v * cRR G u v * g u v := by
  apply sum_congr rfl; intro u _
  rw [sum_comm]
  apply sum_congr rfl; intro w _
  simp only [triT, cRR, mul_sum, sum_mul]
  apply sum_congr rfl; intro v _
  rw [ar_symm G v w]
  ring

omit [Cell] [DecidableEq V] in
theorem sum_u_tri (g : V → V → ℤ) :
    ∑ u, ∑ v, ∑ w, triT G u v w * g v w = ∑ u, ∑ v, ar G u v * cRR G u v * g u v := by
  rw [sum_comm]
  apply sum_congr rfl; intro v _
  rw [sum_comm]
  apply sum_congr rfl; intro w _
  simp only [triT, cRR, mul_sum, sum_mul]
  apply sum_congr rfl; intro u _
  rw [ar_symm G u v, ar_symm G u w]
  ring

omit [Cell] [DecidableEq V] in
theorem sum_swap_deg :
    ∑ u, ∑ v, ar G u v * cRR G u v * degR G u = ∑ u, ∑ v, ar G u v * cRR G u v * degR G v := by
  rw [sum_comm]
  apply sum_congr rfl; intro v _; apply sum_congr rfl; intro u _
  rw [ar_symm G v u, cRR_comm G v u]

omit [Cell] [DecidableEq V] in
/-- The weighted triangle inequality. -/
theorem wtri : ∑ u, ∑ v, ar G u v * cRR G u v *
    (3 * (degR G u + degR G v) - 2 * Fintype.card V - 6 * cRR G u v) ≤ 0 := by
  have pt : ∀ u v w, triT G u v w * (degR G u + degR G v + degR G w - cRR G u v - cRR G u w - cRR G v w -
      Fintype.card V) ≤ 0 := by
    intro u v w
    have t := tri_ie G u v w
    have t0 : 0 ≤ triT G u v w := mul_nonneg (mul_nonneg (ar_nonneg' G u v) (ar_nonneg' G u w)) (ar_nonneg' G v w)
    exact mul_nonpos_of_nonneg_of_nonpos t0 (by linarith)
  have s : ∑ u, ∑ v, ∑ w, triT G u v w * (degR G u + degR G v + degR G w - cRR G u v - cRR G u w - cRR G v w -
      Fintype.card V) ≤ 0 :=
    sum_nonpos (fun u _ => sum_nonpos (fun v _ => sum_nonpos (fun w _ => pt u v w)))
  have split : ∀ u v w, triT G u v w * (degR G u + degR G v + degR G w - cRR G u v - cRR G u w - cRR G v w -
      Fintype.card V) = triT G u v w * (degR G u + degR G v - cRR G u v - Fintype.card V) +
        triT G u v w * (degR G w - cRR G u w) - triT G u v w * cRR G v w := by intros; ring
  simp only [split, sum_add_distrib, sum_sub_distrib] at s
  rw [sum_w_tri G (fun u v => degR G u + degR G v - cRR G u v - Fintype.card V),
    sum_v_tri G (fun u w => degR G w - cRR G u w), sum_u_tri G (fun v w => cRR G v w)] at s
  have sym := sum_swap_deg G
  have goal : ∑ u, ∑ v, ar G u v * cRR G u v * (3 * (degR G u + degR G v) - 2 * Fintype.card V - 6 * cRR G u v) =
      2 * ((∑ u, ∑ v, ar G u v * cRR G u v * (degR G u + degR G v - cRR G u v - Fintype.card V)) +
        (∑ u, ∑ v, ar G u v * cRR G u v * (degR G v - cRR G u v)) - ∑ u, ∑ v, ar G u v * cRR G u v * cRR G u v) +
      (∑ u, ∑ v, ar G u v * cRR G u v * degR G u - ∑ u, ∑ v, ar G u v * cRR G u v * degR G v) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    ring
  rw [goal, sym, sub_self, add_zero]
  linarith

end Graph

/-! ## Pair terms and their least values -/

/-- The range of the red codegree of a red pair of degrees `i, j`, and of a blue pair. -/
def loR (i j : ℤ) : ℤ := max 0 (i + j - NV)
def hiR (i j : ℤ) : ℤ := min (i - 1) (min (j - 1) (CR : ℤ))
def loB (i j : ℤ) : ℤ := max 0 (i + j - NV + 2)
def hiB (i j : ℤ) : ℤ := min i (min j (i + j - (NV - 1 - (Cell.n : ℤ))))

/-- The term of a red pair with codegree `c`. -/
def redT (y : ℤ → ℤ) (γ i j c : ℤ) : ℤ := 4 * c * (3 * (i + j) - 2 * NV - 6 * c) - y i - y j + γ * c

/-- The least element of a list (`0` for the empty list). -/
def minL : List ℤ → ℤ
  | [] => 0
  | [a] => a
  | a :: b :: l => min a (minL (b :: l))

omit [Cell] in
theorem minL_le : ∀ (l : List ℤ) (x : ℤ), x ∈ l → minL l ≤ x
  | [], _, h => by simp at h
  | [a], x, h => by simp only [List.mem_singleton] at h; subst h; rfl
  | a :: b :: l, x, h => by
    simp only [minL]
    rcases List.mem_cons.mp h with e | h
    · subst e; exact min_le_left _ _
    · exact (min_le_right _ _).trans (minL_le (b :: l) x h)

/-- The least value of the pair term over the two ranges (end points). -/
def muT (y : ℤ → ℤ) (γ i j : ℤ) : ℤ :=
  minL ((if loR i j ≤ hiR i j then [redT y γ i j (loR i j), redT y γ i j (hiR i j)] else []) ++
    (if loB i j ≤ hiB i j then [γ * loB i j, γ * hiB i j] else []))

omit [Cell] in
theorem concave_ge (f : ℤ → ℤ) (a b k lo hi c : ℤ) (hf : ∀ x, f x = -a * x ^ 2 + b * x + k) (ha : 0 ≤ a)
    (h1 : lo ≤ c) (h2 : c ≤ hi) : min (f lo) (f hi) ≤ f c := by
  rcases eq_or_lt_of_le h1 with e | e
  · subst e; exact min_le_left _ _
  have key : (hi - lo) * f c - (hi - c) * f lo - (c - lo) * f hi = a * (c - lo) * (hi - c) * (hi - lo) := by
    rw [hf, hf, hf]; ring
  have p : 0 ≤ a * (c - lo) * (hi - c) * (hi - lo) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg ha (by omega)) (by omega)) (by omega)
  have m1 := min_le_left (f lo) (f hi)
  have m2 := min_le_right (f lo) (f hi)
  have q1 : (hi - c) * min (f lo) (f hi) ≤ (hi - c) * f lo := mul_le_mul_of_nonneg_left m1 (by omega)
  have q2 : (c - lo) * min (f lo) (f hi) ≤ (c - lo) * f hi := mul_le_mul_of_nonneg_left m2 (by omega)
  have : (hi - lo) * min (f lo) (f hi) ≤ (hi - lo) * f c := by nlinarith
  exact le_of_mul_le_mul_left this (by omega)

section Sound
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

theorem ab_nonneg' (u w : Fin Cell.N) : 0 ≤ ab G u w := by
  unfold ab ar; split_ifs <;> simp_all

include red blue in
/-- On a pair `u ≠ v`, the pair term is at least its least value `muT`. -/
theorem tau_ge_mu (y : ℤ → ℤ) (γ : ℤ) {u v : Fin Cell.N} (ne : u ≠ v) :
    muT y γ (degR G u) (degR G v) ≤
      ar G u v * (4 * cRR G u v * (3 * (degR G u + degR G v) - 2 * NV - 6 * cRR G u v) - y (degR G u) -
        y (degR G v)) + γ * cRR G u v := by
  have c0 : 0 ≤ cRR G u v := sum_nonneg (fun w _ => mul_nonneg (ar_nonneg' G u w) (ar_nonneg' G v w))
  have hN : (Fintype.card (Fin Cell.N) : ℤ) = NV := by simp [NV]
  by_cases adj : G.Adj u v
  · have a : ar G u v = 1 := by simp [ar, adj]
    obtain ⟨-, -, hRB, hBR⟩ := counts_red G ne adj
    have rb : 0 ≤ cRB G u v := sum_nonneg (fun w _ => mul_nonneg (ar_nonneg' G u w) (ab_nonneg' G v w))
    have br : 0 ≤ cBR G u v := sum_nonneg (fun w _ => mul_nonneg (ab_nonneg' G u w) (ar_nonneg' G v w))
    have cl := cRR_le_CR G red blue adj
    have un : degR G u + degR G v - cRR G u v ≤ NV := by
      have pt : ∀ w, ar G u w + ar G v w - ar G u w * ar G v w ≤ 1 := by
        intro w
        rcases ar_zero_or_one G u w with p | p <;> rcases ar_zero_or_one G v w with q | q <;> rw [p, q] <;> norm_num
      have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at s
      rw [hN] at s
      simp only [degR, cRR]
      linarith
    have hlo : loR (degR G u) (degR G v) ≤ cRR G u v := max_le c0 (by linarith)
    have hhi : cRR G u v ≤ hiR (degR G u) (degR G v) := le_min (by linarith) (le_min (by linarith) cl)
    have mem : min (redT y γ (degR G u) (degR G v) (loR (degR G u) (degR G v)))
        (redT y γ (degR G u) (degR G v) (hiR (degR G u) (degR G v))) ≤
        redT y γ (degR G u) (degR G v) (cRR G u v) :=
      concave_ge (redT y γ (degR G u) (degR G v)) 24 (12 * (degR G u + degR G v) - 8 * NV + γ)
        (-y (degR G u) - y (degR G v)) _ _ _ (fun x => by simp only [redT]; ring) (by norm_num) hlo hhi
    have hm : muT y γ (degR G u) (degR G v) ≤
        min (redT y γ (degR G u) (degR G v) (loR (degR G u) (degR G v)))
          (redT y γ (degR G u) (degR G v) (hiR (degR G u) (degR G v))) := by
      rcases min_choice (redT y γ (degR G u) (degR G v) (loR (degR G u) (degR G v)))
          (redT y γ (degR G u) (degR G v) (hiR (degR G u) (degR G v))) with e | e <;> rw [e] <;>
        apply minL_le <;> simp [le_trans hlo hhi]
    rw [a]
    have : redT y γ (degR G u) (degR G v) (cRR G u v) = 1 * (4 * cRR G u v * (3 * (degR G u + degR G v) -
        2 * NV - 6 * cRR G u v) - y (degR G u) - y (degR G v)) + γ * cRR G u v := by simp only [redT]; ring
    rw [← this]
    exact hm.trans mem
  · have a : ar G u v = 0 := by simp [ar, adj]
    obtain ⟨hBB, hRR, hRB, hBR⟩ := counts_blue G ne adj
    have bb : 0 ≤ cBB G u v := sum_nonneg (fun w _ => mul_nonneg (ab_nonneg' G u w) (ab_nonneg' G v w))
    have rb : 0 ≤ cRB G u v := sum_nonneg (fun w _ => mul_nonneg (ar_nonneg' G u w) (ab_nonneg' G v w))
    have br : 0 ≤ cBR G u v := sum_nonneg (fun w _ => mul_nonneg (ab_nonneg' G u w) (ar_nonneg' G v w))
    have cb := cBB_le_CB G red blue ne adj
    rw [hN] at hRR
    have eCB : (CB : ℤ) = Cell.n - 1 := by have := Cell.n_pos; simp [CB]; omega
    have hlo : loB (degR G u) (degR G v) ≤ cRR G u v := max_le c0 (by linarith)
    have hhi : cRR G u v ≤ hiB (degR G u) (degR G v) :=
      le_min (by linarith) (le_min (by linarith) (by linarith))
    have lin : min (γ * loB (degR G u) (degR G v)) (γ * hiB (degR G u) (degR G v)) ≤ γ * cRR G u v := by
      rcases le_total 0 γ with g | g
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo g)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi g)
    have hm : muT y γ (degR G u) (degR G v) ≤
        min (γ * loB (degR G u) (degR G v)) (γ * hiB (degR G u) (degR G v)) := by
      rcases min_choice (γ * loB (degR G u) (degR G v)) (γ * hiB (degR G u) (degR G v)) with e | e <;> rw [e] <;>
        apply minL_le <;> simp [le_trans hlo hhi]
    rw [a]
    simp only [zero_mul, zero_add]
    exact hm.trans lin

/-- `Φ` on the classes `cls` (degree, size), for weights `y` and `γ`. -/
def phiVal (y : ℤ → ℤ) (γ : ℤ) (cls : List (ℤ × ℤ)) : ℤ :=
  (cls.map (fun p => p.2 * (cls.map (fun q => q.2 * muT y γ p.1 q.1)).sum)).sum -
    (cls.map (fun p => p.2 * muT y γ p.1 p.1)).sum + 2 * (cls.map (fun p => p.2 * (p.1 * y p.1))).sum -
    γ * (cls.map (fun p => p.2 * (p.1 * (p.1 - 1)))).sum

variable (cls : List (ℤ × ℤ)) (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)

include red blue hnd hmem hcnt in
/-- `Φ ≤ 0` for every graph of the cell with the classes `cls`. -/
theorem phi_le (y : ℤ → ℤ) (γ : ℤ) : phiVal y γ cls ≤ 0 := by
  have hN : (Fintype.card (Fin Cell.N) : ℤ) = NV := by simp [NV]
  have W := wtri G
  rw [hN] at W
  set d := fun u => degR G u
  -- the pair terms
  have ident : ∑ u, ∑ v, (ar G u v * (4 * cRR G u v * (3 * (degR G u + degR G v) - 2 * NV - 6 * cRR G u v) -
      y (degR G u) - y (degR G v)) + γ * cRR G u v) =
      4 * (∑ u, ∑ v, ar G u v * cRR G u v * (3 * (degR G u + degR G v) - 2 * NV - 6 * cRR G u v)) -
        2 * ∑ u, degR G u * y (degR G u) + γ * ∑ u, degR G u ^ 2 := by
    have e1 : ∑ u, ∑ v, ar G u v * y (degR G u) = ∑ u, degR G u * y (degR G u) := by
      apply sum_congr rfl; intro u _; rw [← sum_mul]; rfl
    have e2 : ∑ u, ∑ v, ar G u v * y (degR G v) = ∑ u, degR G u * y (degR G u) := by
      rw [sum_comm]; apply sum_congr rfl; intro v _
      rw [← sum_mul]; congr 1; simp only [degR]; exact sum_congr rfl (fun u _ => ar_symm G u v)
    have e3 : ∑ u, ∑ v, cRR G u v = ∑ u, degR G u ^ 2 := by
      simp only [sum_cRR]
      rw [sum_comm]; apply sum_congr rfl; intro w _
      rw [← sum_mul, sq]; congr 1; simp only [degR]; exact sum_congr rfl (fun u _ => ar_symm G u w)
    have split : ∀ u v, ar G u v * (4 * cRR G u v * (3 * (degR G u + degR G v) - 2 * NV - 6 * cRR G u v) -
        y (degR G u) - y (degR G v)) + γ * cRR G u v =
        4 * (ar G u v * cRR G u v * (3 * (degR G u + degR G v) - 2 * NV - 6 * cRR G u v)) -
          ar G u v * y (degR G u) - ar G u v * y (degR G v) + γ * cRR G u v := by intros; ring
    simp only [split, sum_add_distrib, sum_sub_distrib, ← mul_sum, e1, e2, e3]
    ring
  -- each pair term is at least its least value; the diagonal terms are `γ d_u`
  have low : ∀ u v, (if u = v then γ * degR G u else muT y γ (degR G u) (degR G v)) ≤
      ar G u v * (4 * cRR G u v * (3 * (degR G u + degR G v) - 2 * NV - 6 * cRR G u v) - y (degR G u) -
        y (degR G v)) + γ * cRR G u v := by
    intro u v
    by_cases e : u = v
    · subst e; simp [ar_self, cRR_self]
    · simp only [e, ↓reduceIte]; exact tau_ge_mu G red blue y γ e
  have s := sum_le_sum (fun u (_ : u ∈ univ) => sum_le_sum (fun v (_ : v ∈ univ) => low u v))
  rw [ident] at s
  have diag : ∑ u, ∑ v, (if u = v then γ * degR G u else muT y γ (degR G u) (degR G v)) =
      ∑ u, ∑ v, muT y γ (degR G u) (degR G v) - ∑ u, muT y γ (degR G u) (degR G u) + γ * ∑ u, degR G u := by
    have pt : ∀ u v, (if u = v then γ * degR G u else muT y γ (degR G u) (degR G v)) =
        muT y γ (degR G u) (degR G v) + (if u = v then γ * degR G u - muT y γ (degR G u) (degR G u) else 0) := by
      intro u v; by_cases e : u = v
      · subst e; simp
      · simp [e]
    simp only [pt, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_sub_distrib, ← mul_sum]
    ring
  rw [diag] at s
  -- by classes
  have c1 : ∑ u, ∑ v, muT y γ (degR G u) (degR G v) =
      (cls.map (fun p => p.2 * (cls.map (fun q => q.2 * muT y γ p.1 q.1)).sum)).sum := by
    have inner : ∀ u, ∑ v, muT y γ (degR G u) (degR G v) = (cls.map (fun q => q.2 * muT y γ (degR G u) q.1)).sum :=
      fun u => wfiber1 G cls hnd hmem hcnt (fun e => muT y γ (degR G u) e)
    simp only [inner]
    exact wfiber1 G cls hnd hmem hcnt (fun e => (cls.map (fun q => q.2 * muT y γ e q.1)).sum)
  have c2 := wfiber1 G cls hnd hmem hcnt (fun e => muT y γ e e)
  have c3 := wfiber1 G cls hnd hmem hcnt (fun e => e * y e)
  have c4 := wfiber1 G cls hnd hmem hcnt (fun e => e * (e - 1))
  have c5 : ∑ u, degR G u ^ 2 - ∑ u, degR G u = ∑ u, degR G u * (degR G u - 1) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro u _; ring
  simp only [phiVal]
  rw [← c1, ← c2, ← c3, ← c4, ← c5]
  linarith

end Sound

/-! ## The check -/

/-- The weights of the parameter `β`: `y(i) = 2β(2i - b - λ) - Nλ`, `γ = 4(3λ - β)` (all times `4`). -/
def yB (β : ℤ) (i : ℤ) : ℤ := 2 * β * (2 * i - (NV - 1 - (Cell.n : ℤ)) - CR) - NV * CR
def gB (β : ℤ) : ℤ := 4 * (3 * (CR : ℤ) - β)

/-- `Φ > 0` for one of the parameters `β`. -/
def phiCheck (betas : List ℤ) (cls : List (ℤ × ℤ)) : Bool :=
  decide (cls.map Prod.fst).Nodup && betas.any (fun β => decide (0 < phiVal (yB β) (gB β) cls))

/-- A histogram over `vals` whose classes pass `phiCheck` does not occur. -/
theorem noHist_of_phi (vals hv : List ℕ) (betas : List ℤ) (h : phiCheck betas (clsOf vals hv) = true) :
    NoHist vals hv := by
  simp only [phiCheck, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨hnd, β, _, hpos⟩ := h
  intro G _ red blue hdeg hcount
  obtain ⟨hmem, hcnt⟩ := clsOf_mem vals hv G hdeg hcount
  have := phi_le G red blue (clsOf vals hv) hnd hmem hcnt (yB β) (gB β)
  omega

end LeapsInBounds.Proofs.BookRamseyGen
