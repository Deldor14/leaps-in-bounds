module

public import LeapsInBounds.Proofs.DegreeDiameterFiveTwo
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# A finite trace test near the diameter-two Moore bound

With zero or one repeated length-two connection per vertex, the excess
matrix is zero or a perfect matching of nonadjacent pairs. Iterating
the walk identity gives both ordinary and mixed traces at every power.
At prime powers of the adjacency matrix the ordinary trace must vanish
modulo that prime. This extends the fifth-trace calculation of
`DegreeDiameterModFive` to arbitrary prime exponents.
-/

namespace LeapsInBounds.Proofs.DegreeDiameterSmallDefect

open Matrix Finset SimpleGraph DegreeDiameterFiveTwo

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ
private def J {n : ℕ} : Mat n := .of fun _ _ => 1
variable {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
private abbrev A := G.adjMatrix ℕ

private def excess (r : ℕ) : Mat n := .of fun i j =>
  (A G ^ 2) i j + A G i j - (r * (1 : Mat n) i j + 1)

private lemma base (reg : ∀ i, G.degree i = r+1)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 2) :
    A G ^ 2 + A G = r • (1 : Mat n) + J + excess G r := by
  ext i j
  exact (Nat.add_sub_of_le (cover_entry G reg diam i j)).symm

private lemma symm_excess (r : ℕ) (i j : Fin n) : excess G r i j = excess G r j i := by
  have sym := G.isSymm_adjMatrix (α := ℕ)
  simp only [excess, Matrix.of_apply, A]
  rw [sym.apply i j, (sym.pow 2).apply i j]
  by_cases h : i = j
  · subst j; rfl
  · simp [h, Ne.symm h]

private lemma row_excess (reg : ∀ i, G.degree i = r+1)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 2) (i : Fin n) :
    ∑ j, excess G r i j = (r+1)^2 + 1 - n := by
  have r1 : ∑ j, A G i j = r+1 := by simpa using row_count G reg 1 i
  have h := congrArg (fun M : Mat n => ∑ j, M i j) (base G reg diam)
  simp only [Matrix.add_apply, Finset.sum_add_distrib] at h
  rw [row_count G reg 2 i, r1] at h
  simp [J, Matrix.one_apply] at h
  omega

private lemma row_pair (M : Mat n) {e : ℕ} (rows : ∀ i, ∑ j, M i j = e) (i j k : Fin n)
    (hne : j ≠ k) : M i j + M i k ≤ e := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := M i) (s := {j,k}) (t := univ)
    (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simpa [hne, rows] using h

private lemma matching (M : Mat n) (sym : ∀ i j, M i j = M j i)
    {e : ℕ} (he : e ≤ 1) (rows : ∀ i, ∑ j, M i j = e) : M^2 = e • (1 : Mat n) := by
  ext i j
  rw [pow_two, Matrix.mul_apply]
  by_cases h : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, nsmul_eq_mul, mul_one]
    rw [← rows i]
    apply sum_congr rfl
    intro k _
    rw [sym k i]
    have bound := single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) (mem_univ k)
    rw [rows] at bound
    rcases (by omega : M i k = 0 ∨ M i k = 1) with z | z <;> simp [z]
  · simp only [Matrix.smul_apply, Matrix.one_apply, ite_eq_right h, smul_zero]
    apply sum_eq_zero
    intro k _
    rw [sym i k]
    have bound := row_pair M rows k i j h
    rcases (by omega : M k i = 0 ∨ M k j = 0) with z | z <;> simp [z]

/-- Every edge of a triangle would account for an excess, so two excesses
would occur in the row at each of its vertices. -/
private lemma edge_zero {e : ℕ} (he : e ≤ 1) (rows : ∀ i, ∑ j, excess G r i j = e)
    {i j : Fin n} (edge : G.Adj i j) : excess G r i j = 0 := by
  have on_edge {u v : Fin n} (h : G.Adj u v) : excess G r u v = (A G ^ 2) u v := by
    simp [excess, A, Matrix.one_apply, h.ne, h]
  rw [on_edge edge]
  by_contra! pos
  have hs : 0 < ∑ k ∈ G.neighborFinset i, A G k j := by
    simpa only [pow_two, G.adjMatrix_mul_apply, Nat.pos_iff_ne_zero] using pos
  obtain ⟨k,hk,hkj⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs
  have ik := (G.mem_neighborFinset i k).mp hk
  have kj : G.Adj k j := by by_contra hn; simp [A,hn] at hkj
  have pair := row_pair (excess G r) rows i k j kj.ne
  rw [on_edge ik, on_edge edge] at pair
  have back := single_le_sum (f := fun u => A G u k) (fun _ _ => Nat.zero_le _)
    ((G.mem_neighborFinset i j).mpr edge)
  have step : 1 ≤ (A G ^ 2) i k := by
    simpa [pow_two, G.adjMatrix_mul_apply, A, kj.symm] using back
  omega

/-- The paired traces of the adjacency matrix and its product with the
excess matrix, computed from the degree, order and defect. -/
public def traces (d n e : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n,0)
  | 1 => (0,0)
  | k+2 =>
    let a := traces d n e k
    let b := traces d n e (k+1)
    ((d-1)*a.1 + d^k*n + a.2 - b.1, (d-1)*a.2 + d^k*(e*n) + e*a.1 - b.2)

private lemma trace_exact (reg : ∀ i, G.degree i = r+1)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 2) {e : ℕ}
    (defect : e = (r+1)^2+1-n) (he : e ≤ 1) (k : ℕ) :
    (traces (r+1) n e k).1 = (A G ^ k).trace := by
  let Q := excess G r
  let t (j : ℕ) := (A G ^ j).trace
  let s (j : ℕ) := (A G ^ j * Q).trace
  have row (i : Fin n) : ∑ j, Q i j = e := by rw [defect]; exact row_excess G reg diam i
  have hQQ := matching Q (symm_excess G r) he row
  have hJQ : J * Q = e • J := by
    ext i j
    simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul, Matrix.smul_apply, nsmul_eq_mul, mul_one]
    calc ∑ k, Q k j = ∑ k, Q j k := sum_congr rfl fun k _ => symm_excess G r k j
         _ = e := row j
  have ones (j : ℕ) : A G ^ j * J = ((r+1)^j : ℕ) • J := by
    ext u v
    simpa [Matrix.mul_apply,J] using row_count G reg j u
  have tq : Q.trace = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have square : (A G ^ 2) i i = r+1 := by rw [pow_two,G.adjMatrix_mul_self_apply_self,reg]; rfl
    simp [Q, Matrix.diag, excess, square, A]
  have taq : (A G * Q).trace = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change (A G * Q) i i = 0
    rw [G.adjMatrix_mul_apply]
    exact sum_eq_zero fun j hj => edge_zero G he row ((G.mem_neighborFinset i j).mp hj).symm
  have step (j : ℕ) : A G ^ (j+2) + A G ^ (j+1) =
      r • (A G^j) + ((r+1)^j : ℕ) • J + A G ^ j * Q := by
    calc _ = A G ^ j * (A G^2 + A G) := by rw [mul_add, ← pow_add, ← pow_succ]
         _ = _ := by rw [base G reg diam, mul_add, mul_add, Matrix.mul_smul, mul_one, ones]
  have trJ : (J : Mat n).trace = n := by simp [J,Matrix.trace,Matrix.diag]
  have pure (j : ℕ) : t (j+2) + t (j+1) = r*t j + (r+1)^j*n + s j := by
    have h := congrArg Matrix.trace (step j)
    simp only [Matrix.trace_add,Matrix.trace_smul,trJ] at h
    simpa [t,s] using h
  have mixed (j : ℕ) : s (j+2) + s (j+1) = r*s j + (r+1)^j*(e*n) + e*t j := by
    have h := congrArg (fun M : Mat n => (M*Q).trace) (step j)
    simp only [add_mul,Matrix.smul_mul,hJQ,Matrix.mul_assoc (A G^j) Q Q,← pow_two Q,hQQ,
      Matrix.mul_smul,mul_one,Matrix.trace_add,Matrix.trace_smul,trJ] at h
    simpa [t,s] using h
  have eqpair (j : ℕ) : traces (r+1) n e j = (t j,s j) := by
    induction j using Nat.twoStepInduction with
    | zero => simp [traces,t,s,tq]
    | one => simp [traces,t,s,A,taq]
    | more j h0 h1 =>
      have u := pure j
      have v := mixed j
      simp only [traces,h0,h1,Nat.add_sub_cancel]
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  exact congrArg Prod.fst (eqpair k)

/-- At defect zero or one the trace at any prime exponent is divisible by
that prime. A nonzero computed residue excludes the proposed order. -/
public theorem prime_dvd_trace (reg : ∀ i, G.degree i = r+1)
    (diam : ∀ i j, ∃ p : G.Walk i j, p.length ≤ 2) {e : ℕ}
    (defect : e = (r+1)^2+1-n) (he : e ≤ 1) {p : ℕ} (prime : Nat.Prime p) :
    p ∣ (traces (r+1) n e p).1 := by
  have : Fact (Nat.Prime p) := ⟨prime⟩
  let f := Nat.castRingHom (ZMod p)
  have tr0 : (f.mapMatrix (A G)).trace = 0 := by
    change ((A G).map f).trace = 0
    rw [← AddMonoidHom.map_trace, G.trace_adjMatrix ℕ, map_zero]
  have mapped : (f.mapMatrix (A G)^p).trace = f ((A G^p).trace) := by
    rw [← map_pow]; exact (AddMonoidHom.map_trace f (A G^p)).symm
  have frob := ZMod.trace_pow_card (p := p) (f.mapMatrix (A G))
  rw [mapped,tr0,zero_pow prime.ne_zero] at frob
  rw [trace_exact G reg diam defect he]
  exact (ZMod.natCast_eq_zero_iff _ _).mp frob

/-- Two explicit prime obstructions improve the Moore bound by two. -/
public theorem upper_of_residues (r p q : ℕ) (hr : 2 ≤ r) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (full : ¬ p ∣ (traces (r+1) ((r+1)^2+1) 0 p).1)
    (near : ¬ q ∣ (traces (r+1) ((r+1)^2) 1 q).1) :
    DegreeDiameter.UpperBound (r+1) 2 ((r+1)^2-1) := by
  intro m G hG
  classical
  by_contra! h
  have moore := DegreeDiameterMoore.upper (r+1) 2 m G hG
  simp [Finset.sum_range_succ] at moore
  have ub : m ≤ (r+1)^2+1 := by nlinarith
  have pos : 1 ≤ (r+1)^2 := by nlinarith [Nat.zero_le (r*r)]
  have ord : m = (r+1)^2 ∨ m = (r+1)^2+1 := by omega
  obtain ⟨hd,diam⟩ := hG
  have deg (i : Fin m) : G.degree i ≤ r+1 := by
    refine le_trans (le_of_eq ?_) (hd i)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have reg (i : Fin m) : G.degree i = r+1 := by
    have card := order_le_at_vertex G deg diam i
    have bound := deg i
    by_contra! ne
    have small : G.degree i ≤ r := by omega
    have sc := Nat.mul_le_mul_left (r+1) small
    have low : (r+1)^2 ≤ m := by omega
    nlinarith
  rcases ord with hm | hm
  · subst m
    exact near (prime_dvd_trace G reg diam (e := 1) (by omega) (by decide) hq)
  · subst m
    exact full (prime_dvd_trace G reg diam (e := 0) (by omega) (by decide) hp)

/-- N(8,2) ≤ 63, using primes 11 at the Moore bound and 5 at defect one. -/
public theorem upper_eight : DegreeDiameter.UpperBound 8 2 63 :=
  upper_of_residues 7 11 5 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Further degrees in the catalog for which both small-defect obstructions apply. -/
public theorem upper_6_two : DegreeDiameter.UpperBound 6 2 35 :=
  upper_of_residues 5 7 5 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_10_two : DegreeDiameter.UpperBound 10 2 99 :=
  upper_of_residues 9 13 7 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_11_two : DegreeDiameter.UpperBound 11 2 120 :=
  upper_of_residues 10 7 5 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_12_two : DegreeDiameter.UpperBound 12 2 143 :=
  upper_of_residues 11 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_13_two : DegreeDiameter.UpperBound 13 2 168 :=
  upper_of_residues 12 7 5 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_15_two : DegreeDiameter.UpperBound 15 2 224 :=
  upper_of_residues 14 11 7 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_16_two : DegreeDiameter.UpperBound 16 2 255 :=
  upper_of_residues 15 11 5 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_17_two : DegreeDiameter.UpperBound 17 2 288 :=
  upper_of_residues 16 11 7 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_18_two : DegreeDiameter.UpperBound 18 2 323 :=
  upper_of_residues 17 7 5 (by decide) (by decide) (by decide) (by decide) (by decide)

public theorem upper_20_two : DegreeDiameter.UpperBound 20 2 399 :=
  upper_of_residues 19 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)

end LeapsInBounds.Proofs.DegreeDiameterSmallDefect
