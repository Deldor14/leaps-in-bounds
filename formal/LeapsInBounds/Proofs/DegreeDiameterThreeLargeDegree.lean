module

public import LeapsInBounds.Proofs.DegreeDiameterThreeTrace
import LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-!
# Diameter three with defect one in degrees at least thirteen

The two nonprincipal cubic factors are irreducible over the rationals
in this range. Each has degree three and next coefficient one. Trace
and dimension then force the order to be a multiple of three times the
degree plus one, which is incompatible with the proposed order.
-/

namespace LeapsInBounds.Proofs.DegreeDiameterThreeLargeDegree

open Matrix SimpleGraph Finset Polynomial DegreeDiameterThreeTrace

private noncomputable def cubic {R : Type*} [CommRing R] (q t : R) : R[X] :=
  X^3 + X^2 - C (2*q)*X - C q + C t

private lemma monic_cubic {R : Type*} [CommRing R] (q t : R) : (cubic q t).Monic := by
  unfold cubic
  monicity!

private lemma degree_cubic (q t : ℚ) : (cubic q t).natDegree = 3 := by
  unfold cubic
  compute_degree!

private lemma next_cubic (q t : ℚ) : (cubic q t).nextCoeff = 1 := by
  rw [nextCoeff, degree_cubic]
  simp [cubic,coeff_X_pow]

/-- At an integral root `z`, the odd number `2z+1` divides either 9 or −7. -/
private lemma irreducible_cubic {r : ℕ} (hr : 12 ≤ r) {t : ℤ} (sign : t = 1 ∨ t = -1) :
    Irreducible (cubic (r : ℚ) (t : ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [degree_cubic]
  · intro l hl
    have root : aeval l (cubic (r : ℤ) t) = 0 := by
      change (cubic (r : ℚ) (t : ℚ)).eval l = 0 at hl
      simpa [cubic,map_ofNat] using hl
    obtain ⟨z,hz,-⟩ := exists_integer_of_is_root_of_monic (monic_cubic (r : ℤ) t) root
    change l = (z : ℚ) at hz
    rw [hz] at root
    have eq : z^3+z^2-2*(r : ℤ)*z-r+t = 0 := by
      simp [cubic,map_ofNat] at root
      exact_mod_cast root
    let s := 2*z+1
    have dvd : s ∣ 1+8*t := ⟨8*(r : ℤ)-s^2+s+1, by dsimp [s]; linear_combination 8 * eq⟩
    have bound : s.natAbs ≤ 9 := by
      rcases sign with rfl | rfl <;> exact
        (Int.natAbs_le_of_dvd_ne_zero dvd (by decide)).trans (by decide)
    have absle : |s| ≤ 9 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast bound
    obtain ⟨ha,hb⟩ := abs_le.mp absle
    dsimp [s] at ha hb
    have low : -5 ≤ z := by omega
    have high : z ≤ 4 := by omega
    rcases sign with rfl | rfl <;> interval_cases z <;> norm_num at eq <;> omega

private lemma forced_factor {n r : ℕ} [Nonempty (Fin n)]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (order : n = (r+1)*(r^2+r+1)) (reg : ∀ i, G.degree i = r+1)
    (diam : ∀ i j, ∃ w : G.Walk i j, w.length ≤ 3)
    {f : ℚ[X]} (irr : Irreducible f) (dvd : f ∣ (G.adjMatrix ℚ).charpoly) :
    f ∣ (X-C ((r:ℚ)+1)) * (cubic (r:ℚ) 1 * cubic (r:ℚ) (-1)) := by
  classical
  have : Fact (Irreducible f) := ⟨irr⟩
  let K := AdjoinRoot f
  let B := (Nat.castRingHom K).mapMatrix (G.adjMatrix ℕ)
  let l := AdjoinRoot.root f
  have mapped : (G.adjMatrix ℚ).map (algebraMap ℚ K) = B := by
    ext i j
    by_cases edge : G.Adj i j <;> simp [B,RingHom.mapMatrix_apply,adjMatrix_apply,edge]
  have root : B.charpoly.IsRoot l := by
    rw [← mapped, Matrix.charpoly_map, Polynomial.IsRoot,Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_eq_zero.mpr dvd)
  let P : K[X] := (X-(r+1) • 1)*((walkPoly K r)^2-1)
  have ann : aeval B P = 0 := (equations G K order reg diam).2
  have sp := Matrix.mem_spectrum_of_isRoot_charpoly root
  have h := spectrum.subset_polynomial_aeval B P ⟨l,sp,rfl⟩
  rw [ann,spectrum.zero_eq] at h
  change P.eval l = 0 at h
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq]
  have eq : ((X-C ((r:ℚ)+1)) * (cubic (r:ℚ) 1 * cubic (r:ℚ) (-1))).map
      (algebraMap ℚ K) = P := by
    simp [cubic,P,walkPoly,nsmul_eq_mul,map_ofNat]
    ring_nf
    simp
  rw [← eq, Polynomial.eval_map, ← Polynomial.aeval_def] at h
  exact h

/-- Add the contributions of the monic irreducible factors. A cubic has
weight zero, while a principal linear factor has weight `3d+1`. -/
private lemma weight (d : ℚ) (H : ℚ[X]) (hH : H.Monic)
    (test : ∀ f : ℚ[X], f.Monic → Irreducible f → f ∣ H →
      f = X-C d ∨ (f.natDegree = 3 ∧ f.nextCoeff = 1)) :
    ∃ a : ℕ, (H.natDegree : ℚ) - 3*H.nextCoeff = a*(3*d+1) := by
  classical
  by_cases unit : IsUnit H
  · rw [hH.eq_one_of_isUnit unit]
    exact ⟨0,by simp [nextCoeff]⟩
  obtain ⟨f,mon,irr,g,fg⟩ := exists_monic_irreducible_factor H unit
  have mg := Monic.of_mul_monic_left mon (fg ▸ hH)
  have dg : g.natDegree < H.natDegree := by
    rw [fg,natDegree_mul mon.ne_zero mg.ne_zero]
    have := Irreducible.natDegree_pos irr
    omega
  have dv : g ∣ H := fg ▸ dvd_mul_left g f
  obtain ⟨a,ha⟩ := weight d g mg fun p mp ip dp => test p mp ip (dp.trans dv)
  have factor := test f mon irr ⟨g,fg⟩
  rw [fg,natDegree_mul mon.ne_zero mg.ne_zero,mon.nextCoeff_mul mg,Nat.cast_add]
  rcases factor with eq | ⟨degree,coeff⟩
  · rw [eq,natDegree_X_sub_C,nextCoeff_X_sub_C]
    exact ⟨a+1,by push_cast; linarith⟩
  · rw [degree,coeff]
    exact ⟨a,by push_cast; linarith⟩
termination_by H.natDegree

/-- Beyond degree twelve neither shifted cubic admits a rational root. -/
public theorem upper {r : ℕ} (hr : 12 ≤ r) :
    DegreeDiameter.UpperBound (r+1) 3 ((r+1)*(r^2+r+1)-1) := by
  intro n G spec
  classical
  by_contra! h
  have bound := DegreeDiameterThreeIrreducible.upper (d := r+1) (by omega) n G spec
  simp [sum_range_succ] at bound
  have order : n = (r+1)*(r^2+r+1) := by
    have eq : (r+1)*(1+r+r^2) = (r+1)*(r^2+r+1) := by ring
    omega
  have hn : 0 < n := by rw [order]; positivity
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have deg (i : Fin n) : G.degree i ≤ r+1 := by
    refine le_trans (le_of_eq ?_) (spec.1 i)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have conn : G.Connected := ⟨fun u v => (spec.2 u v).choose.reachable⟩
  have diam (u v : Fin n) : G.dist u v ≤ 3 := by
    obtain ⟨w,hw⟩ := spec.2 u v
    exact (dist_le w).trans hw
  have reg := DegreeDiameterDamerell.degree_eq conn deg diam (by
    simp [order,sum_range_succ]; nlinarith)
  let A := G.adjMatrix ℚ
  have test (f : ℚ[X]) (mon : f.Monic) (irr : Irreducible f) (dvd : f ∣ A.charpoly) :
      f = X-C ((r:ℚ)+1) ∨ (f.natDegree = 3 ∧ f.nextCoeff = 1) := by
    have factors := forced_factor G order reg spec.2 irr dvd
    rcases irr.prime.dvd_mul.mp factors with h | h
    · exact Or.inl (eq_of_monic_of_associated mon (monic_X_sub_C _)
        (irr.associated_of_dvd (irreducible_X_sub_C _) h))
    right
    have cubic_eq (t : ℤ) (sg : t = 1 ∨ t = -1) (hd : f ∣ cubic (r:ℚ) (t:ℚ)) :
        f.natDegree = 3 ∧ f.nextCoeff = 1 := by
      rw [eq_of_monic_of_associated mon (monic_cubic _ _)
        (irr.associated_of_dvd (irreducible_cubic hr sg) hd)]
      exact ⟨degree_cubic _ _,next_cubic _ _⟩
    rcases irr.prime.dvd_mul.mp h with h | h
    · exact cubic_eq 1 (Or.inl rfl) (by simpa using h)
    · exact cubic_eq (-1) (Or.inr rfl) (by simpa using h)
  obtain ⟨a,ha⟩ := weight ((r:ℚ)+1) A.charpoly A.charpoly_monic test
  have zero := A.trace_eq_neg_charpoly_nextCoeff
  rw [show A.trace = 0 from G.trace_adjMatrix ℚ] at zero
  have cf : A.charpoly.nextCoeff = 0 := by linarith
  rw [cf,A.charpoly_natDegree_eq_dim,Fintype.card_fin,mul_zero,sub_zero,order] at ha
  have eq : ((r:ℤ)+1)*((r:ℤ)^2+r+1) = (a:ℤ)*(3*((r:ℤ)+1)+1) := by exact_mod_cast ha
  let d : ℤ := r+1
  have dvd : 3*d+1 ∣ 13 := ⟨9*d^2-12*d+13-27*a, by
    dsimp [d]; linear_combination -27 * eq⟩
  have := Int.le_of_dvd (by decide : (0:ℤ)<13) dvd
  dsimp [d] at this
  omega

public theorem upper_sixteen : DegreeDiameter.UpperBound 16 3 3855 := upper (r := 15) (by decide)

end LeapsInBounds.Proofs.DegreeDiameterThreeLargeDegree
