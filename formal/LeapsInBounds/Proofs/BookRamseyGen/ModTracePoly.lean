module

public import LeapsInBounds.Proofs.BookRamseyGen.ModTraceCycle
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Tactic

/-!
# Book Ramsey cells: polynomial certificates checked by the kernel

Integer polynomials are lists of coefficients in ascending order (`toPoly`). The list operations `addL`, `smulL`,
`mulL`, `prodL` compute sums and products.

* `checkT fs N` checks, for `1 ≤ g ≤ N`, that `T_g - 2` is the product of `f_1`, of `f_2` if `2 ∣ g`, and of
  `f_d ^ 2` for the divisors `d ≥ 3` of `g`, where `fs = [f_1, f_2, …]`. Then `T_g - 2` divides the product of
  `cycFull fs` (`checkT_spec`).
* `certCheck p r e g` checks that the list `g` is monic and that `g` divides `(X ^ p ^ r + X) ^ e` modulo `p`
  (`certCheck_spec`). The powers are computed on lists of natural numbers modulo `p` and modulo `g`; the proof
  reads them in the quotient ring `AdjoinRoot`.
* `homL e κ f` is the list of `g(X) = ∑ a_j (-e)^(m-j) (X^2 - κ)^j` for `f = ∑ a_j Y^j` of degree `m`.
* `splitCheck p as g` checks that `g` is monic, that `g = ∏ (X ^ 2 - a)` modulo the odd number `p`, and that
  every `a` is a non-residue. Then `g` divides `(X ^ p + X) ^ m` modulo `p` (`splitCheck_spec`). This check is
  much cheaper for the kernel than `certCheck`.
* `checkCerts B q e κ fs certs` checks one certificate `(p, r, k, as)` for every `f` in `fs`: `p` is an odd prime,
  `p = q` or `B < p ^ 2`, and `splitCheck p as` (or `certCheck p r k` if `as` is empty) holds for `homL e κ f`
  (`checkCerts_spec`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen.ModTrace
open Polynomial

/-! ## Integer polynomials as lists -/

/-- The polynomial with the given coefficients, in ascending order. -/
noncomputable def toPoly : List ℤ → ℤ[X]
  | [] => 0
  | c :: l => C c + X * toPoly l

/-- Sum of two coefficient lists. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: addL a b

/-- Multiple of a coefficient list. -/
def smulL (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: a => (c * x) :: smulL c a

/-- Product of two coefficient lists. -/
def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: a, b => addL (smulL x b) (0 :: mulL a b)

/-- Product of a list of coefficient lists. -/
def prodL : List (List ℤ) → List ℤ
  | [] => [1]
  | a :: l => mulL a (prodL l)

/-- All coefficients are zero. -/
def isZeroL : List ℤ → Bool
  | [] => true
  | x :: a => x == 0 && isZeroL a

/-- The last coefficient is `1`. -/
def isMonicL (a : List ℤ) : Bool := a.getLast? == some 1

theorem toPoly_addL (a b : List ℤ) : toPoly (addL a b) = toPoly a + toPoly b := by
  induction a generalizing b with
  | nil => simp [addL, toPoly]
  | cons x a ih =>
    cases b with
    | nil => simp [addL, toPoly]
    | cons y b =>
      simp only [addL, toPoly, ih, C_add]
      ring

theorem toPoly_smulL (c : ℤ) (a : List ℤ) : toPoly (smulL c a) = C c * toPoly a := by
  induction a with
  | nil => simp [smulL, toPoly]
  | cons x a ih =>
    simp only [smulL, toPoly, ih, C_mul]
    ring

theorem toPoly_mulL (a b : List ℤ) : toPoly (mulL a b) = toPoly a * toPoly b := by
  induction a with
  | nil => simp [mulL, toPoly]
  | cons x a ih =>
    simp only [mulL, toPoly_addL, toPoly_smulL, toPoly, ih, C_0]
    ring

theorem toPoly_prodL (l : List (List ℤ)) : toPoly (prodL l) = (l.map toPoly).prod := by
  induction l with
  | nil => simp [prodL, toPoly]
  | cons a l ih => simp [prodL, toPoly_mulL, ih]

theorem toPoly_eq_zero {a : List ℤ} (h : isZeroL a = true) : toPoly a = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [isZeroL, Bool.and_eq_true, beq_iff_eq] at h
    simp [toPoly, h.1, ih h.2]

theorem toPoly_append (a b : List ℤ) : toPoly (a ++ b) = toPoly a + X ^ a.length * toPoly b := by
  induction a with
  | nil => simp [toPoly]
  | cons x a ih =>
    simp only [List.cons_append, toPoly, ih, List.length_cons, pow_succ]
    ring

theorem coeff_toPoly_eq_zero (l : List ℤ) : ∀ k, l.length ≤ k → (toPoly l).coeff k = 0 := by
  induction l with
  | nil => intro k _; simp [toPoly]
  | cons x a ih =>
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
    simp only [toPoly, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
    exact ih j (by simpa using hk)

theorem monic_toPoly {a : List ℤ} (h : isMonicL a = true) : (toPoly a).Monic := by
  have h1 : a.getLast? = some 1 := by simpa [isMonicL] using h
  have h2 : a.dropLast ++ [1] = a := List.dropLast_append_getLast? 1 (by simp [h1])
  rw [← h2, toPoly_append]
  have h3 : toPoly [1] = 1 := by simp [toPoly]
  rw [h3, mul_one, add_comm]
  exact monic_X_pow_add ((degree_lt_iff_coeff_zero _ _).mpr (coeff_toPoly_eq_zero _))

/-! ## The cycle identities -/

/-- The list of `T_k`. -/
def tl : ℕ → List ℤ
  | 0 => [2]
  | 1 => [0, 1]
  | (k + 2) => addL (0 :: tl (k + 1)) (smulL (-1) (tl k))

theorem toPoly_tl (k : ℕ) : toPoly (tl k) = tpoly k ∧ toPoly (tl (k + 1)) = tpoly (k + 1) := by
  induction k with
  | zero => simp [tl, toPoly, tpoly]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e1 : tl (k + 1 + 1) = addL (0 :: tl (k + 1)) (smulL (-1) (tl k)) := rfl
    have e2 : tpoly (k + 1 + 1) = X * tpoly (k + 1) - tpoly k := rfl
    rw [e1, e2, toPoly_addL, toPoly_smulL, toPoly, ih.1, ih.2]
    simp
    ring

/-- The factors with their indices: `f_1`, `f_2` once, every later `f_d` twice. -/
def cycAll (fs : List (List ℤ)) : List (ℕ × List ℤ) :=
  (fs.zipIdx 1).flatMap (fun x => if x.2 ≤ 2 then [(x.2, x.1)] else [(x.2, x.1), (x.2, x.1)])

/-- All factors. -/
def cycFull (fs : List (List ℤ)) : List (List ℤ) := (cycAll fs).map (·.2)

/-- The factors whose index divides `g`. -/
def cycSel (fs : List (List ℤ)) (g : ℕ) : List (List ℤ) :=
  ((cycAll fs).filter (fun x => g % x.1 == 0)).map (·.2)

/-- `T_g - 2` is the product of the selected factors, for `1 ≤ g ≤ N`. -/
def checkT (fs : List (List ℤ)) (N : ℕ) : Bool :=
  (List.range N).all (fun i =>
    isZeroL (addL (addL (tl (i + 1)) [-2]) (smulL (-1) (prodL (cycSel fs (i + 1))))))

theorem checkT_spec {fs : List (List ℤ)} {N : ℕ} (h : checkT fs N = true) (g : ℕ) (hg1 : 1 ≤ g)
    (hgN : g ≤ N) : (tpoly g - C 2) ∣ ((cycFull fs).map toPoly).prod := by
  obtain ⟨i, rfl⟩ : ∃ i, g = i + 1 := ⟨g - 1, by omega⟩
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  have h2 := toPoly_eq_zero h1
  rw [toPoly_addL, toPoly_addL, toPoly_smulL, toPoly_prodL, (toPoly_tl i).2] at h2
  have h3 : tpoly (i + 1) - C 2 = ((cycSel fs (i + 1)).map toPoly).prod := by
    have h4 : toPoly [-2] = -C 2 := by simp [toPoly]
    rw [h4] at h2
    have h5 : (C (-1) : ℤ[X]) = -1 := by simp
    rw [h5] at h2
    linear_combination h2
  rw [h3]
  apply List.Sublist.prod_dvd_prod
  exact ((List.filter_sublist (l := cycAll fs)).map _).map _

/-! ## Lists modulo a prime -/

/-- The polynomial over `ZMod p` with the given coefficients, in ascending order. -/
noncomputable def toPolyP (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | c :: l => C (c : ZMod p) + X * toPolyP p l

/-- Sum modulo `p`. -/
def addP (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => ((x + y) % p) :: addP p a b

/-- Multiple modulo `p`. -/
def smulP (p c : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: a => (c * x % p) :: smulP p c a

/-- Product modulo `p`. -/
def mulP (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: a, b => addP p (smulP p x b) (0 :: mulP p a b)

/-- All coefficients are zero modulo `p`. -/
def isZeroP (p : ℕ) : List ℕ → Bool
  | [] => true
  | x :: a => x % p == 0 && isZeroP p a

theorem toPolyP_addP (p : ℕ) (a b : List ℕ) : toPolyP p (addP p a b) = toPolyP p a + toPolyP p b := by
  induction a generalizing b with
  | nil => simp [addP, toPolyP]
  | cons x a ih =>
    cases b with
    | nil => simp [addP, toPolyP]
    | cons y b =>
      simp only [addP, toPolyP, ih, ZMod.natCast_mod, Nat.cast_add, C_add]
      ring

theorem toPolyP_smulP (p c : ℕ) (a : List ℕ) : toPolyP p (smulP p c a) = C (c : ZMod p) * toPolyP p a := by
  induction a with
  | nil => simp [smulP, toPolyP]
  | cons x a ih =>
    simp only [smulP, toPolyP, ih, ZMod.natCast_mod, Nat.cast_mul, C_mul]
    ring

theorem toPolyP_mulP (p : ℕ) (a b : List ℕ) : toPolyP p (mulP p a b) = toPolyP p a * toPolyP p b := by
  induction a with
  | nil => simp [mulP, toPolyP]
  | cons x a ih =>
    simp only [mulP, toPolyP_addP, toPolyP_smulP, toPolyP, ih, Nat.cast_zero, C_0]
    ring

theorem toPolyP_eq_zero {p : ℕ} {a : List ℕ} (h : isZeroP p a = true) : toPolyP p a = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [isZeroP, Bool.and_eq_true, beq_iff_eq] at h
    have h1 : (x : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x p).mpr (Nat.dvd_of_mod_eq_zero h.1)
    simp [toPolyP, h1, ih h.2]

theorem toPolyP_take_drop (p k : ℕ) (a : List ℕ) :
    toPolyP p a = toPolyP p (a.take k) + X ^ k * toPolyP p (a.drop k) := by
  induction k generalizing a with
  | zero => simp [toPolyP]
  | succ k ih =>
    cases a with
    | nil => simp [toPolyP]
    | cons x a =>
      simp only [List.take_succ_cons, List.drop_succ_cons, toPolyP]
      rw [ih a]
      ring

/-! ## Arithmetic modulo `p` and modulo a monic polynomial

The modulus is `X ^ n - ng`, where `ng` is a list of length `n`. -/

/-- The modulus `X ^ n - ng`. -/
noncomputable def modG (p : ℕ) (ng : List ℕ) : (ZMod p)[X] := X ^ ng.length - toPolyP p ng

/-- The class of a list in the quotient ring. -/
noncomputable def val (p : ℕ) (ng : List ℕ) (a : List ℕ) : AdjoinRoot (modG p ng) :=
  AdjoinRoot.mk (modG p ng) (toPolyP p a)

/-- Multiplication by `X`, reduced. -/
def timesX (p : ℕ) (ng a : List ℕ) : List ℕ :=
  addP p (0 :: a.take (ng.length - 1)) (mulP p (a.drop (ng.length - 1)) ng)

/-- Product, reduced. -/
def mulmod (p : ℕ) (ng : List ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: a, b => addP p (smulP p x b) (timesX p ng (mulmod p ng a b))

/-- Power, reduced. The first number is fuel. -/
def powmod (p : ℕ) (ng a : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [1]
  | f + 1, k =>
    if k = 0 then [1] else
      let h := powmod p ng a f (k / 2)
      let s := mulmod p ng h h
      if k % 2 = 1 then mulmod p ng s a else s

/-- `X ^ p ^ r`, reduced. -/
def frob (p : ℕ) (ng : List ℕ) : ℕ → List ℕ
  | 0 => [0, 1]
  | r + 1 => powmod p ng (frob p ng r) p p

section Quotient

variable (p : ℕ) (ng : List ℕ)

theorem val_ng : val p ng ng = AdjoinRoot.root (modG p ng) ^ ng.length := by
  have h := AdjoinRoot.mk_self (f := modG p ng)
  rw [modG, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] at h
  exact h.symm

theorem val_timesX (hn : 0 < ng.length) (a : List ℕ) :
    val p ng (timesX p ng a) = AdjoinRoot.root (modG p ng) * val p ng a := by
  have h1 := toPolyP_take_drop p (ng.length - 1) a
  have h2 : val p ng a = val p ng (a.take (ng.length - 1)) +
      AdjoinRoot.root (modG p ng) ^ (ng.length - 1) * val p ng (a.drop (ng.length - 1)) := by
    unfold val
    rw [h1, map_add, map_mul, map_pow, AdjoinRoot.mk_X]
  have h3 : val p ng (timesX p ng a) = AdjoinRoot.root (modG p ng) * val p ng (a.take (ng.length - 1)) +
      val p ng (a.drop (ng.length - 1)) * val p ng ng := by
    unfold val timesX
    rw [toPolyP_addP, toPolyP_mulP, toPolyP, map_add, map_add, map_mul, map_mul, AdjoinRoot.mk_X]
    simp
  have h4 : AdjoinRoot.root (modG p ng) ^ ng.length =
      AdjoinRoot.root (modG p ng) * AdjoinRoot.root (modG p ng) ^ (ng.length - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h3, h2, val_ng, h4]
  ring

theorem val_mulmod (hn : 0 < ng.length) (a b : List ℕ) :
    val p ng (mulmod p ng a b) = val p ng a * val p ng b := by
  induction a with
  | nil => simp [mulmod, val, toPolyP]
  | cons x a ih =>
    have h1 : val p ng (mulmod p ng (x :: a) b) =
        AdjoinRoot.mk (modG p ng) (C (x : ZMod p)) * val p ng b +
          val p ng (timesX p ng (mulmod p ng a b)) := by
      unfold val
      rw [mulmod, toPolyP_addP, toPolyP_smulP, map_add, map_mul]
    have h2 : val p ng (x :: a) =
        AdjoinRoot.mk (modG p ng) (C (x : ZMod p)) + AdjoinRoot.root (modG p ng) * val p ng a := by
      unfold val
      rw [toPolyP, map_add, map_mul, AdjoinRoot.mk_X]
    rw [h1, h2, val_timesX p ng hn, ih]
    ring

theorem val_one : val p ng [1] = 1 := by
  simp [val, toPolyP]

theorem val_powmod (hn : 0 < ng.length) (a : List ℕ) (f k : ℕ) (hk : k ≤ f) :
    val p ng (powmod p ng a f k) = val p ng a ^ k := by
  induction f generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [powmod, val_one]
  | succ f ih =>
    by_cases h0 : k = 0
    · subst h0
      simp [powmod, val_one]
    · have hih := ih (k / 2) (by omega)
      have hk2 := Nat.div_add_mod k 2
      by_cases h1 : k % 2 = 1
      · have : powmod p ng a (f + 1) k =
            mulmod p ng (mulmod p ng (powmod p ng a f (k / 2)) (powmod p ng a f (k / 2))) a := by
          simp [powmod, h0, h1]
        rw [this, val_mulmod p ng hn, val_mulmod p ng hn, hih, ← pow_add, ← pow_succ]
        congr 1
        omega
      · have : powmod p ng a (f + 1) k =
            mulmod p ng (powmod p ng a f (k / 2)) (powmod p ng a f (k / 2)) := by
          simp [powmod, h0, h1]
        rw [this, val_mulmod p ng hn, hih, ← pow_add]
        congr 1
        omega

theorem val_frob (hn : 0 < ng.length) (r : ℕ) :
    val p ng (frob p ng r) = AdjoinRoot.root (modG p ng) ^ p ^ r := by
  induction r with
  | zero => simp [frob, val, toPolyP]
  | succ r ih => rw [frob, val_powmod p ng hn _ p p le_rfl, ih, ← pow_mul, pow_succ]

end Quotient

/-! ## The certificate check -/

/-- The negated lower coefficients of `g`, modulo `p`. -/
def negLow (p : ℕ) (g : List ℤ) : List ℕ := g.dropLast.map (fun c => ((-c) % (p : ℤ)).toNat)

/-- `g` is monic of degree at least `1` and divides `(X ^ p ^ r + X) ^ e` modulo `p`. -/
def certCheck (p r e : ℕ) (g : List ℤ) : Bool :=
  isMonicL g && decide (2 ≤ g.length) &&
    isZeroP p (powmod p (negLow p g) (addP p (frob p (negLow p g) r) [0, 1]) e e)

theorem natCast_toNat_emod {p : ℕ} (hp : p ≠ 0) (c : ℤ) :
    (((c % (p : ℤ)).toNat : ℕ) : ZMod p) = (c : ZMod p) := by
  have h : 0 ≤ c % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h, ZMod.intCast_mod]

theorem toPolyP_negMap {p : ℕ} (hp : p ≠ 0) (l : List ℤ) :
    toPolyP p (l.map (fun c => ((-c) % (p : ℤ)).toNat)) = -(toPoly l).map (Int.castRingHom (ZMod p)) := by
  induction l with
  | nil => simp [toPolyP, toPoly]
  | cons c l ih =>
    simp only [List.map_cons, toPolyP, ih, toPoly, natCast_toNat_emod hp, Polynomial.map_add,
      Polynomial.map_mul, map_C, map_X]
    simp
    ring

theorem certCheck_spec {p r e : ℕ} (hp : p ≠ 0) {g : List ℤ} (h : certCheck p r e g = true) :
    (toPoly g).Monic ∧ (toPoly g).map (Int.castRingHom (ZMod p)) ∣ (X ^ p ^ r + X) ^ e := by
  simp only [certCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm, hlen⟩, hz⟩ := h
  refine ⟨monic_toPoly hm, ?_⟩
  have h1 : g.getLast? = some 1 := by simpa [isMonicL] using hm
  have h2 : g.dropLast ++ [1] = g := List.dropLast_append_getLast? 1 (by simp [h1])
  have hn : 0 < (negLow p g).length := by
    simp only [negLow, List.length_map, List.length_dropLast]
    omega
  have hG : (toPoly g).map (Int.castRingHom (ZMod p)) = modG p (negLow p g) := by
    have h3 : toPoly [1] = 1 := by simp [toPoly]
    rw [modG, negLow, toPolyP_negMap hp, List.length_map]
    conv_lhs => rw [← h2, toPoly_append, h3]
    simp
    ring
  rw [hG, ← AdjoinRoot.mk_eq_zero]
  have h4 := toPolyP_eq_zero hz
  have h5 : val p (negLow p g) (powmod p (negLow p g) (addP p (frob p (negLow p g) r) [0, 1]) e e) = 0 := by
    unfold val
    rw [h4, map_zero]
  rw [val_powmod p _ hn _ e e le_rfl] at h5
  have h6 : val p (negLow p g) (addP p (frob p (negLow p g) r) [0, 1]) =
      AdjoinRoot.mk (modG p (negLow p g)) (X ^ p ^ r + X) := by
    have h7 : val p (negLow p g) (addP p (frob p (negLow p g) r) [0, 1]) =
        val p (negLow p g) (frob p (negLow p g) r) + val p (negLow p g) [0, 1] := by
      unfold val
      rw [toPolyP_addP, map_add]
    have h8 : val p (negLow p g) [0, 1] = AdjoinRoot.root _ := by
      simp [val, toPolyP]
    rw [h7, val_frob p _ hn, h8, map_add, map_pow, AdjoinRoot.mk_X]
  rw [h6, ← map_pow] at h5
  exact h5

/-! ## The factors for the matrix `C` and their certificates -/

/-- The list of `g(X) = ∑ a_j (-e)^(m-j) (X^2 - κ)^j` for `f = ∑ a_j Y^j`, `m = f.length - 1`. -/
def homL (e κ : ℤ) : List ℤ → List ℤ
  | [] => []
  | [c] => [c]
  | c :: d :: f => addL [c * (-e) ^ (f.length + 1)] (mulL [-κ, 0, 1] (homL e κ (d :: f)))

theorem toPoly_homL_cons (e κ c : ℤ) (f : List ℤ) :
    toPoly (homL e κ (c :: f)) = C (c * (-e) ^ f.length) + (X ^ 2 - C κ) * toPoly (homL e κ f) := by
  cases f with
  | nil => simp [homL, toPoly]
  | cons d f =>
    simp only [homL, toPoly_addL, toPoly_mulL, toPoly, C_neg, C_0, C_1, List.length_cons]
    ring

/-- A primality test by trial division. -/
def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (2 ^ (p.log2 / 2 + 1))).all (fun d => decide (d < 2) || p % d != 0)

theorem prime_of_isPrimeB {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm2 hm hd => ?_⟩
  have h1 : m * m ≤ p := Nat.le_sqrt.mp hm
  have h2 : p < 2 ^ (p.log2 + 1) := Nat.lt_log2_self
  have h3 : m < 2 ^ (p.log2 / 2 + 1) := by
    by_contra hcon
    push Not at hcon
    have h4 : 2 ^ (p.log2 / 2 + 1) * 2 ^ (p.log2 / 2 + 1) ≤ m * m := Nat.mul_le_mul hcon hcon
    rw [← pow_add] at h4
    have h5 : 2 ^ (p.log2 + 1) ≤ 2 ^ (p.log2 / 2 + 1 + (p.log2 / 2 + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases h.2 m h3 with h6 | h6
  · omega
  · exact h6 (Nat.mod_eq_zero_of_dvd hd)

/-! ## Certificates with a completely split prime

If `g = ∏ (X ^ 2 - a_i)` modulo an odd prime `p` and every `a_i` is a non-residue (`a_i ^ ((p - 1) / 2) = -1`),
then `X ^ p = -X` modulo every factor, so `g` divides `(X ^ p + X) ^ m` modulo `p`. -/

/-- Power of a natural number modulo `p`. The first number is fuel. -/
def powN (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, k =>
    if k = 0 then 1 else
      if k % 2 = 1 then (powN p a f (k / 2)) ^ 2 % p * a % p else (powN p a f (k / 2)) ^ 2 % p

theorem powN_spec (p a f k : ℕ) (hk : k ≤ f) : ((powN p a f k : ℕ) : ZMod p) = (a : ZMod p) ^ k := by
  induction f generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [powN]
  | succ f ih =>
    by_cases h0 : k = 0
    · subst h0
      simp [powN]
    · have hih := ih (k / 2) (by omega)
      have hk2 := Nat.div_add_mod k 2
      by_cases h1 : k % 2 = 1
      · have : powN p a (f + 1) k = (powN p a f (k / 2)) ^ 2 % p * a % p := by simp [powN, h0, h1]
        rw [this, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, hih, ← pow_mul, ← pow_succ]
        congr 1
        omega
      · have : powN p a (f + 1) k = (powN p a f (k / 2)) ^ 2 % p := by simp [powN, h0, h1]
        rw [this, ZMod.natCast_mod, Nat.cast_pow, hih, ← pow_mul]
        congr 1
        omega

/-- The coefficients of `g` modulo `p`. -/
def redL (p : ℕ) (g : List ℤ) : List ℕ := g.map (fun c => (c % (p : ℤ)).toNat)

/-- The product of the polynomials `X ^ 2 - a` modulo `p`. -/
def quadsP (p : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | a :: as => mulP p [(p - a % p) % p, 0, 1] (quadsP p as)

/-- `g` is monic and equals `∏ (X ^ 2 - a)` modulo the odd number `p`, with `a ^ ((p - 1) / 2) = -1` for all `a`. -/
def splitCheck (p : ℕ) (as : List ℕ) (g : List ℤ) : Bool :=
  isMonicL g && decide (p % 2 = 1) &&
    as.all (fun a => powN p a ((p - 1) / 2) ((p - 1) / 2) == p - 1) &&
    isZeroP p (addP p (redL p g) (smulP p (p - 1) (quadsP p as)))

theorem toPolyP_redL {p : ℕ} (hp : p ≠ 0) (l : List ℤ) :
    toPolyP p (redL p l) = (toPoly l).map (Int.castRingHom (ZMod p)) := by
  induction l with
  | nil => simp [redL, toPolyP, toPoly]
  | cons c l ih =>
    rw [redL] at ih
    simp only [redL, List.map_cons, toPolyP, ih, toPoly, natCast_toNat_emod hp, Polynomial.map_add,
      Polynomial.map_mul, map_C, map_X]
    simp

theorem natCast_pred (p : ℕ) [NeZero p] : ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)), ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem toPolyP_quadsP (p : ℕ) [NeZero p] (as : List ℕ) :
    toPolyP p (quadsP p as) = (as.map (fun a : ℕ => (X ^ 2 - C (a : ZMod p) : (ZMod p)[X]))).prod := by
  induction as with
  | nil => simp [quadsP, toPolyP]
  | cons a as ih =>
    have h1 : (((p - a % p) % p : ℕ) : ZMod p) = -(a : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))).le,
        ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
    simp only [quadsP, toPolyP_mulP, toPolyP, ih, h1, List.map_cons, List.prod_cons, Nat.cast_zero,
      Nat.cast_one, C_neg, C_0, C_1]
    ring

/-- `X ^ 2 - a` divides `X ^ p + X` when `a` is a non-residue modulo the odd number `p`. -/
theorem quad_dvd {p : ℕ} (hodd : p % 2 = 1) {a : ZMod p} (ha : a ^ ((p - 1) / 2) = -1) :
    (X ^ 2 - C a : (ZMod p)[X]) ∣ X ^ p + X := by
  have hp : p = 2 * ((p - 1) / 2) + 1 := by omega
  have h1 := sub_dvd_pow_sub_pow ((X : (ZMod p)[X]) ^ 2) (C a) ((p - 1) / 2)
  have e1 : (X : (ZMod p)[X]) ^ p = X ^ (2 * ((p - 1) / 2) + 1) :=
    congrArg (fun n => (X : (ZMod p)[X]) ^ n) hp
  have h2 : (X : (ZMod p)[X]) ^ p + X = X * ((X ^ 2) ^ ((p - 1) / 2) - C a ^ ((p - 1) / 2)) := by
    rw [e1, ← C_pow, ha, C_neg, C_1, ← pow_mul]
    ring
  rw [h2]
  exact h1.mul_left _

theorem splitCheck_spec {p : ℕ} [NeZero p] {as : List ℕ} {g : List ℤ} (h : splitCheck p as g = true) :
    (toPoly g).Monic ∧ (toPoly g).map (Int.castRingHom (ZMod p)) ∣ (X ^ p ^ 1 + X) ^ as.length := by
  simp only [splitCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hm, hodd⟩, hres⟩, hz⟩ := h
  refine ⟨monic_toPoly hm, ?_⟩
  have h1 := toPolyP_eq_zero hz
  rw [toPolyP_addP, toPolyP_smulP, toPolyP_redL (NeZero.ne p), natCast_pred, toPolyP_quadsP] at h1
  have h2 : (toPoly g).map (Int.castRingHom (ZMod p)) = (as.map (fun a : ℕ => (X ^ 2 - C (a : ZMod p) : (ZMod p)[X]))).prod := by
    have h3 : (C (-1 : ZMod p) : (ZMod p)[X]) = -1 := by simp
    rw [h3] at h1
    linear_combination h1
  rw [h2, pow_one]
  have hall : ∀ a ∈ as, (X ^ 2 - C (a : ZMod p) : (ZMod p)[X]) ∣ X ^ p + X := by
    intro a ha
    apply quad_dvd hodd
    rw [← powN_spec p a _ _ le_rfl, hres a ha, natCast_pred]
  clear h1 h2 hres hz hm
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ' (X ^ p + X)]
    exact mul_dvd_mul (hall a List.mem_cons_self) (ih (fun b hb => hall b (List.mem_cons_of_mem _ hb)))

/-! ## One certificate for every factor -/

/-- The property certified for one factor `g`: it is monic and divides `(X ^ p ^ r + X) ^ k` modulo an odd prime
`p`, where `p = q` or `B < p ^ 2`. -/
def GoodCert (B : ℤ) (q : ℕ) (g : ℤ[X]) : Prop :=
  g.Monic ∧ ∃ p r k : ℕ, p.Prime ∧ p ≠ 2 ∧ (p = q ∨ B < (p : ℤ) ^ 2) ∧
    g.map (Int.castRingHom (ZMod p)) ∣ (X ^ p ^ r + X) ^ k

/-- One certificate `(p, r, k, as)` for every `f`: `splitCheck p as` if `as` is not empty, else
`certCheck p r k`, applied to `homL e κ f`. -/
def checkCerts (B : ℤ) (q : ℕ) (e κ : ℤ) : List (List ℤ) → List (ℕ × ℕ × ℕ × List ℕ) → Bool
  | [], [] => true
  | f :: fs, c :: cs =>
    isPrimeB c.1 && c.1 != 2 && (c.1 == q || decide (B < (c.1 : ℤ) ^ 2)) &&
      (if c.2.2.2.isEmpty then certCheck c.1 c.2.1 c.2.2.1 (homL e κ f)
        else splitCheck c.1 c.2.2.2 (homL e κ f)) &&
      checkCerts B q e κ fs cs
  | _, _ => false

theorem checkCerts_spec {B : ℤ} {q : ℕ} {e κ : ℤ} {fs : List (List ℤ)} {certs : List (ℕ × ℕ × ℕ × List ℕ)}
    (h : checkCerts B q e κ fs certs = true) : ∀ f ∈ fs, GoodCert B q (toPoly (homL e κ f)) := by
  induction fs generalizing certs with
  | nil => simp
  | cons f fs ih =>
    cases certs with
    | nil => simp [checkCerts] at h
    | cons c cs =>
      simp only [checkCerts, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
        decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      intro f' hf'
      rcases List.mem_cons.mp hf' with rfl | hf'
      · have hpr := prime_of_isPrimeB h1
        have : NeZero c.1 := ⟨hpr.ne_zero⟩
        split_ifs at h4
        · obtain ⟨hm, hd⟩ := certCheck_spec hpr.ne_zero h4
          exact ⟨hm, c.1, c.2.1, c.2.2.1, hpr, h2, h3, hd⟩
        · obtain ⟨hm, hd⟩ := splitCheck_spec h4
          exact ⟨hm, c.1, 1, c.2.2.2.length, hpr, h2, h3, hd⟩
      · exact ih h5 f' hf'

theorem mem_of_mem_cycFull {fs : List (List ℤ)} {f : List ℤ} (h : f ∈ cycFull fs) : f ∈ fs := by
  simp only [cycFull, cycAll, List.mem_map, List.mem_flatMap] at h
  obtain ⟨x, ⟨y, hy, hx⟩, rfl⟩ := h
  have hy1 : y.1 ∈ fs := by
    have := List.mem_map_of_mem (f := Prod.fst) hy
    simpa using this
  split_ifs at hx <;> simp at hx <;> rcases hx with rfl | rfl <;> exact hy1

end LeapsInBounds.Proofs.BookRamseyGen.ModTrace
