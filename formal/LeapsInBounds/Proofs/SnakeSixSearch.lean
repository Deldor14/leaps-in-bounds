module

public import LeapsInBounds.Statements.SnakeInTheBox
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.IntervalCases

/-!
Kernel-checked bitmask search engine with canonical coordinate ordering and
incremental bipartite parity pruning for exact upper bounds in the 6-cube `Q_6`.
-/

namespace LeapsInBounds.Proofs.SnakeSixSearch

open SnakeInTheBox

/-- Bitmask of vertex `u` and its 6 hypercube neighbors in `Q_6`. -/
@[expose] public def forb6 (u : Nat) : Nat :=
  (1 <<< u) ||| (1 <<< (u ^^^ 1)) ||| (1 <<< (u ^^^ 2)) ||| (1 <<< (u ^^^ 4)) |||
  (1 <<< (u ^^^ 8)) ||| (1 <<< (u ^^^ 16)) ||| (1 <<< (u ^^^ 32))

/-- Parity of a 6-bit vertex: `true` iff popcount is odd. -/
@[expose] public def isOddV (u : Nat) : Bool :=
  (0x6996966996696996 : Nat).testBit u

@[expose] public def bit0 (b v : Nat) : Nat :=
  if b.testBit v then 0 else 1

/-- Number of unblocked neighbors of `u` in `Q_6`. -/
@[expose] public def cntNewNbrs (b u : Nat) : Nat :=
  bit0 b (u ^^^ 1) + bit0 b (u ^^^ 2) + bit0 b (u ^^^ 4) +
  bit0 b (u ^^^ 8) + bit0 b (u ^^^ 16) + bit0 b (u ^^^ 32)

/-- Number of unblocked vertices in `Q_6` with parity `p`. -/
@[expose] public def parityCnt (p : Bool) (b : Nat) : Nat :=
  ((List.range 64).filter fun v => !b.testBit v && isOddV v == p).length

/-- Prune check at a single node: insufficient vertices of either parity or no unblocked neighbor. -/
@[expose] public def isPruned (rem u : Nat) (isOdd : Bool) (blocked remE remO : Nat) : Bool :=
  let needOpp := (rem + 1) / 2
  let needSame := rem / 2
  if isOdd then
    Nat.blt remE needOpp || Nat.blt remO needSame || Nat.beq (cntNewNbrs blocked u) 0
  else
    Nat.blt remO needOpp || Nat.blt remE needSame || Nat.beq (cntNewNbrs blocked u) 0

/-- Check whether all unblocked children (for `k ≤ min nu 5`) are immediately pruned. -/
@[expose] public def allChildrenPruned (rem u : Nat) (isOdd : Bool) (blocked remE remO nu : Nat) : Bool :=
  let drop := cntNewNbrs blocked u
  let remE' := if isOdd then remE - drop else remE
  let remO' := if isOdd then remO else remO - drop
  let nb := blocked ||| forb6 u
  let chk (k : Nat) : Bool :=
    let v := u ^^^ (1 <<< k)
    if blocked.testBit v then true
    else isPruned rem v (!isOdd) nb remE' remO'
  chk 0 && chk 1 && chk 2 &&
  (Nat.blt nu 3 || chk 3) &&
  (Nat.blt nu 4 || chk 4) &&
  (Nat.blt nu 5 || chk 5)

/-- Helper step for `checkFlat` (kept top-level so proofs do not unfold nested lambdas). -/
@[expose] public def stepChild (go : Nat → Nat → List Nat → Option (List Nat))
    (u blocked nu k : Nat) (st : Option (List Nat)) : Option (List Nat) :=
  match st with
  | none => none
  | some r =>
    let v := u ^^^ (1 <<< k)
    if blocked.testBit v then some r
    else go v (if Nat.beq k nu then nu + 1 else nu) r

/-- Flat preorder certificate checker for non-existence of a `rem`-step induced extension.
Tokens:
- `0`: leaf (pruned by parity or dead-end)
- `2`: pre-leaf (all unblocked children are immediately pruned)
- `packed ≥ 3`: branch with `remO' = packed &&& 31`, `remE' = (packed >>> 5) &&& 31`,
  `nb = packed >>> 10`. -/
@[expose] public def checkFlat : Nat → Nat → Bool → Nat → Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _, _, _, _, _, _ => none
  | rem + 1, u, isOdd, blocked, remE, remO, _nu, 0 :: rest =>
    if isPruned (rem + 1) u isOdd blocked remE remO then some rest else none
  | rem + 1, u, isOdd, blocked, remE, remO, nu, 2 :: rest =>
    match rem with
    | 0 => none
    | rem' + 1 =>
      if allChildrenPruned (rem' + 1) u isOdd blocked remE remO nu then some rest else none
  | rem + 1, u, isOdd, blocked, remE, remO, nu, packed :: rest =>
    let remO' := packed &&& 31
    let remE' := (packed >>> 5) &&& 31
    let nb := packed >>> 10
    if !Nat.beq nb (blocked ||| forb6 u) then none
    else
      let drop := cntNewNbrs blocked u
      let okCounts :=
        if isOdd then Nat.beq remE' (remE - drop) && Nat.beq remO' remO
        else Nat.beq remE' remE && Nat.beq remO' (remO - drop)
      if !okCounts then none
      else
        let go (v nu' : Nat) (r : List Nat) := checkFlat rem v (!isOdd) nb remE' remO' nu' r
        let r0 := stepChild go u blocked nu 0 (some rest)
        let r1 := stepChild go u blocked nu 1 r0
        let r2 := stepChild go u blocked nu 2 r1
        let r3 := if Nat.blt nu 3 then r2 else stepChild go u blocked nu 3 r2
        let r4 := if Nat.blt nu 4 then r3 else stepChild go u blocked nu 4 r3
        if Nat.blt nu 5 then r4 else stepChild go u blocked nu 5 r4
  | _, _, _, _, _, _, _, _ => none

/-! ### Bitmask and parity lemmas -/

private lemma testBit_one_of_ne_zero {n : Nat} (hn : n ≠ 0) : Nat.testBit 1 n = false := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k =>
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 1 < 2 ^ (k + 1) := by
      have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 2
      omega
    rw [Nat.div_eq_of_lt hpow]; rfl

private lemma testBit_shiftLeft_one_eq_false {a b : Nat} (hne : b ≠ a) :
    (1 <<< a).testBit b = false := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : a ≤ b
  · simp [hle, testBit_one_of_ne_zero (show b - a ≠ 0 by omega)]
  · simp [hle]

private lemma xor_pow2_lt64 {u k : Nat} (hu : u < 64) (hk : k < 6) : u ^^^ (1 <<< k) < 64 := by
  have : ∀ a < 64, ∀ j < 6, a ^^^ (1 <<< j) < 64 := by decide
  exact this u hu k hk

private lemma isOddV_xor_pow2 {u k : Nat} (hu : u < 64) (hk : k < 6) :
    isOddV (u ^^^ (1 <<< k)) = !isOddV u := by
  have : ∀ a < 64, ∀ j < 6, isOddV (a ^^^ (1 <<< j)) = !isOddV a := by decide
  exact this u hu k hk

private lemma xor_pow2_inj {u k₁ k₂ : Nat} (h1 : k₁ < 6) (h2 : k₂ < 6)
    (heq : u ^^^ (1 <<< k₁) = u ^^^ (1 <<< k₂)) : k₁ = k₂ := by
  have h : (1 <<< k₁) = (1 <<< k₂) := by
    have h' := congrArg (fun x => u ^^^ x) heq
    rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.zero_xor] at h'
    exact h'
  have h'' : ∀ a < 6, ∀ b < 6, (1 <<< a) = (1 <<< b) → a = b := by decide
  exact h'' k₁ h1 k₂ h2 h

public lemma testBit_forb6 {u v : Nat} (hu : u < 64) (hv : v < 64) :
    (forb6 u).testBit v = true ↔
      v = u ∨ v = u ^^^ 1 ∨ v = u ^^^ 2 ∨ v = u ^^^ 4 ∨
      v = u ^^^ 8 ∨ v = u ^^^ 16 ∨ v = u ^^^ 32 := by
  have h : ∀ a < 64, ∀ b < 64,
      (forb6 a).testBit b = true ↔
        b = a ∨ b = a ^^^ 1 ∨ b = a ^^^ 2 ∨ b = a ^^^ 4 ∨
        b = a ^^^ 8 ∨ b = a ^^^ 16 ∨ b = a ^^^ 32 := by decide
  exact h u hu v hv

private lemma list_filter_setBit {l : List Nat} (hnd : l.Nodup) {w : Nat} (hw : w ∈ l)
    (p : Bool) (b : Nat) :
    (l.filter fun v => !(b ||| (1 <<< w)).testBit v && isOddV v == p).length =
      (l.filter fun v => !b.testBit v && isOddV v == p).length -
        if !b.testBit w && isOddV w == p then 1 else 0 := by
  induction l with
  | nil => simp at hw
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hw with rfl | hwt
    · have hrest : (t.filter fun v => !(b ||| (1 <<< w)).testBit v && isOddV v == p) =
          (t.filter fun v => !b.testBit v && isOddV v == p) := by
        apply List.filter_congr
        intro x hx
        have hne : x ≠ w := fun h => hnd.1 (h ▸ hx)
        simp [Nat.testBit_or, testBit_shiftLeft_one_eq_false hne]
      have hself : (b ||| (1 <<< w)).testBit w = true := by
        simp [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp only [List.filter_cons, hself, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hrest]
      by_cases hcond : (!b.testBit w && isOddV w == p) = true
      · simp [hcond]
      · simp [hcond]
    · have hne : a ≠ w := fun h => hnd.1 (h ▸ hwt)
      have ha : (b ||| (1 <<< w)).testBit a = b.testBit a := by
        simp [Nat.testBit_or, testBit_shiftLeft_one_eq_false hne]
      have ih' := ih hnd.2 hwt
      have hpos : (!b.testBit w && isOddV w == p) = true →
          1 ≤ (t.filter fun v => !b.testBit v && isOddV v == p).length := by
        intro hc
        have : w ∈ t.filter (fun v => !b.testBit v && isOddV v == p) := List.mem_filter.mpr ⟨hwt, hc⟩
        exact List.length_pos_of_mem this
      rw [List.filter_cons, List.filter_cons, ha]
      by_cases hca : (!b.testBit a && isOddV a == p) = true
      · simp only [hca, ↓reduceIte, List.length_cons, ih']
        by_cases hcw : (!b.testBit w && isOddV w == p) = true
        · have := hpos hcw; simp only [hcw, ↓reduceIte]; omega
        · simp [hcw]
      · have hca' : (!b.testBit a && isOddV a == p) = false := Bool.eq_false_iff.mpr hca
        simp only [hca', Bool.false_eq_true, ↓reduceIte]; exact ih'

private lemma parityCnt_setBit {w : Nat} (hw : w < 64) (p : Bool) (b : Nat) :
    parityCnt p (b ||| (1 <<< w)) =
      parityCnt p b - if !b.testBit w && isOddV w == p then 1 else 0 := by
  exact list_filter_setBit List.nodup_range (List.mem_range.mpr hw) p b

private lemma parityCnt_forb6_same {u : Nat} (hu : u < 64) {b : Nat} (hbu : b.testBit u = true) :
    parityCnt (isOddV u) (b ||| forb6 u) = parityCnt (isOddV u) b := by
  unfold parityCnt
  congr 1
  apply List.filter_congr
  intro v hv
  have hv64 : v < 64 := List.mem_range.mp hv
  by_cases hfu : (forb6 u).testBit v = true
  · rw [Nat.testBit_or, hfu, Bool.or_true, Bool.not_true, Bool.false_and]
    rcases (testBit_forb6 hu hv64).mp hfu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hbu]
    · have h1 := isOddV_xor_pow2 hu (k := 0) (by omega); simp_all
    · have h1 := isOddV_xor_pow2 hu (k := 1) (by omega); simp_all
    · have h1 := isOddV_xor_pow2 hu (k := 2) (by omega); simp_all
    · have h1 := isOddV_xor_pow2 hu (k := 3) (by omega); simp_all
    · have h1 := isOddV_xor_pow2 hu (k := 4) (by omega); simp_all
    · have h1 := isOddV_xor_pow2 hu (k := 5) (by omega); simp_all
  · have hfu' : (forb6 u).testBit v = false := Bool.eq_false_iff.mpr hfu
    simp [Nat.testBit_or, hfu']

private lemma parityCnt_forb6_opp {u : Nat} (hu : u < 64) {b : Nat} (hbu : b.testBit u = true) :
    parityCnt (!isOddV u) (b ||| forb6 u) = parityCnt (!isOddV u) b - cntNewNbrs b u := by
  have hEq : b ||| forb6 u =
      ((((((b ||| (1 <<< (u ^^^ 1))) ||| (1 <<< (u ^^^ 2))) ||| (1 <<< (u ^^^ 4))) |||
        (1 <<< (u ^^^ 8))) ||| (1 <<< (u ^^^ 16))) ||| (1 <<< (u ^^^ 32))) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [forb6, Nat.testBit_or]
    by_cases hiu : i = u
    · subst hiu; simp [hbu]
    · rw [testBit_shiftLeft_one_eq_false hiu]
      cases b.testBit i <;> simp [Bool.or_assoc]
  rw [hEq]
  have hlt0 : u ^^^ 1 < 64 := xor_pow2_lt64 hu (k := 0) (by omega)
  have hlt1 : u ^^^ 2 < 64 := xor_pow2_lt64 hu (k := 1) (by omega)
  have hlt2 : u ^^^ 4 < 64 := xor_pow2_lt64 hu (k := 2) (by omega)
  have hlt3 : u ^^^ 8 < 64 := xor_pow2_lt64 hu (k := 3) (by omega)
  have hlt4 : u ^^^ 16 < 64 := xor_pow2_lt64 hu (k := 4) (by omega)
  have hlt5 : u ^^^ 32 < 64 := xor_pow2_lt64 hu (k := 5) (by omega)
  have ho0 : isOddV (u ^^^ 1) = !isOddV u := isOddV_xor_pow2 hu (k := 0) (by omega)
  have ho1 : isOddV (u ^^^ 2) = !isOddV u := isOddV_xor_pow2 hu (k := 1) (by omega)
  have ho2 : isOddV (u ^^^ 4) = !isOddV u := isOddV_xor_pow2 hu (k := 2) (by omega)
  have ho3 : isOddV (u ^^^ 8) = !isOddV u := isOddV_xor_pow2 hu (k := 3) (by omega)
  have ho4 : isOddV (u ^^^ 16) = !isOddV u := isOddV_xor_pow2 hu (k := 4) (by omega)
  have ho5 : isOddV (u ^^^ 32) = !isOddV u := isOddV_xor_pow2 hu (k := 5) (by omega)
  have htb : ∀ j k : Nat, j < 6 → k < 6 → j ≠ k → (1 <<< (u ^^^ (1 <<< j))).testBit (u ^^^ (1 <<< k)) = false := by
    intro j k hj hk hne
    exact testBit_shiftLeft_one_eq_false (fun heq => hne (xor_pow2_inj hk hj heq).symm)
  rw [parityCnt_setBit hlt5, parityCnt_setBit hlt4, parityCnt_setBit hlt3,
      parityCnt_setBit hlt2, parityCnt_setBit hlt1, parityCnt_setBit hlt0]
  simp only [ho0, ho1, ho2, ho3, ho4, ho5, beq_self_eq_true, Bool.and_true, Nat.testBit_or]
  have h01 := htb 0 1 (by omega) (by omega) (by omega)
  have h02 := htb 0 2 (by omega) (by omega) (by omega)
  have h03 := htb 0 3 (by omega) (by omega) (by omega)
  have h04 := htb 0 4 (by omega) (by omega) (by omega)
  have h05 := htb 0 5 (by omega) (by omega) (by omega)
  have h12 := htb 1 2 (by omega) (by omega) (by omega)
  have h13 := htb 1 3 (by omega) (by omega) (by omega)
  have h14 := htb 1 4 (by omega) (by omega) (by omega)
  have h15 := htb 1 5 (by omega) (by omega) (by omega)
  have h23 := htb 2 3 (by omega) (by omega) (by omega)
  have h24 := htb 2 4 (by omega) (by omega) (by omega)
  have h25 := htb 2 5 (by omega) (by omega) (by omega)
  have h34 := htb 3 4 (by omega) (by omega) (by omega)
  have h35 := htb 3 5 (by omega) (by omega) (by omega)
  have h45 := htb 4 5 (by omega) (by omega) (by omega)
  simp only [show (1 <<< 0) = 1 from rfl, show (1 <<< 1) = 2 from rfl, show (1 <<< 2) = 4 from rfl,
    show (1 <<< 3) = 8 from rfl, show (1 <<< 4) = 16 from rfl, show (1 <<< 5) = 32 from rfl] at *
  rw [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  simp only [Bool.or_false, cntNewNbrs, bit0]
  cases b.testBit (u ^^^ 1) <;> cases b.testBit (u ^^^ 2) <;> cases b.testBit (u ^^^ 4) <;>
  cases b.testBit (u ^^^ 8) <;> cases b.testBit (u ^^^ 16) <;> cases b.testBit (u ^^^ 32) <;>
  simp <;> omega

/-! ### Parity pigeonhole soundness -/

private lemma list_length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have := ih hnd.2 hsub'
    simp only [List.length_cons]
    omega

private lemma nat_blt_false_of_le {a b : Nat} (h : b ≤ a) : Nat.blt a b = false :=
  Bool.eq_false_iff.mpr (fun h1 => by rw [Nat.blt_eq] at h1; omega)

private lemma nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr (fun h1 => by rw [Nat.beq_eq] at h1; exact h h1)

private lemma path_not_pruned {last : Nat} (f : Nat → Nat)
    (hlt : ∀ j ≤ last, f j < 64)
    (hinj : ∀ j₁ j₂, j₁ ≤ last → j₂ ≤ last → f j₁ = f j₂ → j₁ = j₂)
    (hstep : ∀ j < last, ∃ k < 6, f (j + 1) = f j ^^^ (1 <<< k))
    (rem i blocked : Nat) (hrem : 1 ≤ rem) (hfit : i + rem ≤ last)
    (havail : ∀ j, i < j → j ≤ last → blocked.testBit (f j) = false) :
    isPruned rem (f i) (isOddV (f i)) blocked (parityCnt false blocked) (parityCnt true blocked) = false := by
  have hpar : ∀ d, i + d ≤ last → isOddV (f (i + d)) = if d % 2 = 0 then isOddV (f i) else !isOddV (f i) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      obtain ⟨k, hk, hfk⟩ := hstep (i + d) (by omega)
      have h1 := isOddV_xor_pow2 (hlt (i + d) (by omega)) hk
      rw [show i + (d + 1) = (i + d) + 1 by omega, hfk, h1, ih (by omega)]
      by_cases hmod : d % 2 = 0
      · have : (d + 1) % 2 ≠ 0 := by omega
        simp [hmod, this]
      · have : (d + 1) % 2 = 0 := by omega
        simp [hmod, this]
  have hcnt : cntNewNbrs blocked (f i) ≠ 0 := by
    obtain ⟨k, hk, hfk⟩ := hstep i (by omega)
    have hnb : blocked.testBit (f i ^^^ (1 <<< k)) = false := by
      rw [← hfk]; exact havail (i + 1) (by omega) (by omega)
    unfold cntNewNbrs bit0
    interval_cases k <;> simp_all
  have hopp : (rem + 1) / 2 ≤ parityCnt (!isOddV (f i)) blocked := by
    let l := (List.range ((rem + 1) / 2)).map (fun t => f (i + 2 * t + 1))
    have hlen : l.length = (rem + 1) / 2 := by simp [l]
    rw [← hlen]
    apply list_length_le_of_nodup_subset
    · apply List.Nodup.map_on _ List.nodup_range
      intro a ha b hb hab
      have ha' := List.mem_range.mp ha
      have hb' := List.mem_range.mp hb
      have := hinj _ _ (by omega) (by omega) hab
      omega
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have ht' := List.mem_range.mp ht
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr (hlt _ (by omega)), ?_⟩
      have h1 := havail (i + 2 * t + 1) (by omega) (by omega)
      have h2 := hpar (2 * t + 1) (by omega)
      have hmod : (2 * t + 1) % 2 ≠ 0 := by omega
      have hidx : i + 2 * t + 1 = i + (2 * t + 1) := by omega
      rw [h1, hidx, h2, ite_eq_right hmod]
      simp
  have hsame : rem / 2 ≤ parityCnt (isOddV (f i)) blocked := by
    let l := (List.range (rem / 2)).map (fun t => f (i + 2 * t + 2))
    have hlen : l.length = rem / 2 := by simp [l]
    rw [← hlen]
    apply list_length_le_of_nodup_subset
    · apply List.Nodup.map_on _ List.nodup_range
      intro a ha b hb hab
      have ha' := List.mem_range.mp ha
      have hb' := List.mem_range.mp hb
      have := hinj _ _ (by omega) (by omega) hab
      omega
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have ht' := List.mem_range.mp ht
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr (hlt _ (by omega)), ?_⟩
      have h1 := havail (i + 2 * t + 2) (by omega) (by omega)
      have h2 := hpar (2 * t + 2) (by omega)
      have hmod : (2 * t + 2) % 2 = 0 := by omega
      have hidx : i + 2 * t + 2 = i + (2 * t + 2) := by omega
      rw [h1, hidx, h2, ite_eq_left hmod]
      simp
  unfold isPruned
  cases hp : isOddV (f i)
  · simp only [hp, Bool.not_false] at hopp hsame
    simp [nat_blt_false_of_le hopp, nat_blt_false_of_le hsame, nat_beq_false_of_ne hcnt]
  · simp only [hp, Bool.not_true] at hopp hsame
    simp [nat_blt_false_of_le hopp, nat_blt_false_of_le hsame, nat_beq_false_of_ne hcnt]

/-! ### Soundness of `checkFlat` -/

private lemma stepChild_isSome {go : Nat → Nat → List Nat → Option (List Nat)}
    {u blocked nu k : Nat} {st : Option (List Nat)}
    (h : (stepChild go u blocked nu k st).isSome = true) : st.isSome = true := by
  cases st <;> simp_all [stepChild]

private lemma stepChild_extract {go : Nat → Nat → List Nat → Option (List Nat)}
    {u blocked nu k : Nat} {st : Option (List Nat)} {r' : List Nat}
    (h : stepChild go u blocked nu k st = some r')
    (hbit : blocked.testBit (u ^^^ (1 <<< k)) = false) :
    ∃ r, st = some r ∧ go (u ^^^ (1 <<< k)) (if Nat.beq k nu then nu + 1 else nu) r = some r' := by
  cases st with
  | none => simp [stepChild] at h
  | some r =>
    simp only [stepChild, hbit, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨r, rfl, h⟩

/-- Recursive soundness theorem for `checkFlat`. -/
public theorem checkFlat_refutes {last : Nat} (f : Nat → Nat) (trans : Nat → Nat)
    (hlt : ∀ j ≤ last, f j < 64)
    (hinj : ∀ j₁ j₂, j₁ ≤ last → j₂ ≤ last → f j₁ = f j₂ → j₁ = j₂)
    (htrans_lt : ∀ j < last, trans j < 6)
    (htrans_eq : ∀ j < last, f (j + 1) = f j ^^^ (1 <<< trans j))
    (hapart : ∀ j₁ j₂, j₁ + 1 < j₂ → j₂ ≤ last → (forb6 (f j₁)).testBit (f j₂) = false) :
    ∀ (rem i blocked nu : Nat) (cert rest : List Nat),
      i + rem ≤ last →
      blocked.testBit (f i) = true →
      (∀ j, i < j → j ≤ last → blocked.testBit (f j) = false) →
      (∀ j, i ≤ j → j < last → trans j ≤ (List.range (j - i)).foldl (fun a t => if trans (i + t) == a then a + 1 else a) nu) →
      checkFlat rem (f i) (isOddV (f i)) blocked (parityCnt false blocked) (parityCnt true blocked) nu cert = some rest →
      False := by
  intro rem
  induction rem with
  | zero =>
    intro i blocked nu cert rest _ _ _ _ hchk
    simp [checkFlat] at hchk
  | succ rem ih =>
    intro i blocked nu cert rest hfit hbu havail hcanon hchk
    have hstep : ∀ j < last, ∃ k < 6, f (j + 1) = f j ^^^ (1 <<< k) :=
      fun j hj => ⟨trans j, htrans_lt j hj, htrans_eq j hj⟩
    cases cert with
    | nil => simp [checkFlat] at hchk
    | cons tok tail =>
      by_cases htok0 : tok = 0
      · subst htok0
        simp only [checkFlat] at hchk
        have hnp := path_not_pruned f hlt hinj hstep (rem + 1) i blocked (by omega) hfit havail
        rw [hnp] at hchk
        simp at hchk
      · by_cases htok2 : tok = 2
        · subst htok2
          cases rem with
          | zero => simp [checkFlat] at hchk
          | succ rem' =>
            simp only [checkFlat] at hchk
            split at hchk
            · rename_i hall
              have hk_lt : trans i < 6 := htrans_lt i (by omega)
              have hk_le : trans i ≤ nu := by
                have := hcanon i (by omega) (by omega)
                simpa using this
              have hnext_avail : blocked.testBit (f i ^^^ (1 <<< trans i)) = false := by
                rw [← htrans_eq i (by omega)]
                exact havail (i + 1) (by omega) (by omega)
              unfold allChildrenPruned at hall
              have hch : isPruned (rem' + 1) (f (i + 1)) (isOddV (f (i + 1)))
                  (blocked ||| forb6 (f i))
                  (if isOddV (f i) then parityCnt false blocked - cntNewNbrs blocked (f i) else parityCnt false blocked)
                  (if isOddV (f i) then parityCnt true blocked else parityCnt true blocked - cntNewNbrs blocked (f i)) = true := by
                rw [htrans_eq i (by omega), isOddV_xor_pow2 (hlt i (by omega)) hk_lt]
                have hcases : trans i = 0 ∨ trans i = 1 ∨ trans i = 2 ∨
                    (3 ≤ nu ∧ trans i = 3) ∨ (4 ≤ nu ∧ trans i = 4) ∨ (5 ≤ nu ∧ trans i = 5) := by omega
                simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hall
                rcases hcases with h | h | h | ⟨hnu3, h⟩ | ⟨hnu4, h⟩ | ⟨hnu5, h⟩
                · have hc := hall.1.1.1.1.1; rw [h] at hnext_avail ⊢
                  simp only [show (1 <<< 0) = 1 from rfl] at hnext_avail ⊢
                  simp [hnext_avail] at hc; exact hc
                · have hc := hall.1.1.1.1.2; rw [h] at hnext_avail ⊢
                  simp only [show (1 <<< 1) = 2 from rfl] at hnext_avail ⊢
                  simp [hnext_avail] at hc; exact hc
                · have hc := hall.1.1.1.2; rw [h] at hnext_avail ⊢
                  simp only [show (1 <<< 2) = 4 from rfl] at hnext_avail ⊢
                  simp [hnext_avail] at hc; exact hc
                · rcases hall.1.1.2 with hlt3 | hc
                  · omega
                  · rw [h] at hnext_avail ⊢
                    simp only [show (1 <<< 3) = 8 from rfl] at hnext_avail ⊢
                    simp [hnext_avail] at hc; exact hc
                · rcases hall.1.2 with hlt4 | hc
                  · omega
                  · rw [h] at hnext_avail ⊢
                    simp only [show (1 <<< 4) = 16 from rfl] at hnext_avail ⊢
                    simp [hnext_avail] at hc; exact hc
                · rcases hall.2 with hlt5 | hc
                  · omega
                  · rw [h] at hnext_avail ⊢
                    simp only [show (1 <<< 5) = 32 from rfl] at hnext_avail ⊢
                    simp [hnext_avail] at hc; exact hc
              have hev : (if isOddV (f i) then parityCnt false blocked - cntNewNbrs blocked (f i) else parityCnt false blocked) =
                  parityCnt false (blocked ||| forb6 (f i)) := by
                cases hp : isOddV (f i)
                · simp [← hp, parityCnt_forb6_same (hlt i (by omega)) hbu]
                · have h := parityCnt_forb6_opp (hlt i (by omega)) hbu
                  simp [hp] at h ⊢; exact h.symm
              have hod : (if isOddV (f i) then parityCnt true blocked else parityCnt true blocked - cntNewNbrs blocked (f i)) =
                  parityCnt true (blocked ||| forb6 (f i)) := by
                cases hp : isOddV (f i)
                · have h := parityCnt_forb6_opp (hlt i (by omega)) hbu
                  simp [hp] at h ⊢; exact h.symm
                · simp [← hp, parityCnt_forb6_same (hlt i (by omega)) hbu]
              rw [hev, hod] at hch
              have hnp := path_not_pruned f hlt hinj hstep (rem' + 1) (i + 1) (blocked ||| forb6 (f i))
                (by omega) (by omega) (by
                  intro j hj hj'
                  rw [Nat.testBit_or, havail j (by omega) hj', hapart i j (by omega) hj', Bool.or_false])
              rw [hnp] at hch
              simp at hch
            · simp at hchk
        · have hchk' : (let remO' := tok &&& 31
              let remE' := (tok >>> 5) &&& 31
              let nb := tok >>> 10
              if !Nat.beq nb (blocked ||| forb6 (f i)) then none
              else
                let drop := cntNewNbrs blocked (f i)
                let okCounts :=
                  if isOddV (f i) then Nat.beq remE' (parityCnt false blocked - drop) && Nat.beq remO' (parityCnt true blocked)
                  else Nat.beq remE' (parityCnt false blocked) && Nat.beq remO' (parityCnt true blocked - drop)
                if !okCounts then none
                else
                  let go (v nu' : Nat) (r : List Nat) := checkFlat rem v (!isOddV (f i)) nb remE' remO' nu' r
                  let r0 := stepChild go (f i) blocked nu 0 (some tail)
                  let r1 := stepChild go (f i) blocked nu 1 r0
                  let r2 := stepChild go (f i) blocked nu 2 r1
                  let r3 := if Nat.blt nu 3 then r2 else stepChild go (f i) blocked nu 3 r2
                  let r4 := if Nat.blt nu 4 then r3 else stepChild go (f i) blocked nu 4 r3
                  if Nat.blt nu 5 then r4 else stepChild go (f i) blocked nu 5 r4) = some rest := by
            cases tok with
            | zero => contradiction
            | succ t1 =>
              cases t1 with
              | zero => exact hchk
              | succ t2 =>
                cases t2 with
                | zero => contradiction
                | succ t3 => exact hchk
          dsimp only at hchk'
          by_cases hnb_eq : Nat.beq (tok >>> 10) (blocked ||| forb6 (f i)) = true
          · simp only [hnb_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk'
            have hnb : (tok >>> 10) = blocked ||| forb6 (f i) := by simpa [Nat.beq_eq] using hnb_eq
            by_cases hok : (if isOddV (f i) = true then
                Nat.beq ((tok >>> 5) &&& 31) (parityCnt false blocked - cntNewNbrs blocked (f i)) &&
                  Nat.beq (tok &&& 31) (parityCnt true blocked)
              else
                Nat.beq ((tok >>> 5) &&& 31) (parityCnt false blocked) &&
                  Nat.beq (tok &&& 31) (parityCnt true blocked - cntNewNbrs blocked (f i))) = true
            · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk'
              have hev : ((tok >>> 5) &&& 31) = parityCnt false (blocked ||| forb6 (f i)) := by
                cases hp : isOddV (f i)
                · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at hok
                  rw [hok.1, ← hp, parityCnt_forb6_same (hlt i (by omega)) hbu]
                · simp only [hp, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at hok
                  have h2 := parityCnt_forb6_opp (hlt i (by omega)) hbu
                  simp [hp] at h2
                  rw [hok.1, h2]
              have hod : (tok &&& 31) = parityCnt true (blocked ||| forb6 (f i)) := by
                cases hp : isOddV (f i)
                · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at hok
                  have h2 := parityCnt_forb6_opp (hlt i (by omega)) hbu
                  simp [hp] at h2
                  rw [hok.2, h2]
                · simp only [hp, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at hok
                  rw [hok.2, ← hp, parityCnt_forb6_same (hlt i (by omega)) hbu]
              let go (v nu' : Nat) (r : List Nat) :=
                checkFlat rem v (!isOddV (f i)) (tok >>> 10) ((tok >>> 5) &&& 31) (tok &&& 31) nu' r
              set r0 := stepChild go (f i) blocked nu 0 (some tail)
              set r1 := stepChild go (f i) blocked nu 1 r0
              set r2 := stepChild go (f i) blocked nu 2 r1
              set r3 := if Nat.blt nu 3 then r2 else stepChild go (f i) blocked nu 3 r2
              set r4 := if Nat.blt nu 4 then r3 else stepChild go (f i) blocked nu 4 r3
              set r5 := if Nat.blt nu 5 then r4 else stepChild go (f i) blocked nu 5 r4
              have hs5 : r5.isSome = true := by rw [show r5 = some rest from hchk']; rfl
              have hs4 : r4.isSome = true := by
                dsimp only [r5] at hs5; split at hs5; exact hs5; exact stepChild_isSome hs5
              have hs3 : r3.isSome = true := by
                dsimp only [r4] at hs4; split at hs4; exact hs4; exact stepChild_isSome hs4
              have hs2 : r2.isSome = true := by
                dsimp only [r3] at hs3; split at hs3; exact hs3; exact stepChild_isSome hs3
              have hs1 : r1.isSome = true := stepChild_isSome hs2
              have hs0 : r0.isSome = true := stepChild_isSome hs1
              have hk_lt : trans i < 6 := htrans_lt i (by omega)
              have hk_le : trans i ≤ nu := by
                have := hcanon i (by omega) (by omega)
                simpa using this
              have hnext_avail : blocked.testBit (f i ^^^ (1 <<< trans i)) = false := by
                rw [← htrans_eq i (by omega)]
                exact havail (i + 1) (by omega) (by omega)
              have hcall : ∃ r_in r_out,
                  go (f i ^^^ (1 <<< trans i)) (if Nat.beq (trans i) nu then nu + 1 else nu) r_in = some r_out := by
                have hcases : trans i = 0 ∨ trans i = 1 ∨ trans i = 2 ∨
                    (3 ≤ nu ∧ trans i = 3) ∨ (4 ≤ nu ∧ trans i = 4) ∨ (5 ≤ nu ∧ trans i = 5) := by omega
                rcases hcases with h | h | h | ⟨hnu3, h⟩ | ⟨hnu4, h⟩ | ⟨hnu5, h⟩
                · obtain ⟨ro, hro⟩ := Option.isSome_iff_exists.mp hs0
                  rw [h] at hnext_avail ⊢
                  obtain ⟨ri, _, hc⟩ := stepChild_extract hro hnext_avail
                  exact ⟨ri, ro, hc⟩
                · obtain ⟨ro, hro⟩ := Option.isSome_iff_exists.mp hs1
                  rw [h] at hnext_avail ⊢
                  obtain ⟨ri, _, hc⟩ := stepChild_extract hro hnext_avail
                  exact ⟨ri, ro, hc⟩
                · obtain ⟨ro, hro⟩ := Option.isSome_iff_exists.mp hs2
                  rw [h] at hnext_avail ⊢
                  obtain ⟨ri, _, hc⟩ := stepChild_extract hro hnext_avail
                  exact ⟨ri, ro, hc⟩
                · have hblt : Nat.blt nu 3 = false := nat_blt_false_of_le hnu3
                  have hr3' : r3 = stepChild go (f i) blocked nu 3 r2 := by simp [r3, hblt]
                  obtain ⟨ro, hro⟩ := Option.isSome_iff_exists.mp hs3
                  rw [hr3'] at hro; rw [h] at hnext_avail ⊢
                  obtain ⟨ri, _, hc⟩ := stepChild_extract hro hnext_avail
                  exact ⟨ri, ro, hc⟩
                · have hblt : Nat.blt nu 4 = false := nat_blt_false_of_le hnu4
                  have hr4' : r4 = stepChild go (f i) blocked nu 4 r3 := by simp [r4, hblt]
                  obtain ⟨ro, hro⟩ := Option.isSome_iff_exists.mp hs4
                  rw [hr4'] at hro; rw [h] at hnext_avail ⊢
                  obtain ⟨ri, _, hc⟩ := stepChild_extract hro hnext_avail
                  exact ⟨ri, ro, hc⟩
                · have hblt : Nat.blt nu 5 = false := nat_blt_false_of_le hnu5
                  have hr5' : r5 = stepChild go (f i) blocked nu 5 r4 := by simp [r5, hblt]
                  obtain ⟨ro, hro⟩ := Option.isSome_iff_exists.mp hs5
                  rw [hr5'] at hro; rw [h] at hnext_avail ⊢
                  obtain ⟨ri, _, hc⟩ := stepChild_extract hro hnext_avail
                  exact ⟨ri, ro, hc⟩
              obtain ⟨r_in, r_out, hc⟩ := hcall
              dsimp only [go] at hc
              rw [← htrans_eq i (by omega), ← isOddV_xor_pow2 (hlt i (by omega)) hk_lt,
                  ← htrans_eq i (by omega), hnb, hev, hod] at hc
              apply ih (i + 1) (blocked ||| forb6 (f i)) (if Nat.beq (trans i) nu then nu + 1 else nu) r_in r_out
                (by omega)
              · rw [Nat.testBit_or, Bool.or_eq_true]
                right
                rw [testBit_forb6 (hlt i (by omega)) (hlt (i + 1) (by omega)), htrans_eq i (by omega)]
                interval_cases (trans i) <;> simp
              · intro j hj hj'
                rw [Nat.testBit_or, havail j (by omega) hj', hapart i j (by omega) hj', Bool.or_false]
              · intro j hj hj'
                have hc0 := hcanon j (by omega) hj'
                have hrange : List.range (j - i) = 0 :: (List.range (j - (i + 1))).map (· + 1) := by
                  have hsub : j - i = (j - (i + 1)) + 1 := by omega
                  rw [hsub, List.range_succ_eq_map]
                rw [hrange, List.foldl_cons, List.foldl_map] at hc0
                have hstep0 : (if (trans (i + 0) == nu) = true then nu + 1 else nu) =
                    if Nat.beq (trans i) nu then nu + 1 else nu := by simp
                rw [hstep0] at hc0
                have hfold_eq : (List.range (j - (i + 1))).foldl
                    (fun a t => if (trans (i + (t + 1)) == a) = true then a + 1 else a)
                    (if Nat.beq (trans i) nu then nu + 1 else nu) =
                    (List.range (j - (i + 1))).foldl
                    (fun a t => if (trans (i + 1 + t) == a) = true then a + 1 else a)
                    (if Nat.beq (trans i) nu then nu + 1 else nu) := by
                  congr 1; funext a t; rw [show i + (t + 1) = i + 1 + t by omega]
                rw [hfold_eq] at hc0
                exact hc0
              · exact hc
            · simp only [Bool.eq_false_iff.mpr hok, Bool.not_false, ↓reduceIte] at hchk'
              simp at hchk'
          · simp only [Bool.eq_false_iff.mpr hnb_eq, Bool.not_false, ↓reduceIte] at hchk'
            simp at hchk'

public theorem checkFlat_leaf_refutes {last : Nat} (f trans : Nat → Nat)
    (hlt : ∀ j ≤ last, f j < 64)
    (hinj : ∀ j₁ j₂, j₁ ≤ last → j₂ ≤ last → f j₁ = f j₂ → j₁ = j₂)
    (htrans_lt : ∀ j < last, trans j < 6)
    (htrans_eq : ∀ j < last, f (j + 1) = f j ^^^ (1 <<< trans j))
    (hapart : ∀ j₁ j₂, j₁ + 1 < j₂ → j₂ ≤ last → (forb6 (f j₁)).testBit (f j₂) = false)
    {rem i u blocked remE remO nu : Nat} {isOdd : Bool} {cert : List Nat}
    (hfit : i + rem ≤ last)
    (hfu : f i = u)
    (hbu : blocked.testBit (f i) = true)
    (havail : ∀ j, i < j → j ≤ last → blocked.testBit (f j) = false)
    (hcanon : ∀ j, i ≤ j → j < last →
      trans j ≤ (List.range (j - i)).foldl (fun a t => if trans (i + t) == a then a + 1 else a) nu)
    (hodd : isOddV u = isOdd)
    (hE : parityCnt false blocked = remE)
    (hO : parityCnt true blocked = remO)
    (hchk : checkFlat rem u isOdd blocked remE remO nu cert = some []) : False := by
  subst hfu; subst hodd; subst hE; subst hO
  exact checkFlat_refutes f trans hlt hinj htrans_lt htrans_eq hapart rem i blocked nu cert [] hfit hbu havail hcanon hchk

public theorem step_refutes {last : Nat} (f trans : Nat → Nat)
    (hlt : ∀ j ≤ last, f j < 64)
    (htrans_lt : ∀ j < last, trans j < 6)
    (htrans_eq : ∀ j < last, f (j + 1) = f j ^^^ (1 <<< trans j))
    (hapart : ∀ j₁ j₂, j₁ + 1 < j₂ → j₂ ≤ last → (forb6 (f j₁)).testBit (f j₂) = false)
    {rem i u blocked nu : Nat}
    (hfit : i + (rem + 1) ≤ last)
    (hfu : f i = u)
    (havail : ∀ j, i < j → j ≤ last → blocked.testBit (f j) = false)
    (hcanon : ∀ j, i ≤ j → j < last →
      trans j ≤ (List.range (j - i)).foldl (fun a t => if trans (i + t) == a then a + 1 else a) nu)
    (hsub : ∀ k, k < 6 → k ≤ nu → blocked.testBit (u ^^^ (1 <<< k)) = false →
      f (i + 1) = u ^^^ (1 <<< k) →
      (blocked ||| forb6 u).testBit (f (i + 1)) = true →
      (∀ j, i + 1 < j → j ≤ last → (blocked ||| forb6 u).testBit (f j) = false) →
      (∀ j, i + 1 ≤ j → j < last →
        trans j ≤ (List.range (j - (i + 1))).foldl (fun a t => if trans (i + 1 + t) == a then a + 1 else a)
          (if Nat.beq k nu then nu + 1 else nu)) →
      False) : False := by
  have hk_lt : trans i < 6 := htrans_lt i (by omega)
  have hk_le : trans i ≤ nu := by
    have := hcanon i (by omega) (by omega)
    simpa using this
  have hfi1 : f (i + 1) = u ^^^ (1 <<< trans i) := by
    rw [htrans_eq i (by omega), hfu]
  have hkb : blocked.testBit (u ^^^ (1 <<< trans i)) = false := by
    rw [← hfi1]; exact havail (i + 1) (by omega) (by omega)
  apply hsub (trans i) hk_lt hk_le hkb hfi1
  · rw [Nat.testBit_or, Bool.or_eq_true]
    right
    rw [← hfu, testBit_forb6 (hlt i (by omega)) (hlt (i + 1) (by omega)), htrans_eq i (by omega)]
    interval_cases (trans i) <;> simp
  · intro j hj hj'
    rw [← hfu, Nat.testBit_or, havail j (by omega) hj', hapart i j (by omega) hj', Bool.or_false]
  · intro j hj hj'
    have hc0 := hcanon j (by omega) hj'
    have hrange : List.range (j - i) = 0 :: (List.range (j - (i + 1))).map (· + 1) := by
      have hsub' : j - i = (j - (i + 1)) + 1 := by omega
      rw [hsub', List.range_succ_eq_map]
    rw [hrange, List.foldl_cons, List.foldl_map] at hc0
    have hstep0 : (if (trans (i + 0) == nu) = true then nu + 1 else nu) =
        if Nat.beq (trans i) nu then nu + 1 else nu := by simp
    rw [hstep0] at hc0
    have hfold_eq : (List.range (j - (i + 1))).foldl
        (fun a t => if (trans (i + (t + 1)) == a) = true then a + 1 else a)
        (if Nat.beq (trans i) nu then nu + 1 else nu) =
        (List.range (j - (i + 1))).foldl
        (fun a t => if (trans (i + 1 + t) == a) = true then a + 1 else a)
        (if Nat.beq (trans i) nu then nu + 1 else nu) := by
      congr 1; funext a t; rw [show i + (t + 1) = i + 1 + t by omega]
    rw [hfold_eq] at hc0
    exact hc0

/-! ### Coordinate canonicalization for `Q_6` -/

private def pushNew (acc : List (Fin 6)) (c : Fin 6) : List (Fin 6) :=
  if c ∈ acc then acc else acc ++ [c]

private def firstOrder (seq : List (Fin 6)) : List (Fin 6) :=
  seq.foldl pushNew []

private lemma mem_foldl_pushNew {acc l : List (Fin 6)} {x : Fin 6} :
    x ∈ l.foldl pushNew acc ↔ x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih]
    unfold pushNew
    by_cases ha : a ∈ acc
    · simp only [ha, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (hx | hx); exact Or.inl hx; exact Or.inr (Or.inr hx)
      · rintro (hx | rfl | hx); exact Or.inl hx; exact Or.inl ha; exact Or.inr hx
    · simp only [ha, ↓reduceIte, List.mem_append, List.mem_cons]
      tauto

private lemma nodup_foldl_pushNew {acc l : List (Fin 6)} (hnd : acc.Nodup) :
    (l.foldl pushNew acc).Nodup := by
  induction l generalizing acc with
  | nil => exact hnd
  | cons a t ih =>
    rw [List.foldl_cons]
    apply ih
    unfold pushNew
    by_cases ha : a ∈ acc
    · simpa [ha] using hnd
    · simp only [ha, ↓reduceIte]
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton a, fun x hx y hy => by simp at hy; subst hy; exact fun h => ha (h ▸ hx)⟩

private lemma isPrefix_foldl_pushNew (acc l : List (Fin 6)) :
    acc <+: l.foldl pushNew acc := by
  induction l generalizing acc with
  | nil => exact List.prefix_rfl
  | cons a t ih =>
    rw [List.foldl_cons]
    have h1 : acc <+: pushNew acc a := by
      unfold pushNew
      by_cases ha : a ∈ acc
      · simp [ha]
      · simp [ha]
    exact h1.trans (ih (pushNew acc a))

private def idxOf : List (Fin 6) → Fin 6 → Nat
  | [], _ => 0
  | x :: xs, a => if x = a then 0 else idxOf xs a + 1

private lemma idxOf_lt {l : List (Fin 6)} {a : Fin 6} (h : a ∈ l) : idxOf l a < l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [idxOf, List.length_cons]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | h'
      · exact absurd rfl hxa
      · have := ih h'; omega

private lemma getElem_idxOf {l : List (Fin 6)} {a : Fin 6} (h : a ∈ l) :
    l[idxOf l a]'(idxOf_lt h) = a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; simp [idxOf]
    · rcases List.mem_cons.mp h with rfl | h'
      · exact absurd rfl hxa
      · simp only [idxOf, hxa, ↓reduceIte, List.getElem_cons_succ]
        exact ih h'

private lemma idxOf_append_left {l₁ l₂ : List (Fin 6)} {a : Fin 6} (h : a ∈ l₁) :
    idxOf (l₁ ++ l₂) a = idxOf l₁ a := by
  induction l₁ with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa; simp [idxOf]
    · rcases List.mem_cons.mp h with rfl | h'
      · exact absurd rfl hxa
      · simp only [List.cons_append, idxOf, hxa, ↓reduceIte, ih h']

private lemma idxOf_prefix {l₁ l₂ : List (Fin 6)} (hp : l₁ <+: l₂) {a : Fin 6} (h : a ∈ l₁) :
    idxOf l₂ a = idxOf l₁ a := by
  obtain ⟨t, rfl⟩ := hp
  exact idxOf_append_left h

private lemma idxOf_inj {l : List (Fin 6)} {a b : Fin 6}
    (ha : a ∈ l) (hb : b ∈ l) (heq : idxOf l a = idxOf l b) : a = b := by
  have h1 := getElem_idxOf ha
  have h2 := getElem_idxOf hb
  rw [← h1, ← h2]
  congr 1

private def canonOrder (seq : List (Fin 6)) : List (Fin 6) :=
  firstOrder (seq ++ List.finRange 6)

private lemma mem_canonOrder (seq : List (Fin 6)) (c : Fin 6) : c ∈ canonOrder seq := by
  unfold canonOrder firstOrder
  rw [mem_foldl_pushNew]
  exact Or.inr (List.mem_append_right _ (List.mem_finRange c))

private lemma nodup_canonOrder (seq : List (Fin 6)) : (canonOrder seq).Nodup :=
  nodup_foldl_pushNew List.nodup_nil

private lemma length_canonOrder (seq : List (Fin 6)) : (canonOrder seq).length = 6 := by
  have hle : (canonOrder seq).length ≤ (List.finRange 6).length :=
    list_length_le_of_nodup_subset (nodup_canonOrder seq) (fun x _ => List.mem_finRange x)
  have hge : (List.finRange 6).length ≤ (canonOrder seq).length :=
    list_length_le_of_nodup_subset (List.nodup_finRange 6) (fun x _ => mem_canonOrder seq x)
  have h6 : (List.finRange 6).length = 6 := List.length_finRange
  omega

private def encodeOrd (ord : List (Fin 6)) (origin v : Fin 6 → Bool) : Nat :=
  (List.finRange 6).foldl (fun acc c =>
    if v c != origin c then acc ||| (1 <<< idxOf ord c) else acc) 0

private lemma testBit_foldl_or {l : List (Fin 6)} {ord : List (Fin 6)} {origin v : Fin 6 → Bool}
    (acc : Nat) (k : Nat) :
    (l.foldl (fun a c => if v c != origin c then a ||| (1 <<< idxOf ord c) else a) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ c ∈ l, v c ≠ origin c ∧ idxOf ord c = k := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases hne : v x ≠ origin x
    · have hbx : (v x != origin x) = true := by cases hv : v x <;> cases ho : origin x <;> simp_all
      simp only [hbx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      have hbit : (1 <<< idxOf ord x).testBit k = true ↔ idxOf ord x = k := by
        constructor
        · intro ht
          by_contra hne'
          rw [testBit_shiftLeft_one_eq_false (Ne.symm hne')] at ht
          simp at ht
        · rintro rfl; simp [Nat.testBit_shiftLeft]
      rw [hbit]
      constructor
      · rintro ((ha | hx) | ⟨c, hc, hcv, hck⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨x, Or.inl rfl, hne, hx⟩
        · exact Or.inr ⟨c, Or.inr hc, hcv, hck⟩
      · rintro (ha | ⟨c, rfl | hc, hcv, hck⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr hck)
        · exact Or.inr ⟨c, hc, hcv, hck⟩
    · have hbx : (v x != origin x) = false := by cases hv : v x <;> cases ho : origin x <;> simp_all
      simp only [hbx, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (ha | ⟨c, hc, hcv, hck⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨c, Or.inr hc, hcv, hck⟩
      · rintro (ha | ⟨c, rfl | hc, hcv, hck⟩)
        · exact Or.inl ha
        · exact absurd hcv hne
        · exact Or.inr ⟨c, hc, hcv, hck⟩

private lemma testBit_encodeOrd {ord : List (Fin 6)} (origin v : Fin 6 → Bool) (k : Nat) :
    (encodeOrd ord origin v).testBit k = true ↔ ∃ c : Fin 6, v c ≠ origin c ∧ idxOf ord c = k := by
  unfold encodeOrd
  rw [testBit_foldl_or]
  simp [List.mem_finRange]

private lemma encodeOrd_lt64 {ord : List (Fin 6)} (hmem : ∀ c, c ∈ ord)
    (hlen : ord.length = 6) (origin v : Fin 6 → Bool) :
    encodeOrd ord origin v < 64 := by
  by_contra h
  have hge : 64 ≤ encodeOrd ord origin v := by omega
  have hex : ∃ k ≥ 6, (encodeOrd ord origin v).testBit k = true := by
    have hdiv : encodeOrd ord origin v / 64 ≠ 0 := by omega
    obtain ⟨m, hm⟩ : ∃ m, (encodeOrd ord origin v / 64).testBit m = true := by
      by_contra hall
      have h0 : encodeOrd ord origin v / 64 = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.zero_testBit]
        exact Bool.eq_false_iff.mpr (fun ht => hall ⟨i, ht⟩)
      exact hdiv h0
    refine ⟨m + 6, by omega, ?_⟩
    rw [show 64 = 2 ^ 6 by decide, Nat.testBit_div_two_pow] at hm
    simpa [Nat.add_comm] using hm
  obtain ⟨k, hk, htb⟩ := hex
  obtain ⟨c, _, hck⟩ := (testBit_encodeOrd origin v k).mp htb
  have hlt := idxOf_lt (hmem c)
  omega

private lemma encodeOrd_self {ord : List (Fin 6)} (origin : Fin 6 → Bool) :
    encodeOrd ord origin origin = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨c, hne, _⟩ := (testBit_encodeOrd origin origin k).mp h
  exact hne rfl

private lemma encodeOrd_inj {ord : List (Fin 6)} (hmem : ∀ c, c ∈ ord)
    (origin u v : Fin 6 → Bool) (heq : encodeOrd ord origin u = encodeOrd ord origin v) : u = v := by
  funext c
  have htb := congrArg (fun x => x.testBit (idxOf ord c)) heq
  have hu : (encodeOrd ord origin u).testBit (idxOf ord c) = true ↔ u c ≠ origin c := by
    rw [testBit_encodeOrd]
    exact ⟨fun ⟨c', hne, hi⟩ => by rw [← idxOf_inj (hmem c') (hmem c) hi]; exact hne,
           fun h => ⟨c, h, rfl⟩⟩
  have hv : (encodeOrd ord origin v).testBit (idxOf ord c) = true ↔ v c ≠ origin c := by
    rw [testBit_encodeOrd]
    exact ⟨fun ⟨c', hne, hi⟩ => by rw [← idxOf_inj (hmem c') (hmem c) hi]; exact hne,
           fun h => ⟨c, h, rfl⟩⟩
  have hiff : u c ≠ origin c ↔ v c ≠ origin c := by rw [← hu, ← hv, htb]
  cases hu' : u c <;> cases hv' : v c <;> cases ho : origin c <;> simp_all

private lemma adj_iff_unique_diff {u v : Fin 6 → Bool} :
    Adj u v ↔ ∃ c : Fin 6, u c ≠ v c ∧ ∀ c' : Fin 6, c' ≠ c → u c' = v c' := by
  unfold Adj
  rw [hammingDist, Finset.card_eq_one]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_, ?_⟩
    · have : c ∈ Finset.univ.filter (fun i => u i ≠ v i) := by rw [hc]; simp
      exact (Finset.mem_filter.mp this).2
    · intro c' hne
      by_contra hdiff
      have : c' ∈ Finset.univ.filter (fun i => u i ≠ v i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
      rw [hc, Finset.mem_singleton] at this
      exact hne this
  · rintro ⟨c, hdiff, hsame⟩
    refine ⟨c, ?_⟩
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; by_contra hne; exact h (hsame c' hne)
    · rintro rfl; exact hdiff

private lemma encodeOrd_adj_step {ord : List (Fin 6)} (hmem : ∀ c, c ∈ ord)
    (origin u v : Fin 6 → Bool) (c : Fin 6) (hdiff : u c ≠ v c) (hsame : ∀ c', c' ≠ c → u c' = v c') :
    encodeOrd ord origin v = encodeOrd ord origin u ^^^ (1 <<< idxOf ord c) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hkc : k = idxOf ord c
  · subst hkc
    have hbit : (1 <<< idxOf ord c).testBit (idxOf ord c) = true := by simp [Nat.testBit_shiftLeft]
    rw [hbit]
    have hu : (encodeOrd ord origin u).testBit (idxOf ord c) = true ↔ u c ≠ origin c := by
      rw [testBit_encodeOrd]
      exact ⟨fun ⟨c', hne, hi⟩ => by rw [← idxOf_inj (hmem c') (hmem c) hi]; exact hne, fun h => ⟨c, h, rfl⟩⟩
    have hv : (encodeOrd ord origin v).testBit (idxOf ord c) = true ↔ v c ≠ origin c := by
      rw [testBit_encodeOrd]
      exact ⟨fun ⟨c', hne, hi⟩ => by rw [← idxOf_inj (hmem c') (hmem c) hi]; exact hne, fun h => ⟨c, h, rfl⟩⟩
    cases htu : (encodeOrd ord origin u).testBit (idxOf ord c) <;>
    cases htv : (encodeOrd ord origin v).testBit (idxOf ord c) <;>
    cases hu' : u c <;> cases hv' : v c <;> cases ho : origin c <;> simp_all
  · rw [testBit_shiftLeft_one_eq_false hkc, Bool.xor_false]
    apply Bool.eq_iff_iff.mpr
    rw [testBit_encodeOrd, testBit_encodeOrd]
    constructor
    · rintro ⟨c', hne, hi⟩
      have hc' : c' ≠ c := fun h => hkc (by rw [← hi, h])
      exact ⟨c', by rw [hsame c' hc']; exact hne, hi⟩
    · rintro ⟨c', hne, hi⟩
      have hc' : c' ≠ c := fun h => hkc (by rw [← hi, h])
      exact ⟨c', by rw [← hsame c' hc']; exact hne, hi⟩

private lemma encodeOrd_adj_iff {ord : List (Fin 6)} (hnd : ord.Nodup) (hmem : ∀ c, c ∈ ord)
    (hlen : ord.length = 6) (origin u v : Fin 6 → Bool) :
    Adj u v ↔ ∃ k < 6, encodeOrd ord origin v = encodeOrd ord origin u ^^^ (1 <<< k) := by
  constructor
  · intro hadj
    obtain ⟨c, hdiff, hsame⟩ := adj_iff_unique_diff.mp hadj
    exact ⟨idxOf ord c, by rw [← hlen]; exact idxOf_lt (hmem c), encodeOrd_adj_step hmem origin u v c hdiff hsame⟩
  · rintro ⟨k, hk, heq⟩
    have hlt : k < ord.length := by omega
    let c : Fin 6 := ord[k]'hlt
    have hidx : idxOf ord c = k := by
      have h1 := getElem_idxOf (List.getElem_mem hlt)
      exact (List.Nodup.getElem_inj_iff hnd).mp h1
    apply adj_iff_unique_diff.mpr
    refine ⟨c, ?_, ?_⟩
    · intro heqc
      have htb := congrArg (fun x => x.testBit k) heq
      rw [Nat.testBit_xor, show (1 <<< k).testBit k = true by simp [Nat.testBit_shiftLeft]] at htb
      have hu : (encodeOrd ord origin u).testBit k = true ↔ u c ≠ origin c := by
        rw [testBit_encodeOrd]
        exact ⟨fun ⟨c', hne, hi⟩ => by rw [← idxOf_inj (hmem c') (hmem c) (hi.trans hidx.symm)]; exact hne,
               fun h => ⟨c, h, hidx⟩⟩
      have hv : (encodeOrd ord origin v).testBit k = true ↔ v c ≠ origin c := by
        rw [testBit_encodeOrd]
        exact ⟨fun ⟨c', hne, hi⟩ => by rw [← idxOf_inj (hmem c') (hmem c) (hi.trans hidx.symm)]; exact hne,
               fun h => ⟨c, h, hidx⟩⟩
      rw [heqc] at hu
      cases h1 : (encodeOrd ord origin v).testBit k <;> cases h2 : (encodeOrd ord origin u).testBit k <;> simp_all
    · intro c' hne
      have hk' : idxOf ord c' ≠ k := fun h => hne (idxOf_inj (hmem c') (hmem c) (h.trans hidx.symm))
      have htb := congrArg (fun x => x.testBit (idxOf ord c')) heq
      rw [Nat.testBit_xor, testBit_shiftLeft_one_eq_false hk', Bool.xor_false] at htb
      have hu : (encodeOrd ord origin u).testBit (idxOf ord c') = true ↔ u c' ≠ origin c' := by
        rw [testBit_encodeOrd]
        exact ⟨fun ⟨c'', hne'', hi⟩ => by rw [← idxOf_inj (hmem c'') (hmem c') hi]; exact hne'',
               fun h => ⟨c', h, rfl⟩⟩
      have hv : (encodeOrd ord origin v).testBit (idxOf ord c') = true ↔ v c' ≠ origin c' := by
        rw [testBit_encodeOrd]
        exact ⟨fun ⟨c'', hne'', hi⟩ => by rw [← idxOf_inj (hmem c'') (hmem c') hi]; exact hne'',
               fun h => ⟨c', h, rfl⟩⟩
      have hiff : u c' ≠ origin c' ↔ v c' ≠ origin c' := by rw [← hu, ← hv, htb]
      cases hu' : u c' <;> cases hv' : v c' <;> cases ho : origin c' <;> simp_all

private lemma foldl_pushNew_length_eq (seq : List (Fin 6)) :
    ∀ t (ht : t < seq.length),
      (firstOrder (seq.take t)).length =
        (List.range t).foldl (fun a i =>
          if (if hi : i < seq.length then idxOf (canonOrder seq) seq[i] else 0) == a then a + 1 else a) 0 ∧
      idxOf (canonOrder seq) seq[t] ≤ (firstOrder (seq.take t)).length := by
  intro t
  induction t with
  | zero =>
    intro ht
    have htake : seq.take 0 = [] := rfl
    have h0 : idxOf (canonOrder seq) seq[0] = 0 := by
      have hp : firstOrder [seq[0]] <+: canonOrder seq := by
        unfold canonOrder firstOrder
        have hseq : seq ++ List.finRange 6 = seq[0] :: (seq.tail ++ List.finRange 6) := by
          cases seq with | nil => simp at ht | cons a tl => rfl
        rw [hseq, List.foldl_cons]
        exact isPrefix_foldl_pushNew (pushNew [] seq[0]) _
      rw [idxOf_prefix hp (by simp [firstOrder, pushNew])]
      simp [firstOrder, pushNew, idxOf]
    simp [htake, firstOrder, h0]
  | succ t ih =>
    intro ht
    obtain ⟨hlen, _⟩ := ih (by omega)
    have htake : seq.take (t + 1) = seq.take t ++ [seq[t]] := List.take_succ_eq_append_getElem (by omega)
    have hfo_step : firstOrder (seq.take (t + 1)) = pushNew (firstOrder (seq.take t)) seq[t] := by
      unfold firstOrder
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hp_t : firstOrder (seq.take t) <+: canonOrder seq := by
      unfold canonOrder firstOrder
      have : seq ++ List.finRange 6 = seq.take t ++ (seq.drop t ++ List.finRange 6) := by
        rw [← List.append_assoc, List.take_append_drop]
      rw [this, List.foldl_append]
      exact isPrefix_foldl_pushNew _ _
    have hp_t1 : firstOrder (seq.take (t + 1)) <+: canonOrder seq := by
      unfold canonOrder firstOrder
      have : seq ++ List.finRange 6 = seq.take (t + 1) ++ (seq.drop (t + 1) ++ List.finRange 6) := by
        rw [← List.append_assoc, List.take_append_drop]
      rw [this, List.foldl_append]
      exact isPrefix_foldl_pushNew _ _
    have hidx_end : ∀ (l : List (Fin 6)) (a : Fin 6), a ∉ l → idxOf (l ++ [a]) a = l.length := by
      intro l a hna
      induction l with
      | nil => simp [idxOf]
      | cons x xs ihl =>
        have hne : x ≠ a := fun h => hna (h ▸ List.mem_cons_self ..)
        have hna' : a ∉ xs := fun h => hna (List.mem_cons_of_mem _ h)
        simp [idxOf, hne, ihl hna']
    have hidx_t : idxOf (canonOrder seq) seq[t] = (firstOrder (seq.take t)).length ↔
        seq[t] ∉ firstOrder (seq.take t) := by
      constructor
      · intro heq hmem
        have := idxOf_prefix hp_t hmem
        have := idxOf_lt hmem
        omega
      · intro hnot
        have hmem1 : seq[t] ∈ firstOrder (seq.take (t + 1)) := by
          rw [hfo_step]; unfold pushNew; simp [hnot]
        rw [idxOf_prefix hp_t1 hmem1, hfo_step]
        unfold pushNew
        simp only [hnot, ↓reduceIte]
        exact hidx_end _ _ hnot
    have hlen_next : (firstOrder (seq.take (t + 1))).length =
        (List.range (t + 1)).foldl (fun a i =>
          if (if hi : i < seq.length then idxOf (canonOrder seq) seq[i] else 0) == a then a + 1 else a) 0 := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hlen, hfo_step]
      unfold pushNew
      have ht' : t < seq.length := by omega
      simp only [ht', ↓reduceDIte]
      by_cases hmem : seq[t] ∈ firstOrder (seq.take t)
      · have hne : idxOf (canonOrder seq) seq[t] ≠ (firstOrder (seq.take t)).length :=
          fun h => (hidx_t.mp h) hmem
        simp [hmem, hne]
      · have heq : idxOf (canonOrder seq) seq[t] = (firstOrder (seq.take t)).length := hidx_t.mpr hmem
        simp [hmem, heq]
    refine ⟨hlen_next, ?_⟩
    by_cases hmem : seq[t + 1] ∈ firstOrder (seq.take (t + 1))
    · rw [idxOf_prefix hp_t1 hmem]
      have := idxOf_lt hmem
      omega
    · have hp_t2 : firstOrder (seq.take (t + 2)) <+: canonOrder seq := by
        unfold canonOrder firstOrder
        have : seq ++ List.finRange 6 = seq.take (t + 2) ++ (seq.drop (t + 2) ++ List.finRange 6) := by
          rw [← List.append_assoc, List.take_append_drop]
        rw [this, List.foldl_append]
        exact isPrefix_foldl_pushNew _ _
      have htake2 : seq.take (t + 2) = seq.take (t + 1) ++ [seq[t + 1]] := List.take_succ_eq_append_getElem ht
      have hfo2 : firstOrder (seq.take (t + 2)) = pushNew (firstOrder (seq.take (t + 1))) seq[t + 1] := by
        unfold firstOrder; rw [htake2, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmem2 : seq[t + 1] ∈ firstOrder (seq.take (t + 2)) := by
        rw [hfo2]; unfold pushNew; simp [hmem]
      rw [idxOf_prefix hp_t2 hmem2, hfo2]
      unfold pushNew
      simp only [hmem, ↓reduceIte]
      rw [hidx_end _ _ hmem]

/-- Main bridge theorem for snakes in `Q_6`. -/
public theorem upper_six_of_cert
    (href : ∀ (f trans : Nat → Nat),
      (∀ j ≤ 27, f j < 64) →
      (∀ j₁ j₂, j₁ ≤ 27 → j₂ ≤ 27 → f j₁ = f j₂ → j₁ = j₂) →
      (∀ j < 27, trans j < 6) →
      (∀ j < 27, f (j + 1) = f j ^^^ (1 <<< trans j)) →
      (∀ j₁ j₂, j₁ + 1 < j₂ → j₂ ≤ 27 → (forb6 (f j₁)).testBit (f j₂) = false) →
      f 0 = 0 → f 1 = 1 → f 2 = 3 →
      (∀ j, 2 ≤ j → j < 27 → trans j ≤ (List.range (j - 2)).foldl (fun a t => if trans (2 + t) == a then a + 1 else a) 2) →
      False) :
    UpperBound 6 26 := by
  intro m p hp
  by_contra hgt
  have hm : 27 ≤ m := by omega
  let ix (j : Nat) : Fin (m + 1) := ⟨min j 27, by omega⟩
  have hix (j : Nat) (hj : j ≤ 27) : (ix j).val = j := Nat.min_eq_left hj
  have hadj_step : ∀ j < 27, ∃ c : Fin 6, p (ix j) c ≠ p (ix (j + 1)) c ∧
      ∀ c', c' ≠ c → p (ix j) c' = p (ix (j + 1)) c' := by
    intro j hj
    apply adj_iff_unique_diff.mp
    apply (hp.2 _ _).mpr
    left; rw [hix j (by omega), hix (j + 1) (by omega)]
  let cStep (j : Fin 27) : Fin 6 := Classical.choose (hadj_step j.val j.isLt)
  have hcStep_spec (j : Fin 27) := Classical.choose_spec (hadj_step j.val j.isLt)
  let seq : List (Fin 6) := List.ofFn cStep
  have hseq_len : seq.length = 27 := List.length_ofFn
  let ord := canonOrder seq
  have hnd : ord.Nodup := nodup_canonOrder seq
  have hmem : ∀ c, c ∈ ord := mem_canonOrder seq
  have hlen : ord.length = 6 := length_canonOrder seq
  let f (j : Nat) : Nat := encodeOrd ord (p (ix 0)) (p (ix j))
  let trans (j : Nat) : Nat := if hj : j < 27 then idxOf ord (cStep ⟨j, hj⟩) else 0
  have hlt : ∀ j ≤ 27, f j < 64 := fun j _ => encodeOrd_lt64 hmem hlen _ _
  have hinj : ∀ j₁ j₂, j₁ ≤ 27 → j₂ ≤ 27 → f j₁ = f j₂ → j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    have := hp.1 (encodeOrd_inj hmem _ _ _ heq)
    have hv := congrArg Fin.val this
    rw [hix j₁ h1, hix j₂ h2] at hv
    exact hv
  have htrans_lt : ∀ j < 27, trans j < 6 := by
    intro j hj; simp only [trans, hj, ↓reduceDIte]
    rw [← hlen]; exact idxOf_lt (hmem _)
  have htrans_eq : ∀ j < 27, f (j + 1) = f j ^^^ (1 <<< trans j) := by
    intro j hj
    simp only [trans, hj, ↓reduceDIte, f]
    exact encodeOrd_adj_step hmem _ _ _ _ (hcStep_spec ⟨j, hj⟩).1 (hcStep_spec ⟨j, hj⟩).2
  have hapart : ∀ j₁ j₂, j₁ + 1 < j₂ → j₂ ≤ 27 → (forb6 (f j₁)).testBit (f j₂) = false := by
    intro j₁ j₂ hgap hj₂
    apply Bool.eq_false_iff.mpr
    intro htb
    have hcases := (testBit_forb6 (hlt j₁ (by omega)) (hlt j₂ hj₂)).mp htb
    rcases hcases with heq | h0 | h1 | h2 | h3 | h4 | h5
    · have := hinj j₂ j₁ hj₂ (by omega) heq; omega
    · have hadj : Adj (p (ix j₁)) (p (ix j₂)) :=
        (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨0, by omega, h0⟩
      have := (hp.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this; omega
    · have hadj : Adj (p (ix j₁)) (p (ix j₂)) :=
        (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨1, by omega, h1⟩
      have := (hp.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this; omega
    · have hadj : Adj (p (ix j₁)) (p (ix j₂)) :=
        (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨2, by omega, h2⟩
      have := (hp.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this; omega
    · have hadj : Adj (p (ix j₁)) (p (ix j₂)) :=
        (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨3, by omega, h3⟩
      have := (hp.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this; omega
    · have hadj : Adj (p (ix j₁)) (p (ix j₂)) :=
        (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨4, by omega, h4⟩
      have := (hp.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this; omega
    · have hadj : Adj (p (ix j₁)) (p (ix j₂)) :=
        (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨5, by omega, h5⟩
      have := (hp.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this; omega
  have hf0 : f 0 = 0 := encodeOrd_self _
  have htrans_seq_el : ∀ j (hj : j < seq.length), idxOf ord seq[j] = trans j := by
    intro j hj
    have hj27 : j < 27 := by omega
    simp only [trans, hj27, ↓reduceDIte, seq, List.getElem_ofFn]
  have htrans_seq : ∀ j, (if hj : j < seq.length then idxOf ord seq[j] else 0) = trans j := by
    intro j
    by_cases hj : j < seq.length
    · rw [dite_eq_left hj, htrans_seq_el j hj]
    · have hj27 : ¬ j < 27 := by omega
      simp only [hj, hj27, ↓reduceDIte, trans]
  have htr0 : trans 0 = 0 := by
    have ⟨_, h2⟩ := foldl_pushNew_length_eq seq 0 (by omega)
    rw [show canonOrder seq = ord from rfl, htrans_seq_el 0 (by omega)] at h2
    simp [firstOrder] at h2; omega
  have htr1 : trans 1 = 1 := by
    have ⟨h1, h2⟩ := foldl_pushNew_length_eq seq 1 (by omega)
    rw [show canonOrder seq = ord from rfl, htrans_seq_el 1 (by omega)] at h2
    have hne01 : trans 1 ≠ 0 := by
      intro h0
      have hf2 : f 2 = 0 := by
        rw [htrans_eq 1 (by omega), h0, htrans_eq 0 (by omega), htr0, hf0]; decide
      have := hinj 2 0 (by omega) (by omega) (hf2.trans hf0.symm); omega
    have hlen1 : (firstOrder (seq.take 1)).length = 1 := by
      rw [h1]; simp [List.range_succ, show canonOrder seq = ord from rfl, htrans_seq 0, htr0]
    omega
  have hf1 : f 1 = 1 := by rw [htrans_eq 0 (by omega), htr0, hf0]; decide
  have hf2 : f 2 = 3 := by rw [htrans_eq 1 (by omega), htr1, hf1]; decide
  have hcanon : ∀ j, 2 ≤ j → j < 27 →
      trans j ≤ (List.range (j - 2)).foldl (fun a t => if trans (2 + t) == a then a + 1 else a) 2 := by
    intro j hj2 hj27
    have ⟨h1, h2⟩ := foldl_pushNew_length_eq seq j (by omega)
    rw [show canonOrder seq = ord from rfl, htrans_seq_el j (by omega)] at h2
    rw [h1] at h2
    have hfn_trans :
        (fun a i => if (if hi : i < seq.length then idxOf (canonOrder seq) seq[i] else 0) == a then a + 1 else a) =
        (fun a i => if trans i == a then a + 1 else a) := by
      funext a i
      have hti := htrans_seq i
      change (if (if hi : i < seq.length then idxOf ord seq[i] else 0) == a then a + 1 else a) = _
      rw [hti]
    have hfold_trans : (List.range j).foldl
        (fun a i => if (if hi : i < seq.length then idxOf (canonOrder seq) seq[i] else 0) == a then a + 1 else a) 0 =
        (List.range j).foldl (fun a i => if trans i == a then a + 1 else a) 0 := by
      rw [hfn_trans]
    rw [hfold_trans] at h2
    have hsplit : List.range j = [0, 1] ++ (List.range (j - 2)).map (fun t => 2 + t) := by
      have hj : j = 2 + (j - 2) := by omega
      conv_lhs => rw [hj]
      rw [List.range_add]
      rfl
    rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil,
        htr0, htr1, List.foldl_map] at h2
    simpa using h2
  exact href f trans hlt hinj htrans_lt htrans_eq hapart hf0 hf1 hf2 hcanon


/-! ### Exact `n = 6` coil reduction (`CoilUpperBound 6 26`) -/

private lemma coil_delete_last {k : Nat} {c : Fin (k + 3) → Fin 6 → Bool}
    (hc : IsCoil c) : IsSnake (fun i : Fin (k + 2) => c (i.castLE (by omega))) := by
  constructor
  · intro i j h
    exact Fin.ext (congrArg (fun t : Fin (k + 3) => t.val) (hc.2.1 h))
  · intro i j
    rw [hc.2.2]
    have hi : i.val + 1 < k + 3 := by omega
    have hj : j.val + 1 < k + 3 := by omega
    simp [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

private lemma odd_parity_step (g : Nat → Bool) (k : Nat)
    (step : ∀ i < 2 * k, g (i + 1) = !(g i)) : g (2 * k) = g 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, step _ (by omega),
      step _ (by omega), Bool.not_not, ih (fun i hi => step i (by omega))]

private lemma no_odd_coil6 {m : Nat} (k : Nat) (hm : m = 2 * k + 1)
    (c : Fin m → Fin 6 → Bool) (hc : IsCoil c) : False := by
  let ord := List.finRange 6
  have hnd : ord.Nodup := List.nodup_finRange 6
  have hmem : ∀ x : Fin 6, x ∈ ord := List.mem_finRange
  have hlen : ord.length = 6 := List.length_finRange
  let ix (i : Nat) : Fin m := ⟨min i (2 * k), by omega⟩
  have hix : ∀ i ≤ 2 * k, (ix i).val = i := fun i hi => Nat.min_eq_left hi
  let g (i : Nat) : Bool := isOddV (encodeOrd ord (c (ix 0)) (c (ix i)))
  have hflip : ∀ u v : Fin 6 → Bool, Adj u v →
      isOddV (encodeOrd ord (c (ix 0)) v) = !isOddV (encodeOrd ord (c (ix 0)) u) := by
    intro u v huv
    obtain ⟨j, hj, heq⟩ := (encodeOrd_adj_iff hnd hmem hlen (c (ix 0)) u v).mp huv
    rw [heq, isOddV_xor_pow2 (encodeOrd_lt64 hmem hlen _ _) hj]
  have hstep : ∀ i < 2 * k, g (i + 1) = !g i := by
    intro i hi
    apply hflip
    apply (hc.2.2 _ _).mpr
    exact Or.inl (by rw [hix _ (by omega), hix _ (by omega), Nat.mod_eq_of_lt (by omega)])
  have hclose : g 0 = !g (2 * k) := by
    apply hflip
    apply (hc.2.2 _ _).mpr
    exact Or.inl (by rw [hix _ le_rfl, hix 0 (by omega), ← hm, Nat.mod_self])
  rw [odd_parity_step g k hstep] at hclose
  cases h : g 0 <;> simp [h] at hclose

private lemma idxOf_prefix_exact {ord pre : List (Fin 6)} (hpre : pre <+: ord)
    {i : Nat} (hi : i < pre.length) (hnd : pre.Nodup) :
    idxOf ord pre[i] = i := by
  have hmem : pre[i] ∈ pre := List.getElem_mem hi
  rw [idxOf_prefix hpre hmem]
  clear hpre ord hmem
  induction pre generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp [idxOf]
    | succ i' =>
      have hi' : i' < t.length := by simpa using hi
      have hne : a ≠ t[i']'hi' := fun h => hnd.1 (h ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, idxOf, hne, ↓reduceIte]
      rw [ih hi' hnd.2]

private lemma encodeOrd_flip_spec {ord : List (Fin 6)} (hmem : ∀ c, c ∈ ord)
    (origin u v : Fin 6 → Bool) (coord : Fin 6)
    (hspec : ∀ x, v x = if x = coord then !u x else u x) :
    encodeOrd ord origin v = encodeOrd ord origin u ^^^ (1 <<< idxOf ord coord) := by
  apply encodeOrd_adj_step hmem origin u v coord
  · rw [hspec coord]; simp
  · intro x hx; rw [hspec x]; simp [hx]

/-- Reduce `CoilUpperBound 6 26` (given `UpperBound 6 26`) to refuting canonical
length-28 coils with `f 27 = 2, f 0 = 0, f 1 = 1, f 2 = 5` and `f 26 ∈ {6, 10}`. -/
public theorem coil_six_28_of_certs
    (hsnake : UpperBound 6 26)
    (href6 : ∀ (f trans : Nat → Nat),
      (∀ j ≤ 27, f j < 64) →
      (∀ j₁ j₂, j₁ ≤ 27 → j₂ ≤ 27 → f j₁ = f j₂ → j₁ = j₂) →
      (∀ j < 24, trans j < 6) →
      (∀ j < 24, f (j + 1) = f j ^^^ (1 <<< trans j)) →
      (∀ j₁ j₂, j₁ + 1 < j₂ → j₂ ≤ 27 → ¬(j₁ = 0 ∧ j₂ = 27) → (forb6 (f j₁)).testBit (f j₂) = false) →
      f 27 = 2 → f 0 = 0 → f 1 = 1 → f 2 = 5 → f 26 = 6 →
      (∀ j, 2 ≤ j → j < 24 →
        trans j ≤ (List.range (j - 2)).foldl (fun a t => if trans (2 + t) == a then a + 1 else a) 3) →
      False)
    (href10 : ∀ (f trans : Nat → Nat),
      (∀ j ≤ 27, f j < 64) →
      (∀ j₁ j₂, j₁ ≤ 27 → j₂ ≤ 27 → f j₁ = f j₂ → j₁ = j₂) →
      (∀ j < 24, trans j < 6) →
      (∀ j < 24, f (j + 1) = f j ^^^ (1 <<< trans j)) →
      (∀ j₁ j₂, j₁ + 1 < j₂ → j₂ ≤ 27 → ¬(j₁ = 0 ∧ j₂ = 27) → (forb6 (f j₁)).testBit (f j₂) = false) →
      (∃ k < 6, f 25 = f 24 ^^^ (1 <<< k)) →
      (∃ k < 6, f 25 = f 26 ^^^ (1 <<< k)) →
      f 27 = 2 → f 0 = 0 → f 1 = 1 → f 2 = 5 → f 26 = 10 →
      (∀ j, 2 ≤ j → j < 24 →
        trans j ≤ (List.range (j - 2)).foldl (fun a t => if trans (2 + t) == a then a + 1 else a) 4) →
      False) :
    CoilUpperBound 6 26 := by
  intro m c hc
  by_contra hgt
  have hm3 : 3 ≤ m := hc.1
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  have hle28 : r + 1 ≤ 26 := hsnake (r + 1) _ (coil_delete_last hc)
  have hm27_or_28 : r + 3 = 27 ∨ r + 3 = 28 := by omega
  rcases hm27_or_28 with hm27 | hm28
  · exact no_odd_coil6 13 (by omega) c hc
  · have hr25 : r = 25 := by omega
    subst hr25
    let ix (j : Nat) : Fin 28 := ⟨min j 27, by omega⟩
    have hix : ∀ j ≤ 27, (ix j).val = j := fun j hj => Nat.min_eq_left hj
    have hadj_step : ∀ j < 27, Adj (c (ix j)) (c (ix (j + 1))) := by
      intro j hj
      apply (hc.2.2 _ _).mpr
      exact Or.inl (by rw [hix j (by omega), hix (j + 1) (by omega), Nat.mod_eq_of_lt (by omega)])
    have hadj_close : Adj (c (ix 0)) (c (ix 27)) := by
      apply (hc.2.2 _ _).mpr
      exact Or.inr (by rw [hix 0 (by omega), hix 27 (by omega)])
    have hdiff_step : ∀ j < 27, ∃ coord : Fin 6, ∀ x, c (ix (j + 1)) x = if x = coord then !c (ix j) x else c (ix j) x := by
      intro j hj
      obtain ⟨coord, hne, heq⟩ := adj_iff_unique_diff.mp (hadj_step j hj)
      refine ⟨coord, fun x => ?_⟩
      by_cases hx : x = coord
      · subst hx; simp only [↓reduceIte]; cases h1 : c (ix j) x <;> cases h2 : c (ix (j + 1)) x <;> first | rfl | (rw [h1, h2] at hne; exact absurd rfl hne)
      · simp only [hx, ↓reduceIte]; exact (heq x hx).symm
    have hdiff_close : ∃ coord : Fin 6, ∀ x, c (ix 27) x = if x = coord then !c (ix 0) x else c (ix 0) x := by
      obtain ⟨coord, hne, heq⟩ := adj_iff_unique_diff.mp hadj_close
      refine ⟨coord, fun x => ?_⟩
      by_cases hx : x = coord
      · subst hx; simp only [↓reduceIte]; cases h1 : c (ix 0) x <;> cases h2 : c (ix 27) x <;> first | rfl | (rw [h1, h2] at hne; exact absurd rfl hne)
      · simp only [hx, ↓reduceIte]; exact (heq x hx).symm
    let tr (j : Nat) : Fin 6 := if hj : j < 27 then Classical.choose (hdiff_step j hj) else 0
    have htr_spec : ∀ j (hj : j < 27) x,
        c (ix (j + 1)) x = if x = tr j then !c (ix j) x else c (ix j) x := by
      intro j hj
      simp only [tr, hj, ↓reduceDIte]
      exact Classical.choose_spec (hdiff_step j hj)
    let t0 : Fin 6 := tr 0
    let t1 : Fin 6 := Classical.choose hdiff_close
    have ht1_spec : ∀ x, c (ix 27) x = if x = t1 then !c (ix 0) x else c (ix 0) x :=
      Classical.choose_spec hdiff_close
    let t2 : Fin 6 := tr 1
    let t3 : Fin 6 := tr 26
    have ht3_spec : ∀ x, c (ix 26) x = if x = t3 then !c (ix 27) x else c (ix 27) x := by
      intro x
      have h : c (ix 27) x = if x = t3 then !c (ix 26) x else c (ix 26) x := htr_spec 26 (by omega) x
      by_cases hx : x = t3
      · subst hx; simp only [↓reduceIte] at h ⊢; rw [h, Bool.not_not]
      · simp only [hx, ↓reduceIte] at h ⊢; exact h.symm
    have ht1_ne_t0 : t1 ≠ t0 := by
      intro h
      have heq : c (ix 27) = c (ix 1) := by
        funext x; rw [ht1_spec x, htr_spec 0 (by omega) x, h]
      have := hc.2.1 heq
      have hv := congrArg Fin.val this
      rw [hix 27 (by omega), hix 1 (by omega)] at hv; omega
    have ht0_spec : ∀ x, c (ix 1) x = if x = t0 then !c (ix 0) x else c (ix 0) x := htr_spec 0 (by omega)
    have ht2_spec : ∀ x, c (ix 2) x = if x = t2 then !c (ix 1) x else c (ix 1) x := htr_spec 1 (by omega)
    have ht2_ne_t0 : t2 ≠ t0 := by
      intro h
      have heq : c (ix 2) = c (ix 0) := by
        funext x; rw [ht2_spec x, ht0_spec x, h]
        split <;> simp
      have := hc.2.1 heq
      have hv := congrArg Fin.val this
      rw [hix 2 (by omega), hix 0 (by omega)] at hv; omega
    have ht2_ne_t1 : t2 ≠ t1 := by
      intro h
      have hadj : Adj (c (ix 27)) (c (ix 2)) := by
        apply adj_iff_unique_diff.mpr
        refine ⟨t0, ?_, ?_⟩
        · rw [ht1_spec t0, ht2_spec t0, ht0_spec t0]
          simp [ht1_ne_t0.symm, ht2_ne_t0.symm]
        · intro x hx
          rw [ht1_spec x, ht2_spec x, ht0_spec x, h]
          simp [hx]
      have := (hc.2.2 _ _).mp hadj
      rw [hix 27 (by omega), hix 2 (by omega)] at this; omega
    have ht3_ne_t1 : t3 ≠ t1 := by
      intro h
      have heq : c (ix 26) = c (ix 0) := by
        funext x; rw [ht3_spec x, ht1_spec x, h]; split <;> simp
      have := hc.2.1 heq
      have hv := congrArg Fin.val this
      rw [hix 26 (by omega), hix 0 (by omega)] at hv; omega
    have ht3_ne_t0 : t3 ≠ t0 := by
      intro h
      have hadj : Adj (c (ix 1)) (c (ix 26)) := by
        apply adj_iff_unique_diff.mpr
        refine ⟨t1, ?_, ?_⟩
        · rw [ht3_spec t1, ht1_spec t1, ht0_spec t1]
          simp [ht3_ne_t1.symm, ht1_ne_t0]
        · intro x hx
          rw [ht3_spec x, ht1_spec x, ht0_spec x, h]
          simp [hx]
      have := (hc.2.2 _ _).mp hadj
      rw [hix 1 (by omega), hix 26 (by omega)] at this; omega
    have hbuild : ∀ (pre : List (Fin 6)), pre.Nodup →
        let seq := pre ++ List.ofFn (fun i : Fin 22 => tr (i.val + 2))
        let ord := canonOrder seq
        let f (j : Nat) : Nat := encodeOrd ord (c (ix 0)) (c (ix j))
        let trans (j : Nat) : Nat := if j < 27 then idxOf ord (tr j) else 0
        (∀ j ≤ 27, f j < 64) ∧
        (∀ j₁ j₂, j₁ ≤ 27 → j₂ ≤ 27 → f j₁ = f j₂ → j₁ = j₂) ∧
        (∀ j < 24, trans j < 6) ∧
        (∀ j < 24, f (j + 1) = f j ^^^ (1 <<< trans j)) ∧
        (∀ j₁ j₂, j₁ + 1 < j₂ → j₂ ≤ 27 → ¬(j₁ = 0 ∧ j₂ = 27) → (forb6 (f j₁)).testBit (f j₂) = false) ∧
        (∃ k < 6, f 25 = f 24 ^^^ (1 <<< k)) ∧
        (∃ k < 6, f 25 = f 26 ^^^ (1 <<< k)) ∧
        (pre <+: ord) ∧
        (∀ j, 2 ≤ j → j < 24 →
          trans j ≤ (List.range (j - 2)).foldl (fun a t => if trans (2 + t) == a then a + 1 else a) pre.length) := by
      intro pre hpre_nd
      let tail22 := List.ofFn (fun i : Fin 22 => tr (i.val + 2))
      let seq := pre ++ tail22
      let ord := canonOrder seq
      have hnd : ord.Nodup := nodup_canonOrder seq
      have hmem : ∀ x : Fin 6, x ∈ ord := mem_canonOrder seq
      have hlen : ord.length = 6 := length_canonOrder seq
      let f (j : Nat) : Nat := encodeOrd ord (c (ix 0)) (c (ix j))
      let trans (j : Nat) : Nat := if j < 27 then idxOf ord (tr j) else 0
      have hpre_fo : firstOrder pre = pre := by
        have : ∀ (l acc : List (Fin 6)), (acc ++ l).Nodup → l.foldl pushNew acc = acc ++ l := by
          intro l
          induction l with
          | nil => intro acc _; simp
          | cons a t ih =>
            intro acc hnd_al
            rw [List.foldl_cons]
            have ha_notin : a ∉ acc := by
              intro hma
              rw [List.nodup_append] at hnd_al
              exact hnd_al.2.2 a hma a (List.mem_cons_self ..) rfl
            have hstep_p : pushNew acc a = acc ++ [a] := by unfold pushNew; simp [ha_notin]
            rw [hstep_p]
            have hnd_next : ((acc ++ [a]) ++ t).Nodup := by simpa [List.append_assoc] using hnd_al
            simpa [List.append_assoc] using ih (acc ++ [a]) hnd_next
        unfold firstOrder; simpa using this pre [] (by simpa using hpre_nd)
      have hpre_pref : pre <+: ord := by
        rw [← hpre_fo]
        unfold ord canonOrder firstOrder
        have : seq ++ List.finRange 6 = pre ++ (tail22 ++ List.finRange 6) := by
          simp [seq, List.append_assoc]
        rw [this, List.foldl_append]
        exact isPrefix_foldl_pushNew _ _
      have hlt : ∀ j ≤ 27, f j < 64 := fun j _ => encodeOrd_lt64 hmem hlen _ _
      have hinj : ∀ j₁ j₂, j₁ ≤ 27 → j₂ ≤ 27 → f j₁ = f j₂ → j₁ = j₂ := by
        intro j₁ j₂ hj₁ hj₂ heq
        have hc_eq := encodeOrd_inj hmem (c (ix 0)) _ _ heq
        have hfin := hc.2.1 hc_eq
        have hv := congrArg Fin.val hfin
        rw [hix j₁ hj₁, hix j₂ hj₂] at hv; exact hv
      have htrans_lt : ∀ j < 24, trans j < 6 := by
        intro j hj
        have hj27 : j < 27 := by omega
        simp only [trans, hj27, ↓reduceIte]
        have := idxOf_lt (hmem (tr j)); omega
      have htrans_eq : ∀ j < 24, f (j + 1) = f j ^^^ (1 <<< trans j) := by
        intro j hj
        have hj27 : j < 27 := by omega
        simp only [trans, hj27, ↓reduceIte]
        exact encodeOrd_flip_spec hmem (c (ix 0)) (c (ix j)) (c (ix (j + 1))) (tr j) (htr_spec j hj27)
      have hapart : ∀ j₁ j₂, j₁ + 1 < j₂ → j₂ ≤ 27 → ¬(j₁ = 0 ∧ j₂ = 27) →
          (forb6 (f j₁)).testBit (f j₂) = false := by
        intro j₁ j₂ hgap hj₂ hnot027
        apply Bool.eq_false_iff.mpr
        intro htb
        rcases (testBit_forb6 (hlt j₁ (by omega)) (hlt j₂ hj₂)).mp htb with
          heq | h0 | h1 | h2 | h3 | h4 | h5
        · have := hinj j₂ j₁ hj₂ (by omega) heq; omega
        · have hadj : Adj (c (ix j₁)) (c (ix j₂)) :=
            (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨0, by omega, h0⟩
          have := (hc.2.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this
          rcases this with h | h <;> omega
        · have hadj : Adj (c (ix j₁)) (c (ix j₂)) :=
            (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨1, by omega, h1⟩
          have := (hc.2.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this
          rcases this with h | h <;> omega
        · have hadj : Adj (c (ix j₁)) (c (ix j₂)) :=
            (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨2, by omega, h2⟩
          have := (hc.2.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this
          rcases this with h | h <;> omega
        · have hadj : Adj (c (ix j₁)) (c (ix j₂)) :=
            (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨3, by omega, h3⟩
          have := (hc.2.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this
          rcases this with h | h <;> omega
        · have hadj : Adj (c (ix j₁)) (c (ix j₂)) :=
            (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨4, by omega, h4⟩
          have := (hc.2.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this
          rcases this with h | h <;> omega
        · have hadj : Adj (c (ix j₁)) (c (ix j₂)) :=
            (encodeOrd_adj_iff hnd hmem hlen _ _ _).mpr ⟨5, by omega, h5⟩
          have := (hc.2.2 _ _).mp hadj; rw [hix j₁ (by omega), hix j₂ hj₂] at this
          rcases this with h | h <;> omega
      have h24_25 : ∃ k < 6, f 25 = f 24 ^^^ (1 <<< k) :=
        (encodeOrd_adj_iff hnd hmem hlen _ _ _).mp (hadj_step 24 (by omega))
      have h26_25 : ∃ k < 6, f 25 = f 26 ^^^ (1 <<< k) := by
        have hadj : Adj (c (ix 26)) (c (ix 25)) := by
          apply (hc.2.2 _ _).mpr
          exact Or.inr (by rw [hix 26 (by omega), hix 25 (by omega)])
        exact (encodeOrd_adj_iff hnd hmem hlen _ _ _).mp hadj
      have hcanon : ∀ j, 2 ≤ j → j < 24 →
          trans j ≤ (List.range (j - 2)).foldl (fun a t => if trans (2 + t) == a then a + 1 else a) pre.length := by
        intro j hj2 hj24
        have hseq_len : seq.length = pre.length + 22 := by simp [seq, tail22]
        have hidx_pos : pre.length + (j - 2) < seq.length := by omega
        have ⟨h1, h2⟩ := foldl_pushNew_length_eq seq (pre.length + (j - 2)) hidx_pos
        have hseq_el : seq[pre.length + (j - 2)] = tr j := by
          simp only [seq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            tail22, List.getElem_ofFn]
          congr 1; omega
        have htrans_el : idxOf ord seq[pre.length + (j - 2)] = trans j := by
          rw [hseq_el]; simp [trans, show j < 27 by omega]
        rw [show canonOrder seq = ord from rfl, htrans_el] at h2
        have hfo_pre : (firstOrder (seq.take pre.length)).length = pre.length := by
          have : seq.take pre.length = pre := by simp [seq]
          rw [this, hpre_fo]
        have ⟨h1_pre, _⟩ := foldl_pushNew_length_eq seq pre.length (by omega)
        have hsplit : List.range (pre.length + (j - 2)) =
            List.range pre.length ++ (List.range (j - 2)).map (fun t => pre.length + t) :=
          List.range_add
        rw [h1, hsplit, List.foldl_append, ← h1_pre, hfo_pre, List.foldl_map] at h2
        have hfn_eq : (fun a t => if (if hi : pre.length + t < seq.length then
              idxOf (canonOrder seq) seq[pre.length + t] else 0) == a then a + 1 else a) =
            (fun a t => if (if hi : pre.length + t < seq.length then
              trans (2 + t) else 0) == a then a + 1 else a) := by
          funext a t
          by_cases ht : pre.length + t < seq.length
          · have hel : seq[pre.length + t] = tr (2 + t) := by
              simp only [seq, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                tail22, List.getElem_ofFn]
              congr 1; omega
            have h2t : 2 + t < 27 := by omega
            simp only [ht, ↓reduceDIte, show canonOrder seq = ord from rfl, hel, trans, h2t, ↓reduceIte]
          · simp only [ht, ↓reduceDIte]
        rw [hfn_eq] at h2
        have hfold_in : ∀ (l : List Nat) (init : Nat), (∀ t ∈ l, t < 22) →
            l.foldl (fun a t => if (if hi : pre.length + t < seq.length then trans (2 + t) else 0) == a then a + 1 else a) init =
            l.foldl (fun a t => if trans (2 + t) == a then a + 1 else a) init := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons x xs ihl =>
            intro init hall
            have hx : pre.length + x < seq.length := by have := hall x (List.mem_cons_self ..); omega
            simp only [List.foldl_cons, hx, ↓reduceDIte]
            exact ihl _ (fun y hy => hall y (List.mem_cons_of_mem _ hy))
        rw [hfold_in (List.range (j - 2)) pre.length (fun t ht => by have := List.mem_range.mp ht; omega)] at h2
        exact h2
      exact ⟨hlt, hinj, htrans_lt, htrans_eq, hapart, h24_25, h26_25, hpre_pref, hcanon⟩
    by_cases ht32 : t3 = t2
    · have hnd3 : ([t0, t1, t2] : List (Fin 6)).Nodup := by
        simp [ht1_ne_t0.symm, ht2_ne_t0.symm, ht2_ne_t1.symm]
      obtain ⟨hlt, hinj, htrans_lt, htrans_eq, hapart, _, _, hpre, hcanon⟩ := hbuild [t0, t1, t2] hnd3
      let seq := [t0, t1, t2] ++ List.ofFn (fun i : Fin 22 => tr (i.val + 2))
      let ord := canonOrder seq
      have hmem : ∀ x : Fin 6, x ∈ ord := mem_canonOrder seq
      have hi0 : idxOf ord t0 = 0 := idxOf_prefix_exact hpre (i := 0) (by simp) hnd3
      have hi1 : idxOf ord t1 = 1 := idxOf_prefix_exact hpre (i := 1) (by simp) hnd3
      have hi2 : idxOf ord t2 = 2 := idxOf_prefix_exact hpre (i := 2) (by simp) hnd3
      have hf0 : encodeOrd ord (c (ix 0)) (c (ix 0)) = 0 := encodeOrd_self _
      have hf1 : encodeOrd ord (c (ix 0)) (c (ix 1)) = 1 := by
        rw [encodeOrd_flip_spec hmem (c (ix 0)) (c (ix 0)) (c (ix 1)) t0 (htr_spec 0 (by omega)), hf0, hi0]; decide
      have hf27 : encodeOrd ord (c (ix 0)) (c (ix 27)) = 2 := by
        rw [encodeOrd_flip_spec hmem (c (ix 0)) (c (ix 0)) (c (ix 27)) t1 ht1_spec, hf0, hi1]; decide
      have hf2 : encodeOrd ord (c (ix 0)) (c (ix 2)) = 5 := by
        rw [encodeOrd_flip_spec hmem (c (ix 0)) (c (ix 1)) (c (ix 2)) t2 (htr_spec 1 (by omega)), hf1, hi2]; decide
      have hf26 : encodeOrd ord (c (ix 0)) (c (ix 26)) = 6 := by
        rw [encodeOrd_flip_spec hmem (c (ix 0)) (c (ix 27)) (c (ix 26)) t3 ht3_spec, hf27, ht32, hi2]; decide
      exact href6 _ _ hlt hinj htrans_lt htrans_eq hapart hf27 hf0 hf1 hf2 hf26 hcanon
    · have hnd4 : ([t0, t1, t2, t3] : List (Fin 6)).Nodup := by
        simp [ht1_ne_t0.symm, ht2_ne_t0.symm, ht2_ne_t1.symm, ht3_ne_t0.symm, ht3_ne_t1.symm, Ne.symm ht32]
      obtain ⟨hlt, hinj, htrans_lt, htrans_eq, hapart, h24_25, h26_25, hpre, hcanon⟩ := hbuild [t0, t1, t2, t3] hnd4
      let seq := [t0, t1, t2, t3] ++ List.ofFn (fun i : Fin 22 => tr (i.val + 2))
      let ord := canonOrder seq
      have hmem : ∀ x : Fin 6, x ∈ ord := mem_canonOrder seq
      have hi0 : idxOf ord t0 = 0 := idxOf_prefix_exact hpre (i := 0) (by simp) hnd4
      have hi1 : idxOf ord t1 = 1 := idxOf_prefix_exact hpre (i := 1) (by simp) hnd4
      have hi2 : idxOf ord t2 = 2 := idxOf_prefix_exact hpre (i := 2) (by simp) hnd4
      have hi3 : idxOf ord t3 = 3 := idxOf_prefix_exact hpre (i := 3) (by simp) hnd4
      have hf0 : encodeOrd ord (c (ix 0)) (c (ix 0)) = 0 := encodeOrd_self _
      have hf1 : encodeOrd ord (c (ix 0)) (c (ix 1)) = 1 := by
        rw [encodeOrd_flip_spec hmem (c (ix 0)) (c (ix 0)) (c (ix 1)) t0 (htr_spec 0 (by omega)), hf0, hi0]; decide
      have hf27 : encodeOrd ord (c (ix 0)) (c (ix 27)) = 2 := by
        rw [encodeOrd_flip_spec hmem (c (ix 0)) (c (ix 0)) (c (ix 27)) t1 ht1_spec, hf0, hi1]; decide
      have hf2 : encodeOrd ord (c (ix 0)) (c (ix 2)) = 5 := by
        rw [encodeOrd_flip_spec hmem (c (ix 0)) (c (ix 1)) (c (ix 2)) t2 (htr_spec 1 (by omega)), hf1, hi2]; decide
      have hf26 : encodeOrd ord (c (ix 0)) (c (ix 26)) = 10 := by
        rw [encodeOrd_flip_spec hmem (c (ix 0)) (c (ix 27)) (c (ix 26)) t3 ht3_spec, hf27, hi3]; decide
      exact href10 _ _ hlt hinj htrans_lt htrans_eq hapart h24_25 h26_25 hf27 hf0 hf1 hf2 hf26 hcanon

end LeapsInBounds.Proofs.SnakeSixSearch
