module

public import LeapsInBounds.Proofs.HypercubeShell
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
Sharpened 3-leaf star (`K_{1,3}`) bound and universal 34-pattern `P_8` kernel
verification in `Q_7 ↪ Q_n`, yielding the heavy-neighbor inequality (`zemor_c5_star`):
- Coils (`n ≥ 7`, `|S| > 10`): `|S| ≤ 8 * ∑_{m=0}^{M*} m y_m`
- Snakes (`n ≥ 7`, `1 ≤ L`): `|S| ≤ 8 * ∑_{m=0}^{M*} m y_m + 7`
where `M* = (3n - 3) / 4`.
-/

namespace LeapsInBounds.Proofs.HypercubeShell

open SnakeInTheBox Finset
open scoped Classical

/-- Heavy-neighbor threshold `M* = ⌊(3n - 3) / 4⌋`. -/
@[expose] public def mStar (n : Nat) : Nat := (3 * n - 3) / 4

/-! ### Part 1: Sharpened 3-leaf star complement-degree bound (`∑ s(u_r) ≤ 3n - 3`) -/

namespace CubeSubgraph

variable {n : Nat} (G : CubeSubgraph n)

/-- Any 3-leaf star `{u0; flip u0 i1, flip u0 i2, flip u0 i3} ⊆ Y` in `Q_n` (`n ≥ 3`)
satisfies `s(u0) + s(u1) + s(u2) + s(u3) ≤ 3n - 3`. -/
public theorem threeLeafStar_sum_le (hn : 3 ≤ n) {u0 : Fin n → Bool} {i1 i2 i3 : Fin n}
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (hu0 : u0 ∈ G.Y) (hu1 : flip u0 i1 ∈ G.Y) (hu2 : flip u0 i2 ∈ G.Y) (hu3 : flip u0 i3 ∈ G.Y) :
    G.sDeg u0 + G.sDeg (flip u0 i1) + G.sDeg (flip u0 i2) + G.sDeg (flip u0 i3) ≤ 3 * n - 3 := by
  let u1 := flip u0 i1
  let u2 := flip u0 i2
  let u3 := flip u0 i3
  let Istar : Finset (Fin n) := {i1, i2, i3}
  have hIstar_card : Istar.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have hdeg_sum : ∀ v : Fin n → Bool, G.sDeg v = ∑ j : Fin n, if flip v j ∈ G.S then 1 else 0 := by
    intro v; unfold sDeg; rw [Finset.card_filter]
  rw [hdeg_sum u0, hdeg_sum u1, hdeg_sum u2, hdeg_sum u3,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hite_le1 : ∀ (P : Prop) [Decidable P], (if P then (1 : Nat) else 0) ≤ 1 := fun P _ => by split <;> omega
  have hpt : ∀ j : Fin n,
      (if flip u0 j ∈ G.S then 1 else 0) + (if flip u1 j ∈ G.S then 1 else 0) +
      (if flip u2 j ∈ G.S then 1 else 0) + (if flip u3 j ∈ G.S then 1 else 0) ≤
      (if j ∈ Istar then 2 else 3) := by
    intro j
    by_cases hj : j ∈ Istar
    · simp only [hj, ↓reduceIte]
      simp only [Istar, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj1 | hj2 | hj3
      · subst hj1
        have h0 : flip u0 j ∉ G.S := G.mem_Y.mp hu1
        have h1 : flip u1 j ∉ G.S := by rw [show flip u1 j = u0 from flip_self u0 j]; exact G.mem_Y.mp hu0
        have hb2 := hite_le1 (flip u2 j ∈ G.S); have hb3 := hite_le1 (flip u3 j ∈ G.S)
        simp only [h0, h1, ↓reduceIte]; omega
      · subst hj2
        have h0 : flip u0 j ∉ G.S := G.mem_Y.mp hu2
        have h2 : flip u2 j ∉ G.S := by rw [show flip u2 j = u0 from flip_self u0 j]; exact G.mem_Y.mp hu0
        have hb1 := hite_le1 (flip u1 j ∈ G.S); have hb3 := hite_le1 (flip u3 j ∈ G.S)
        simp only [h0, h2, ↓reduceIte]; omega
      · subst hj3
        have h0 : flip u0 j ∉ G.S := G.mem_Y.mp hu3
        have h3 : flip u3 j ∉ G.S := by rw [show flip u3 j = u0 from flip_self u0 j]; exact G.mem_Y.mp hu0
        have hb1 := hite_le1 (flip u1 j ∈ G.S); have hb2 := hite_le1 (flip u2 j ∈ G.S)
        simp only [h0, h3, ↓reduceIte]; omega
    · simp only [hj, ↓reduceIte]
      by_contra hgt
      have hb0 := hite_le1 (flip u0 j ∈ G.S)
      have hb1 := hite_le1 (flip u1 j ∈ G.S)
      have hb2 := hite_le1 (flip u2 j ∈ G.S)
      have hb3 := hite_le1 (flip u3 j ∈ G.S)
      have ha0 : flip u0 j ∈ G.S := by by_contra h; simp only [h, ↓reduceIte] at hgt; omega
      have ha1 : flip u1 j ∈ G.S := by by_contra h; simp only [h, ↓reduceIte] at hgt; omega
      have ha2 : flip u2 j ∈ G.S := by by_contra h; simp only [h, ↓reduceIte] at hgt; omega
      have ha3 : flip u3 j ∈ G.S := by by_contra h; simp only [h, ↓reduceIte] at hgt; omega
      have hsub : ({i1, i2, i3} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k => flip (flip u0 j) k ∈ G.S) := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hk with rfl | rfl | rfl
        · rw [flip_comm]; exact ha1
        · rw [flip_comm]; exact ha2
        · rw [flip_comm]; exact ha3
      have hc := Finset.card_le_card hsub
      change Istar.card ≤ G.sDeg (flip u0 j) at hc
      have hle2 := G.sDeg_le_two_of_mem_S ha0
      omega
  calc _ ≤ ∑ j : Fin n, (if j ∈ Istar then 2 else 3) := Finset.sum_le_sum (fun j _ => hpt j)
    _ = 3 * n - 3 := by
      have hsplit : ∑ j : Fin n, (if j ∈ Istar then 2 else 3) + ∑ j : Fin n, (if j ∈ Istar then 1 else 0) = 3 * n := by
        rw [← Finset.sum_add_distrib]
        have h3 : ∀ j : Fin n, (if j ∈ Istar then 2 else 3) + (if j ∈ Istar then 1 else 0) = 3 := by
          intro j; split <;> rfl
        rw [Finset.sum_congr rfl (fun j _ => h3 j), Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm]
      have hcnt : ∑ j : Fin n, (if j ∈ Istar then 1 else 0) = 3 := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hIstar_card]
      omega

/-- Pigeonhole corollary: at least one vertex of a 3-leaf star in `Y` has `sDeg ≤ mStar n`. -/
public lemma threeLeafStar_exists_le_mStar (hn : 3 ≤ n) {u0 : Fin n → Bool} {i1 i2 i3 : Fin n}
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (hu0 : u0 ∈ G.Y) (hu1 : flip u0 i1 ∈ G.Y) (hu2 : flip u0 i2 ∈ G.Y) (hu3 : flip u0 i3 ∈ G.Y) :
    ∃ u : Fin n → Bool, (u = u0 ∨ u = flip u0 i1 ∨ u = flip u0 i2 ∨ u = flip u0 i3) ∧
      u ∈ G.Y ∧ G.sDeg u ≤ mStar n := by
  have hsum := G.threeLeafStar_sum_le hn h12 h13 h23 hu0 hu1 hu2 hu3
  unfold mStar
  by_cases h0 : G.sDeg u0 ≤ (3 * n - 3) / 4
  · exact ⟨u0, Or.inl rfl, hu0, h0⟩
  · by_cases h1 : G.sDeg (flip u0 i1) ≤ (3 * n - 3) / 4
    · exact ⟨flip u0 i1, Or.inr (Or.inl rfl), hu1, h1⟩
    · by_cases h2 : G.sDeg (flip u0 i2) ≤ (3 * n - 3) / 4
      · exact ⟨flip u0 i2, Or.inr (Or.inr (Or.inl rfl)), hu2, h2⟩
      · exact ⟨flip u0 i3, Or.inr (Or.inr (Or.inr rfl)), hu3, by omega⟩

end CubeSubgraph

/-! ### Part 2: Pure-kernel 34-pattern `P_8` verification in `Q_7` -/

/-- Exact adjacency in `Q_7`: `u ^^^ v` is a power of 2 in `{1, 2, 4, 8, 16, 32, 64}`. -/
private def adj7 (u v : Nat) : Bool :=
  let d := u ^^^ v
  d == 1 || d == 2 || d == 4 || d == 8 || d == 16 || d == 32 || d == 64

private lemma adj7_iff_exists {u v : Nat} (_hu : u < 128) (_hv : v < 128) :
    adj7 u v = true ↔ ∃ r : Fin 7, v = u ^^^ (1 <<< r.val) := by
  unfold adj7
  constructor
  · intro h
    have hcases : u ^^^ v = 1 ∨ u ^^^ v = 2 ∨ u ^^^ v = 4 ∨ u ^^^ v = 8 ∨
        u ^^^ v = 16 ∨ u ^^^ v = 32 ∨ u ^^^ v = 64 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at h; tauto
    rcases hcases with hd | hd | hd | hd | hd | hd | hd
    · refine ⟨⟨0, by omega⟩, ?_⟩; change v = u ^^^ 1; rw [← hd, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · refine ⟨⟨1, by omega⟩, ?_⟩; change v = u ^^^ 2; rw [← hd, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · refine ⟨⟨2, by omega⟩, ?_⟩; change v = u ^^^ 4; rw [← hd, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · refine ⟨⟨3, by omega⟩, ?_⟩; change v = u ^^^ 8; rw [← hd, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · refine ⟨⟨4, by omega⟩, ?_⟩; change v = u ^^^ 16; rw [← hd, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · refine ⟨⟨5, by omega⟩, ?_⟩; change v = u ^^^ 32; rw [← hd, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · refine ⟨⟨6, by omega⟩, ?_⟩; change v = u ^^^ 64; rw [← hd, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rintro ⟨r, rfl⟩
    have : u ^^^ (u ^^^ (1 <<< r.val)) = 1 <<< r.val := by
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [this]
    have hr := r.isLt
    match r.val, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl

/-- Check whether `nxt` can extend the reversed induced path `vs = [v_k, ..., v_0]`. -/
private def isInducedNext (nxt : Nat) (vs : List Nat) : Bool :=
  vs.tail.all fun w => decide (w ≠ nxt) && !adj7 nxt w

/-- Bitmask of vertices in a list `L`. -/
private def listMask (L : List Nat) : Nat :=
  L.foldl (fun acc v => acc ||| (1 <<< v)) 0

/-- Bitmask of `Q_7`-neighbors of vertex `u`. -/
private def nbrMask7 (u : Nat) : Nat :=
  (1 <<< (u ^^^ 1)) ||| (1 <<< (u ^^^ 2)) ||| (1 <<< (u ^^^ 4)) |||
  (1 <<< (u ^^^ 8)) ||| (1 <<< (u ^^^ 16)) ||| (1 <<< (u ^^^ 32)) ||| (1 <<< (u ^^^ 64))

/-- Bitmask of `N_1(vs)` in `Q_7`. -/
private def n1Mask7 (vs : List Nat) : Nat :=
  vs.foldl (fun acc v => acc ||| nbrMask7 v) 0

/-- Check whether `u` has at least 3 neighbors in `yMask` (and `u` itself is in `yMask`). -/
private def isK13Center (yMask u : Nat) : Bool :=
  yMask.testBit u &&
    decide (((List.range 7).countP fun d => yMask.testBit (u ^^^ (1 <<< d))) ≥ 3)

/-- Check that a reversed 8-vertex path `vs = [v_7, ..., v_0]` forces a `K_{1,3}` in `N_1(vs) ∩ Y`
for every admissible induced external neighbor pair `(om1, op8)`. -/
private def isAdmPair (om1 op8 : Option Nat) : Bool :=
  match om1, op8 with
  | some a, some b => decide (a ≠ b) && !adj7 a b
  | _, _ => true

private def checkSingleP8Q7 (vs : List Nat) : Bool :=
  let v7 := vs.headD 0
  let v0 := vs.getLastD 0
  let pMask := listMask vs
  let n1 := n1Mask7 vs
  let baseY := (n1 ||| pMask) ^^^ pMask
  let cands := (List.range 128).filter fun u => baseY.testBit u
  let nb0 : List (Option Nat) :=
    none :: (((List.range 7).map fun d => v0 ^^^ (1 <<< d)).filter fun w =>
      !pMask.testBit w && vs.all (fun x => decide (x = v0) || !adj7 w x)).map some
  let nb7 : List (Option Nat) :=
    none :: (((List.range 7).map fun d => v7 ^^^ (1 <<< d)).filter fun w =>
      !pMask.testBit w && vs.all (fun x => decide (x = v7) || !adj7 w x)).map some
  nb0.all fun om1 =>
    nb7.all fun op8 =>
      if !isAdmPair om1 op8 then true
      else
        let rem1 := match om1 with | some a => 1 <<< a | none => 0
        let rem2 := match op8 with | some b => 1 <<< b | none => 0
        let rem := rem1 ||| rem2
        let yMask := (baseY ||| rem) ^^^ rem
        cands.any fun u => isK13Center yMask u

/-- Depth-first check over all canonical first-appearance 7-edge induced paths in `Q_7`. -/
private def checkP8DFS (rem : Nat) (maxNext : Nat) (vs : List Nat) : Bool :=
  match rem with
  | 0 => checkSingleP8Q7 vs
  | rem' + 1 =>
    (List.range (min maxNext 7)).all fun d =>
      let cur := vs.headD 0
      let nxt := cur ^^^ (1 <<< d)
      if isInducedNext nxt vs then
        checkP8DFS rem' (max maxNext (d + 2)) (nxt :: vs)
      else true

/-- Pure-kernel verification of all 34 canonical `P_8` patterns in `Q_7`. -/
private theorem checkP8DFS_true : checkP8DFS 7 1 [0] = true := by decide +kernel

/-! ### Soundness lemmas for bitmask helpers -/

private lemma getLastD_cons_of_ne_nil {α : Type} (x : α) {xs : List α} (hxs : xs ≠ []) (d : α) :
    (x :: xs).getLastD d = xs.getLastD d := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons y ys => rfl

private lemma getLastD_mem_of_ne_nil {α : Type} {xs : List α} (hxs : xs ≠ []) (d : α) :
    xs.getLastD d ∈ xs := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons y ys =>
      rw [getLastD_cons_of_ne_nil x (List.cons_ne_nil y ys)]
      exact List.mem_cons_of_mem x (ih (List.cons_ne_nil y ys))

private lemma testBit_diff_mask (a b u : Nat) :
    ((a ||| b) ^^^ b).testBit u = (a.testBit u && !b.testBit u) := by
  rw [Nat.testBit_xor, Nat.testBit_or]
  cases a.testBit u <;> cases b.testBit u <;> rfl

private lemma testBit_one_shiftLeft (a u : Nat) :
    (1 <<< a).testBit u = decide (a = u) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ u
  · simp only [ge_iff_le, h, decide_true, Bool.true_and]
    by_cases heq : a = u
    · subst heq; simp
    · have hpos : 1 ≤ u - a := by omega
      have h0 : (1 : Nat).testBit (u - a) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 2 ≤ 2 ^ (u - a) := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ (u - a) := Nat.pow_le_pow_right (by omega) hpos
        have : 1 / 2 ^ (u - a) = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      simp [heq, h0]
  · have hne : a ≠ u := by omega
    simp [h, hne]

private lemma testBit_foldl_or {α : Type} (f : α → Nat) (L : List α) (init u : Nat) :
    (L.foldl (fun acc x => acc ||| f x) init).testBit u =
      (init.testBit u || L.any (fun x => (f x).testBit u)) := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, Bool.or_assoc]

private lemma testBit_listMask (L : List Nat) (u : Nat) :
    (listMask L).testBit u = true ↔ u ∈ L := by
  unfold listMask
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, testBit_one_shiftLeft, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hu; exact ⟨u, hu, rfl⟩

private lemma testBit_nbrMask7 {v u : Nat} (hv : v < 128) (hu : u < 128) :
    (nbrMask7 v).testBit u = true ↔ adj7 v u = true := by
  unfold nbrMask7
  simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq]
  rw [adj7_iff_exists hv hu]
  constructor
  · rintro ((((((h | h) | h) | h) | h) | h) | h)
    · exact ⟨⟨0, by omega⟩, h.symm⟩
    · exact ⟨⟨1, by omega⟩, h.symm⟩
    · exact ⟨⟨2, by omega⟩, h.symm⟩
    · exact ⟨⟨3, by omega⟩, h.symm⟩
    · exact ⟨⟨4, by omega⟩, h.symm⟩
    · exact ⟨⟨5, by omega⟩, h.symm⟩
    · exact ⟨⟨6, by omega⟩, h.symm⟩
  · rintro ⟨r, rfl⟩
    have hr := r.isLt
    match r.val, hr with
    | 0, _ => left; left; left; left; left; left; rfl
    | 1, _ => left; left; left; left; left; right; rfl
    | 2, _ => left; left; left; left; right; rfl
    | 3, _ => left; left; left; right; rfl
    | 4, _ => left; left; right; rfl
    | 5, _ => left; right; rfl
    | 6, _ => right; rfl

private lemma testBit_n1Mask7 {L : List Nat} (hL : ∀ v ∈ L, v < 128) {u : Nat} (hu : u < 128) :
    (n1Mask7 L).testBit u = true ↔ ∃ v ∈ L, adj7 v u = true := by
  unfold n1Mask7
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, htb⟩; exact ⟨v, hv, (testBit_nbrMask7 (hL v hv) hu).mp htb⟩
  · rintro ⟨v, hv, hadj⟩; exact ⟨v, hv, (testBit_nbrMask7 (hL v hv) hu).mpr hadj⟩

private lemma xor_pow2_lt128 {u d : Nat} (hu : u < 128) (hd : d < 7) :
    u ^^^ (1 <<< d) < 128 := by
  have h1 : 1 <<< d < 128 := by
    match d, hd with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | 4, _ => decide
    | 5, _ => decide
    | 6, _ => decide
  exact Nat.xor_lt_two_pow (n := 7) hu h1

/-- Extract 3 distinct coordinates from `countP ≥ 3` over `List.range 7`. -/
private lemma exists_three_of_countP_ge3 (p : Nat → Bool)
    (h : (List.range 7).countP p ≥ 3) :
    ∃ r1 r2 r3 : Fin 7, r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧
      p r1.val = true ∧ p r2.val = true ∧ p r3.val = true := by
  let S := (Finset.univ : Finset (Fin 7)).filter fun r => p r.val = true
  have hcard : S.card = (List.range 7).countP p := by
    rw [List.countP_eq_length_filter]
    have h1 : S.card = ((List.range 7).filter p).length := by
      have hnd : ((List.range 7).filter p).Nodup := List.Nodup.filter p List.nodup_range
      rw [← List.toFinset_card_of_nodup hnd]
      apply Finset.card_bij (fun r _ => r.val)
      · intro r hr
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
        exact ⟨r.isLt, hr⟩
      · intro r₁ _ r₂ _ heq; exact Fin.ext heq
      · intro k hk
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
        exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
    exact h1
  have h3 : 2 < S.card := by omega
  obtain ⟨r1, hr1, r2, hr2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hpos : 0 < ((S.erase r1).erase r2).card := by
    have h2In : r2 ∈ S.erase r1 := Finset.mem_erase.mpr ⟨h12.symm, hr2⟩
    have := Finset.card_erase_add_one hr1
    have := Finset.card_erase_add_one h2In
    omega
  obtain ⟨r3, hr3⟩ := Finset.card_pos.mp hpos
  have h32 : r3 ≠ r2 := (Finset.mem_erase.mp hr3).1
  have h31 : r3 ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr3).2).1
  have hr3S : r3 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hr3).2).2
  exact ⟨r1, r2, r3, h12, h31.symm, h32.symm,
    (Finset.mem_filter.mp hr1).2, (Finset.mem_filter.mp hr2).2, (Finset.mem_filter.mp hr3S).2⟩

/-- Soundness of `checkSingleP8Q7`: yields a concrete `K_{1,3}` in `N_1(vs) \ (vs ∪ om1 ∪ op8)`. -/
private lemma checkSingleP8Q7_sound {vs : List Nat}
    (hcheck : checkSingleP8Q7 vs = true)
    (hvs : ∀ v ∈ vs, v < 128)
    {om1 op8 : Option Nat}
    (hom1 : ∀ a, om1 = some a → a < 128 ∧ adj7 (vs.getLastD 0) a = true ∧ a ∉ vs ∧
      ∀ x ∈ vs, x ≠ vs.getLastD 0 → adj7 a x = false)
    (hop8 : ∀ b, op8 = some b → b < 128 ∧ adj7 (vs.headD 0) b = true ∧ b ∉ vs ∧
      ∀ x ∈ vs, x ≠ vs.headD 0 → adj7 b x = false)
    (hadm : ∀ a b, om1 = some a → op8 = some b → a ≠ b ∧ adj7 a b = false) :
    ∃ u0 : Nat, ∃ r1 r2 r3 : Fin 7,
      u0 < 128 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧
      ∀ w ∈ [u0, u0 ^^^ (1 <<< r1.val), u0 ^^^ (1 <<< r2.val), u0 ^^^ (1 <<< r3.val)],
        w < 128 ∧ (∃ v ∈ vs, adj7 v w = true) ∧ w ∉ vs ∧ om1 ≠ some w ∧ op8 ≠ some w := by
  unfold checkSingleP8Q7 at hcheck
  dsimp only at hcheck
  set v7 := vs.headD 0
  set v0 := vs.getLastD 0
  set pMask := listMask vs
  set n1 := n1Mask7 vs
  set baseY := (n1 ||| pMask) ^^^ pMask
  set cands := (List.range 128).filter fun u => baseY.testBit u
  set nb0 : List (Option Nat) :=
    none :: (((List.range 7).map fun d => v0 ^^^ (1 <<< d)).filter fun w =>
      !pMask.testBit w && vs.all (fun x => decide (x = v0) || !adj7 w x)).map some
  set nb7 : List (Option Nat) :=
    none :: (((List.range 7).map fun d => v7 ^^^ (1 <<< d)).filter fun w =>
      !pMask.testBit w && vs.all (fun x => decide (x = v7) || !adj7 w x)).map some
  have hv0lt : v0 < 128 := by
    by_cases hne : vs = []
    · simp [v0, hne]
    · exact hvs _ (getLastD_mem_of_ne_nil hne 0)
  have hv7lt : v7 < 128 := by
    cases h : vs with
    | nil => simp [v7, h]
    | cons x xs =>
      have : v7 = x := by simp [v7, h]
      rw [this]; exact hvs x (by simp [h])
  have hom1_mem : om1 ∈ nb0 := by
    cases om1 with
    | none => simp [nb0]
    | some a =>
      have ⟨halt, hadj, hnot, hnonadj⟩ := hom1 a rfl
      obtain ⟨r, hr⟩ := (adj7_iff_exists hv0lt halt).mp hadj
      simp only [nb0, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range]
      right
      refine ⟨a, ⟨⟨r.val, r.isLt, hr.symm⟩, ?_⟩, rfl⟩
      have hp : pMask.testBit a = false := by
        by_contra htb; simp only [Bool.not_eq_false] at htb
        exact hnot ((testBit_listMask vs a).mp htb)
      have hall : vs.all (fun x => decide (x = v0) || !adj7 a x) = true := by
        rw [List.all_eq_true]
        intro x hx
        by_cases hxv : x = v0
        · simp [hxv]
        · simp [hxv, hnonadj x hx hxv]
      simp [hp, hall]
  have hop8_mem : op8 ∈ nb7 := by
    cases op8 with
    | none => simp [nb7]
    | some b =>
      have ⟨hblt, hadj, hnot, hnonadj⟩ := hop8 b rfl
      obtain ⟨r, hr⟩ := (adj7_iff_exists hv7lt hblt).mp hadj
      simp only [nb7, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range]
      right
      refine ⟨b, ⟨⟨r.val, r.isLt, hr.symm⟩, ?_⟩, rfl⟩
      have hp : pMask.testBit b = false := by
        by_contra htb; simp only [Bool.not_eq_false] at htb
        exact hnot ((testBit_listMask vs b).mp htb)
      have hall : vs.all (fun x => decide (x = v7) || !adj7 b x) = true := by
        rw [List.all_eq_true]
        intro x hx
        by_cases hxv : x = v7
        · simp [hxv]
        · simp [hxv, hnonadj x hx hxv]
      simp [hp, hall]
  have h1 := List.all_eq_true.mp hcheck om1 hom1_mem
  have h2 := List.all_eq_true.mp h1 op8 hop8_mem
  have hadm_true : isAdmPair om1 op8 = true := by
    cases om1 with
    | none => rfl
    | some a =>
      cases op8 with
      | none => rfl
      | some b =>
        have ⟨hne, hna⟩ := hadm a b rfl rfl
        simp [isAdmPair, hne, hna]
  simp only [hadm_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
  obtain ⟨u0, hu0_cand, hu0_k13⟩ := List.any_eq_true.mp h2
  have hu0_lt : u0 < 128 := by
    simp only [cands, List.mem_filter, List.mem_range] at hu0_cand
    exact hu0_cand.1
  set rem1 := match om1 with | some a => 1 <<< a | none => 0
  set rem2 := match op8 with | some b => 1 <<< b | none => 0
  set rem := rem1 ||| rem2
  set yMask := (baseY ||| rem) ^^^ rem
  unfold isK13Center at hu0_k13
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hu0_k13
  obtain ⟨r1, r2, r3, h12, h13, h23, hr1, hr2, hr3⟩ := exists_three_of_countP_ge3 _ hu0_k13.2
  have hyMask_mem : ∀ w : Nat, w < 128 → yMask.testBit w = true →
      (∃ v ∈ vs, adj7 v w = true) ∧ w ∉ vs ∧ om1 ≠ some w ∧ op8 ≠ some w := by
    intro w hwlt htb
    simp only [yMask, baseY, rem, testBit_diff_mask, Bool.and_eq_true, Bool.not_eq_true',
      Nat.testBit_or, Bool.or_eq_false_iff] at htb
    refine ⟨(testBit_n1Mask7 hvs hwlt).mp htb.1.1, ?_, ?_, ?_⟩
    · intro hmem; have := (testBit_listMask vs w).mpr hmem; rw [this] at htb; simp at htb
    · intro hEq; subst hEq
      have : rem1.testBit w = true := by simp [rem1]
      rw [this] at htb; simp at htb
    · intro hEq; subst hEq
      have : rem2.testBit w = true := by simp [rem2]
      rw [this] at htb; simp at htb
  refine ⟨u0, r1, r2, r3, hu0_lt, h12, h13, h23, ?_⟩
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨hu0_lt, hyMask_mem w hu0_lt hu0_k13.1⟩
  · have hlt := xor_pow2_lt128 hu0_lt r1.isLt
    exact ⟨hlt, hyMask_mem _ hlt hr1⟩
  · have hlt := xor_pow2_lt128 hu0_lt r2.isLt
    exact ⟨hlt, hyMask_mem _ hlt hr2⟩
  · have hlt := xor_pow2_lt128 hu0_lt r3.isLt
    exact ⟨hlt, hyMask_mem _ hlt hr3⟩

/-- Walk along step list `ds` from reversed path `vs`, building the reversed path. -/
private def walkRev (vs : List Nat) : List Nat → List Nat
  | [] => vs
  | d :: ds => walkRev ((vs.headD 0 ^^^ (1 <<< d)) :: vs) ds

/-- Predicate that step list `ds` is canonical (first-appearance) and induced starting from `(maxNext, vs)`. -/
private def isValidCanonWalk (maxNext : Nat) (vs : List Nat) : List Nat → Prop
  | [] => True
  | d :: ds =>
      d < min maxNext 7 ∧
      isInducedNext (vs.headD 0 ^^^ (1 <<< d)) vs = true ∧
      isValidCanonWalk (max maxNext (d + 2)) ((vs.headD 0 ^^^ (1 <<< d)) :: vs) ds

private lemma checkP8DFS_walk_sound :
    ∀ (rem maxNext : Nat) (vs ds : List Nat),
      checkP8DFS rem maxNext vs = true →
      ds.length = rem →
      isValidCanonWalk maxNext vs ds →
      checkSingleP8Q7 (walkRev vs ds) = true := by
  intro rem
  induction rem with
  | zero =>
    intro maxNext vs ds hchk hlen _
    cases ds with
    | nil => exact hchk
    | cons _ _ => simp at hlen
  | succ rem' ih =>
    intro maxNext vs ds hchk hlen hval
    cases ds with
    | nil => simp at hlen
    | cons d ds' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hdlt, hind, hval'⟩ := hval
      simp only [checkP8DFS] at hchk
      have h1 := List.all_eq_true.mp hchk d (List.mem_range.mpr hdlt)
      simp only [hind, ↓reduceIte] at h1
      exact ih (max maxNext (d + 2)) ((vs.headD 0 ^^^ (1 <<< d)) :: vs) ds' h1 hlen hval'

/-! ### Part 3: Canonical coordinate embedding `Q_7 ↪ Q_n` (`n ≥ 7`) for any induced `P_8` -/

/-- Apply flips from a 7-bit mask `b : Nat` along 7 coordinates `φ : Fin 7 → Fin n`, starting at `v0`. -/
private def embedQ7 {n : Nat} (v0 : Fin n → Bool) (φ : Fin 7 → Fin n) (b : Nat) : Fin n → Bool :=
  (List.finRange 7).foldl (fun acc r => if b.testBit r.val then flip acc (φ r) else acc) v0

/-- Coordinate evaluation of `embedQ7`: for injective `φ`, flipping bit `r` flips coordinate `φ r`. -/
private lemma embedQ7_eval {n : Nat} (v0 : Fin n → Bool) {φ : Fin 7 → Fin n}
    (hφ : Function.Injective φ) (b : Nat) (j : Fin n) :
    embedQ7 v0 φ b j =
      if h : ∃ r : Fin 7, φ r = j then
        xor (v0 j) (b.testBit (Classical.choose h).val)
      else v0 j := by
  have hgen : ∀ (L : List (Fin 7)) (_hnd : L.Nodup) (acc : Fin n → Bool),
      (L.foldl (fun a r => if b.testBit r.val then flip a (φ r) else a) acc) j =
        if h : ∃ r ∈ L, φ r = j then
          xor (acc j) (b.testBit (Classical.choose h).val)
        else acc j := by
    intro L
    induction L with
    | nil => intro _ acc; simp
    | cons r0 rs ih =>
      intro hnd acc
      simp only [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      rw [ih hnd.2]
      by_cases hj : φ r0 = j
      · have hnot : ¬∃ r ∈ rs, φ r = j := by
          rintro ⟨r, hrs, hrj⟩; exact hnd.1 (hφ (hj.trans hrj.symm) ▸ hrs)
        have hex : ∃ r ∈ r0 :: rs, φ r = j := ⟨r0, List.mem_cons_self, hj⟩
        have hch : Classical.choose hex = r0 := hφ ((Classical.choose_spec hex).2.trans hj.symm)
        simp only [hnot, ↓reduceDIte, hex, hch]
        cases htb : b.testBit r0.val <;> simp [flip, hj]
      · by_cases hex' : ∃ r ∈ rs, φ r = j
        · have hex : ∃ r ∈ r0 :: rs, φ r = j := by
            obtain ⟨r, hrs, hrj⟩ := hex'; exact ⟨r, List.mem_cons_of_mem r0 hrs, hrj⟩
          have hch : Classical.choose hex = Classical.choose hex' :=
            hφ ((Classical.choose_spec hex).2.trans (Classical.choose_spec hex').2.symm)
          simp only [hex', ↓reduceDIte, hex, hch]
          cases htb : b.testBit r0.val <;> simp [flip, Ne.symm hj]
        · have hnot : ¬∃ r ∈ r0 :: rs, φ r = j := by
            rintro ⟨r, hr, hrj⟩
            rcases List.mem_cons.mp hr with rfl | hrs
            · exact hj hrj
            · exact hex' ⟨r, hrs, hrj⟩
          simp only [hex', hnot, ↓reduceDIte]
          cases htb : b.testBit r0.val <;> simp [flip, Ne.symm hj]
  rw [embedQ7, hgen (List.finRange 7) (List.nodup_finRange 7) v0]
  by_cases h : ∃ r : Fin 7, φ r = j
  · have h' : ∃ r ∈ List.finRange 7, φ r = j := by obtain ⟨r, hr⟩ := h; exact ⟨r, List.mem_finRange r, hr⟩
    have hch : Classical.choose h' = Classical.choose h :=
      hφ ((Classical.choose_spec h').2.trans (Classical.choose_spec h).symm)
    simp only [h, h', ↓reduceDIte, hch]
  · have h' : ¬∃ r ∈ List.finRange 7, φ r = j := by rintro ⟨r, _, hr⟩; exact h ⟨r, hr⟩
    simp only [h, h', ↓reduceDIte]

private lemma embedQ7_zero {n : Nat} (v0 : Fin n → Bool) {φ : Fin 7 → Fin n}
    (hφ : Function.Injective φ) : embedQ7 v0 φ 0 = v0 := by
  funext j; rw [embedQ7_eval v0 hφ]; split <;> simp

private lemma embedQ7_xor_bit {n : Nat} (v0 : Fin n → Bool) {φ : Fin 7 → Fin n}
    (hφ : Function.Injective φ) (b : Nat) (r : Fin 7) :
    embedQ7 v0 φ (b ^^^ (1 <<< r.val)) = flip (embedQ7 v0 φ b) (φ r) := by
  funext j
  rw [embedQ7_eval v0 hφ, flip, embedQ7_eval v0 hφ]
  by_cases hj : j = φ r
  · subst hj
    have hex : ∃ r' : Fin 7, φ r' = φ r := ⟨r, rfl⟩
    have hch : Classical.choose hex = r := hφ (Classical.choose_spec hex)
    simp only [hex, ↓reduceDIte, hch, ↓reduceIte, Nat.testBit_xor, testBit_one_shiftLeft, decide_true]
    cases v0 (φ r) <;> cases b.testBit r.val <;> rfl
  · simp only [hj, ↓reduceIte]
    by_cases hex : ∃ r' : Fin 7, φ r' = j
    · have hne : r ≠ Classical.choose hex := fun h => hj ((Classical.choose_spec hex).symm.trans (congrArg φ h.symm))
      have hnev : r.val ≠ (Classical.choose hex).val := fun h => hne (Fin.ext h)
      simp only [hex, ↓reduceDIte, Nat.testBit_xor, testBit_one_shiftLeft, hnev, decide_false, Bool.xor_false]
    · simp only [hex, ↓reduceDIte]

private lemma embedQ7_inj {n : Nat} (v0 : Fin n → Bool) {φ : Fin 7 → Fin n}
    (hφ : Function.Injective φ) {a b : Nat} (ha : a < 128) (hb : b < 128)
    (heq : embedQ7 v0 φ a = embedQ7 v0 φ b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · have h := congrFun heq (φ ⟨k, hk⟩)
    rw [embedQ7_eval v0 hφ, embedQ7_eval v0 hφ] at h
    have hex : ∃ r : Fin 7, φ r = φ ⟨k, hk⟩ := ⟨⟨k, hk⟩, rfl⟩
    have hch : Classical.choose hex = ⟨k, hk⟩ := hφ (Classical.choose_spec hex)
    simp only [hex, ↓reduceDIte, hch] at h
    cases hv : v0 (φ ⟨k, hk⟩) <;> simp [hv] at h <;> exact h
  · have hpow : 128 ≤ 2 ^ k := by
      calc 128 = 2 ^ 7 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

private lemma embedQ7_adj_iff {n : Nat} (v0 : Fin n → Bool) {φ : Fin 7 → Fin n}
    (hφ : Function.Injective φ) {a b : Nat} (ha : a < 128) (hb : b < 128) :
    Adj (embedQ7 v0 φ a) (embedQ7 v0 φ b) ↔ adj7 a b = true := by
  rw [adj7_iff_exists ha hb]
  constructor
  · intro hadj
    obtain ⟨j, hj⟩ := adj_iff_exists_flip.mp hadj
    have hj_rng : ∃ r : Fin 7, φ r = j := by
      by_contra hnot
      have h1 := congrFun hj j
      rw [embedQ7_eval v0 hφ, flip, embedQ7_eval v0 hφ] at h1
      simp only [hnot, ↓reduceDIte, ↓reduceIte] at h1
      cases v0 j <;> simp at h1
    obtain ⟨r, rfl⟩ := hj_rng
    refine ⟨r, ?_⟩
    apply embedQ7_inj v0 hφ hb (xor_pow2_lt128 ha r.isLt)
    rw [embedQ7_xor_bit v0 hφ, ← hj]
  · rintro ⟨r, rfl⟩
    rw [embedQ7_xor_bit v0 hφ]
    exact adj_flip _ _

/-- Canonical coordinate map `φ : Fin 7 → Fin n` and step indices `ds : List Nat` for `steps : Fin 7 → Fin n`. -/
private lemma exists_canon_embed {n : Nat} (hn : 7 ≤ n) (steps : Fin 7 → Fin n) :
    ∃ (φ : Fin 7 → Fin n) (ds : List Nat) (hds : ds.length = 7),
      Function.Injective φ ∧
      (∀ (k : Nat) (hk : k < 7), ∃ (hdk : ds[k]'(by omega) < 7), φ ⟨ds[k]'(by omega), hdk⟩ = steps ⟨k, hk⟩) ∧
      (∀ (k : Nat) (hk : k < 7),
        ds[k]'(by omega) < min ((ds.take k).foldl (fun m d => max m (d + 2)) 1) 7) := by
  let raw : List (Fin n) := List.ofFn steps
  have hraw_len : raw.length = 7 := List.length_ofFn
  let uniq : List (Fin n) := raw.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []
  have huniq_nd : uniq.Nodup := by
    have hgen : ∀ (L acc : List (Fin n)), acc.Nodup →
        (L.foldl (fun a x => if x ∈ a then a else a ++ [x]) acc).Nodup := by
      intro L
      induction L with
      | nil => intro acc h; exact h
      | cons x xs ih =>
        intro acc h
        simp only [List.foldl_cons]
        split
        · exact ih acc h
        · rename_i hnot
          apply ih
          rw [List.nodup_append]
          refine ⟨h, List.nodup_singleton x, ?_⟩
          intro a ha b hb heq
          simp only [List.mem_singleton] at hb
          subst hb; subst heq; exact hnot ha
    exact hgen raw [] List.nodup_nil
  have huniq_len : uniq.length ≤ 7 := by
    have hgen : ∀ (L acc : List (Fin n)),
        (L.foldl (fun a x => if x ∈ a then a else a ++ [x]) acc).length ≤ acc.length + L.length := by
      intro L
      induction L with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons]
        split
        · have := ih acc; omega
        · have := ih (acc ++ [x]); simp at this; omega
    have h1 := hgen raw []
    simp only [List.length_nil, Nat.zero_add, hraw_len] at h1
    exact h1
  let padPool : List (Fin n) := (List.finRange n).filter fun x => decide (x ∉ uniq)
  have hpad_nd : padPool.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have hpad_len : uniq.length + padPool.length = n := by
    have h1 : uniq.toFinset.card = uniq.length := List.toFinset_card_of_nodup huniq_nd
    have h2 : padPool.toFinset.card = padPool.length := List.toFinset_card_of_nodup hpad_nd
    have hdisj : Disjoint uniq.toFinset padPool.toFinset := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [padPool, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx2
      exact hx2.2 (List.mem_toFinset.mp hx1)
    have hunion : uniq.toFinset ∪ padPool.toFinset = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, padPool, List.mem_toFinset,
        List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact em (x ∈ uniq)
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin, h1, h2] at this
    exact this.symm
  let full : List (Fin n) := uniq ++ padPool.take (7 - uniq.length)
  have hfull_len : full.length = 7 := by
    simp only [full, List.length_append, List.length_take]
    omega
  have hfull_nd : full.Nodup := by
    rw [List.nodup_append]
    refine ⟨huniq_nd, List.Nodup.sublist (List.take_sublist _ _) hpad_nd, ?_⟩
    intro a ha b hb heq
    subst heq
    have hb' := List.mem_of_mem_take hb
    simp only [padPool, List.mem_filter, decide_eq_true_eq] at hb'
    exact hb'.2 ha
  let φ : Fin 7 → Fin n := fun r => full[r.val]'(by omega)
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hfull_nd).mp heq)
  let pref (k : Nat) : List (Fin n) :=
    (raw.take k).foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []
  have hpref_sub : ∀ k ≤ 7, ∃ suf : List (Fin n), uniq = pref k ++ suf := by
    intro k hk
    have hgen : ∀ (L acc : List (Fin n)),
        ∃ suf, L.foldl (fun a x => if x ∈ a then a else a ++ [x]) acc = acc ++ suf := by
      intro L
      induction L with
      | nil => intro acc; exact ⟨[], by simp⟩
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons]
        split
        · exact ih acc
        · obtain ⟨suf, hsuf⟩ := ih (acc ++ [x])
          exact ⟨x :: suf, by rw [hsuf, List.append_assoc]; rfl⟩
    have hfold : uniq = (raw.drop k).foldl (fun a x => if x ∈ a then a else a ++ [x]) (pref k) := by
      change raw.foldl _ [] = _
      rw [← List.foldl_append, List.take_append_drop]
    rw [hfold]
    exact hgen (raw.drop k) (pref k)
  have hpref_step : ∀ (k : Nat) (hk : k < 7),
      pref (k + 1) = if steps ⟨k, hk⟩ ∈ pref k then pref k else pref k ++ [steps ⟨k, hk⟩] := by
    intro k hk
    have htake : raw.take (k + 1) = raw.take k ++ [steps ⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      congr 1; congr 1
      exact List.getElem_ofFn (by rw [List.length_ofFn]; omega)
    simp only [pref, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
  let idxOf (k : Fin 7) : Nat := full.idxOf (steps k)
  let ds : List Nat := List.ofFn idxOf
  have hds_len : ds.length = 7 := List.length_ofFn
  have hmem_uniq : ∀ k : Fin 7, steps k ∈ uniq := by
    intro k
    obtain ⟨suf, hsuf⟩ := hpref_sub (k.val + 1) (by omega)
    rw [hsuf, List.mem_append]; left
    rw [hpref_step k.val k.isLt]
    split <;> simp_all
  have hmem_full : ∀ k : Fin 7, steps k ∈ full := fun k => List.mem_append_left _ (hmem_uniq k)
  have hidx_lt : ∀ k : Fin 7, idxOf k < 7 := by
    intro k
    have := List.idxOf_lt_length_of_mem (hmem_full k)
    change full.idxOf (steps k) < 7
    omega
  have hidx_get : ∀ k : Fin 7, φ ⟨idxOf k, hidx_lt k⟩ = steps k := by
    intro k
    simp only [φ, idxOf, List.getElem_idxOf]
  have hidx_pref_lt : ∀ k : Fin 7, idxOf k ≤ (pref k.val).length := by
    intro k
    obtain ⟨suf, hsuf⟩ := hpref_sub (k.val + 1) (by omega)
    have hmem1 : steps k ∈ pref (k.val + 1) := by
      rw [hpref_step k.val k.isLt]; split <;> simp_all
    have hfull_eq : full = pref (k.val + 1) ++ (suf ++ padPool.take (7 - uniq.length)) := by
      simp only [full, hsuf, List.append_assoc]
    have hidx_eq : idxOf k = (pref (k.val + 1)).idxOf (steps k) := by
      change full.idxOf (steps k) = _
      rw [hfull_eq, List.idxOf_append_of_mem hmem1]
    have hlt1 : (pref (k.val + 1)).idxOf (steps k) < (pref (k.val + 1)).length :=
      List.idxOf_lt_length_of_mem hmem1
    have hlen1 : (pref (k.val + 1)).length ≤ (pref k.val).length + 1 := by
      rw [hpref_step k.val k.isLt]; split <;> simp
    omega
  have hpref_len_le : ∀ k ≤ 7,
      (pref k).length + 1 ≤ (ds.take k).foldl (fun m d => max m (d + 2)) 1 := by
    intro k hk
    induction k with
    | zero => simp [pref]
    | succ k' ih =>
      have hk' : k' < 7 := by omega
      have htake : ds.take (k' + 1) = ds.take k' ++ [idxOf ⟨k', hk'⟩] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
        congr 1; congr 1
        exact List.getElem_ofFn (by rw [List.length_ofFn]; omega)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hpref_step k' hk']
      by_cases hm : steps ⟨k', hk'⟩ ∈ pref k'
      · simp only [hm, ↓reduceIte]
        have := ih (by omega); omega
      · simp only [hm, ↓reduceIte, List.length_append, List.length_singleton]
        obtain ⟨suf, hsuf⟩ := hpref_sub (k' + 1) (by omega)
        have hfull_eq : full = pref k' ++ (steps ⟨k', hk'⟩ :: (suf ++ padPool.take (7 - uniq.length))) := by
          have hp1 : pref (k' + 1) = pref k' ++ [steps ⟨k', hk'⟩] := by rw [hpref_step k' hk']; simp [hm]
          simp only [full, hsuf, hp1, List.append_assoc, List.cons_append, List.nil_append]
        have hidx_exact : idxOf ⟨k', hk'⟩ = (pref k').length := by
          change full.idxOf (steps ⟨k', hk'⟩) = (pref k').length
          rw [hfull_eq, List.idxOf_append_of_notMem hm, List.idxOf_cons_self, Nat.add_zero]
        omega
  refine ⟨φ, ds, hds_len, hφ_inj, ?_, ?_⟩
  · intro k hk
    have hget : ds[k]'(by omega) = idxOf ⟨k, hk⟩ := List.getElem_ofFn (by rw [List.length_ofFn]; omega)
    refine ⟨by rw [hget]; exact hidx_lt ⟨k, hk⟩, ?_⟩
    simp only [hget]; exact hidx_get ⟨k, hk⟩
  · intro k hk
    have hget : ds[k]'(by omega) = idxOf ⟨k, hk⟩ := List.getElem_ofFn (by rw [List.length_ofFn]; omega)
    rw [hget]
    have h1 := hidx_lt ⟨k, hk⟩
    have h2 : idxOf ⟨k, hk⟩ ≤ (pref k).length := hidx_pref_lt ⟨k, hk⟩
    have h3 := hpref_len_le k (by omega)
    omega

/-! ### Part 4: Every induced `P_8` subpath hits a low-`sDeg` complement vertex -/

private lemma walkRev_append (vs L₁ L₂ : List Nat) :
    walkRev vs (L₁ ++ L₂) = walkRev (walkRev vs L₁) L₂ := by
  induction L₁ generalizing vs with
  | nil => rfl
  | cons d ds ih => exact ih _

/-- Every induced `P_8` subpath `w : Fin 8 → Fin n → Bool` in `G.S` (`n ≥ 7`) whose external
`G.S`-neighbors of `w 0` and `w 7` do not create chords with `w 7`/`w 0` and (if both exist)
are distinct and non-adjacent has a vertex `w i` adjacent to some `u ∈ G.Y` with `G.sDeg u ≤ mStar n`. -/
private theorem p8_subpath_has_good {n : Nat} (G : CubeSubgraph n) (hn : 7 ≤ n)
    (w : Fin 8 → Fin n → Bool)
    (hw_S : ∀ i : Fin 8, w i ∈ G.S)
    (hw_adj : ∀ i : Fin 7, Adj (w i.castSucc) (w i.succ))
    (hw_ind : ∀ i j : Fin 8, i.val + 1 < j.val → w i ≠ w j ∧ ¬Adj (w i) (w j))
    (hw_ext0 : ∀ a : Fin n → Bool, a ∈ G.S → Adj (w 0) a → a ≠ w 1 → ¬Adj a (w 7))
    (hw_ext7 : ∀ b : Fin n → Bool, b ∈ G.S → Adj (w 7) b → b ≠ w 6 → ¬Adj b (w 0))
    (hw_ext : ∀ a b : Fin n → Bool,
      a ∈ G.S → Adj (w 0) a → a ≠ w 1 →
      b ∈ G.S → Adj (w 7) b → b ≠ w 6 →
      a ≠ b ∧ ¬Adj a b) :
    ∃ i : Fin 8, ∃ u : Fin n → Bool, u ∈ G.Y ∧ G.sDeg u ≤ mStar n ∧ Adj (w i) u := by
  let steps : Fin 7 → Fin n := fun i => Classical.choose (adj_iff_exists_flip.mp (hw_adj i))
  have hsteps : ∀ i : Fin 7, w i.succ = flip (w i.castSucc) (steps i) :=
    fun i => Classical.choose_spec (adj_iff_exists_flip.mp (hw_adj i))
  obtain ⟨φ, ds, hds_len, hφ_inj, hds_map, hds_canon⟩ := exists_canon_embed hn steps
  let b (i : Fin 8) : Nat := (ds.take i.val).foldl (fun acc d => acc ^^^ (1 <<< d)) 0
  have hb_step : ∀ (k : Nat) (hk : k < 7),
      b ⟨k + 1, by omega⟩ = b ⟨k, by omega⟩ ^^^ (1 <<< ds[k]'(by omega)) := by
    intro k hk
    simp only [b]
    have htake : ds.take (k + 1) = ds.take k ++ [ds[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hb_lt128 : ∀ i : Fin 8, b i < 128 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => simp [b]
    | succ k' ih =>
      rw [hb_step k' (by omega)]
      obtain ⟨hdk, _⟩ := hds_map k' (by omega)
      exact xor_pow2_lt128 (ih (by omega)) hdk
  have hb_embed : ∀ i : Fin 8, embedQ7 (w 0) φ (b i) = w i := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact embedQ7_zero (w 0) hφ_inj
    | succ k' ih =>
      rw [hb_step k' (by omega)]
      obtain ⟨hdk, hφeq⟩ := hds_map k' (by omega)
      have h1 : embedQ7 (w 0) φ (b ⟨k', by omega⟩ ^^^ (1 <<< (⟨ds[k']'(by omega), hdk⟩ : Fin 7).val)) =
          flip (embedQ7 (w 0) φ (b ⟨k', by omega⟩)) (φ ⟨ds[k']'(by omega), hdk⟩) :=
        embedQ7_xor_bit (w 0) hφ_inj _ _
      rw [h1, ih (by omega), hφeq]
      exact (hsteps ⟨k', by omega⟩).symm
  have hwalk_inv : ∀ (k : Nat) (hk : k ≤ 7),
      (walkRev [0] (ds.take k)).headD 0 = b ⟨k, by omega⟩ ∧
      (walkRev [0] (ds.take k)).getLastD 0 = 0 ∧
      (∀ x, x ∈ walkRev [0] (ds.take k) ↔ ∃ j : Fin 8, j.val ≤ k ∧ x = b j) ∧
      (∀ x, x ∈ (walkRev [0] (ds.take k)).tail ↔ ∃ j : Fin 8, j.val < k ∧ x = b j) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro x; simp only [List.take_zero, walkRev, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨0, le_rfl, rfl⟩
        · rintro ⟨j, hj, rfl⟩; have : j = 0 := Fin.ext (by omega); subst this; rfl
      · intro x; simp [walkRev]
    | succ k' ih =>
      obtain ⟨hhead, hlast, hmem, _⟩ := ih (by omega)
      have htake : ds.take (k' + 1) = ds.take k' ++ [ds[k']'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hwr : walkRev [0] (ds.take (k' + 1)) =
          b ⟨k' + 1, by omega⟩ :: walkRev [0] (ds.take k') := by
        rw [htake, walkRev_append]
        simp only [walkRev, hhead, hb_step k' (by omega)]
      rw [hwr]
      have hne : walkRev [0] (ds.take k') ≠ [] := by
        intro hemp
        have := (hmem (b 0)).mpr ⟨0, Nat.zero_le _, rfl⟩
        rw [hemp] at this; simp at this
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [getLastD_cons_of_ne_nil _ hne]; exact hlast
      · intro x
        simp only [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨⟨k' + 1, by omega⟩, le_rfl, rfl⟩
          · exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          by_cases heq : j.val = k' + 1
          · left; congr 1; exact Fin.ext heq
          · right; exact ⟨j, by omega, rfl⟩
      · intro x
        simp only [List.tail_cons, hmem]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
  have hvalid_drop : ∀ (t : Nat) (ht : t ≤ 7),
      isValidCanonWalk ((ds.take (7 - t)).foldl (fun m d => max m (d + 2)) 1)
        (walkRev [0] (ds.take (7 - t))) (ds.drop (7 - t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hdrop : ds.drop 7 = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [hdrop, isValidCanonWalk]
    | succ t' ih =>
      intro ht
      set k := 7 - (t' + 1) with hk_def
      have hk7 : k < 7 := by omega
      have hdrop : ds.drop k = ds[k]'(by omega) :: ds.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      rw [hdrop]
      simp only [isValidCanonWalk]
      obtain ⟨hhead, _, _, htail⟩ := hwalk_inv k (by omega)
      have hnext_eq : (walkRev [0] (ds.take k)).headD 0 ^^^ (1 <<< ds[k]'(by omega)) =
          b ⟨k + 1, by omega⟩ := by
        rw [hhead, hb_step k hk7]
      refine ⟨hds_canon k hk7, ?_, ?_⟩
      · rw [hnext_eq]
        unfold isInducedNext
        rw [List.all_eq_true]
        intro x hx
        obtain ⟨j, hjk, rfl⟩ := (htail x).mp hx
        have hlt_ind : j.val + 1 < (⟨k + 1, by omega⟩ : Fin 8).val := by dsimp only; omega
        have ⟨hneW, hnaW⟩ := hw_ind j ⟨k + 1, by omega⟩ hlt_ind
        have hneB : b j ≠ b ⟨k + 1, by omega⟩ := fun h =>
          hneW (by rw [← hb_embed j, ← hb_embed ⟨k + 1, by omega⟩, h])
        have hnaB : adj7 (b ⟨k + 1, by omega⟩) (b j) = false := by
          by_contra htrue
          simp only [Bool.not_eq_false] at htrue
          have hadj := (embedQ7_adj_iff (w 0) hφ_inj (hb_lt128 ⟨k + 1, by omega⟩) (hb_lt128 j)).mpr htrue
          rw [hb_embed, hb_embed] at hadj
          exact hnaW (adj_symm.mp hadj)
        simp [hneB, hnaB]
      · have hk1 : k + 1 = 7 - t' := by omega
        have htake1 : ds.take (k + 1) = ds.take k ++ [ds[k]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have hfold1 : (ds.take (k + 1)).foldl (fun m d => max m (d + 2)) 1 =
            max ((ds.take k).foldl (fun m d => max m (d + 2)) 1) (ds[k]'(by omega) + 2) := by
          rw [htake1, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hwr1 : walkRev [0] (ds.take (k + 1)) =
            ((walkRev [0] (ds.take k)).headD 0 ^^^ (1 <<< ds[k]'(by omega))) :: walkRev [0] (ds.take k) := by
          rw [htake1, walkRev_append]; rfl
        rw [← hfold1, ← hwr1, hk1]
        exact ih (by omega)
  have hvalid0 : isValidCanonWalk 1 [0] ds := by
    have h := hvalid_drop 7 le_rfl
    simpa [walkRev] using h
  have hchkSingle : checkSingleP8Q7 (walkRev [0] ds) = true :=
    checkP8DFS_walk_sound 7 1 [0] ds checkP8DFS_true hds_len hvalid0
  set vs := walkRev [0] ds
  have htake7 : ds.take 7 = ds := List.take_of_length_le (by omega)
  have hvs_head : vs.headD 0 = b 7 := by
    have := (hwalk_inv 7 le_rfl).1; rwa [htake7] at this
  have hvs_last : vs.getLastD 0 = 0 := by
    have := (hwalk_inv 7 le_rfl).2.1; rwa [htake7] at this
  have hvs_mem : ∀ x, x ∈ vs ↔ ∃ j : Fin 8, x = b j := by
    intro x
    have := (hwalk_inv 7 le_rfl).2.2.1 x
    rw [htake7] at this
    rw [this]
    constructor
    · rintro ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, by omega, rfl⟩
  have hvs_lt128 : ∀ v ∈ vs, v < 128 := by
    intro v hv; obtain ⟨j, rfl⟩ := (hvs_mem v).mp hv; exact hb_lt128 j
  let om1 : Option Nat :=
    if h : ∃ a : Nat, a < 128 ∧ embedQ7 (w 0) φ a ∈ G.S ∧ Adj (w 0) (embedQ7 (w 0) φ a) ∧ embedQ7 (w 0) φ a ≠ w 1
    then some (Classical.choose h) else none
  let op8 : Option Nat :=
    if h : ∃ c : Nat, c < 128 ∧ embedQ7 (w 0) φ c ∈ G.S ∧ Adj (w 7) (embedQ7 (w 0) φ c) ∧ embedQ7 (w 0) φ c ≠ w 6
    then some (Classical.choose h) else none
  have huniq_ext : ∀ (v u1 u2 u3 : Fin n → Bool),
      v ∈ G.S → u1 ∈ G.S → u2 ∈ G.S → u3 ∈ G.S →
      Adj v u1 → Adj v u2 → Adj v u3 → u1 ≠ u2 → u3 ≠ u1 → u3 = u2 := by
    intro v u1 u2 u3 hv hu1 hu2 hu3 ha1 ha2 ha3 h12 h31
    by_contra h32
    have hsub : ({u1, u2, u3} : Finset (Fin n → Bool)) ⊆ G.S.filter (Adj v) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu1, ha1⟩
      · exact Finset.mem_filter.mpr ⟨hu2, ha2⟩
      · exact Finset.mem_filter.mpr ⟨hu3, ha3⟩
    have hc3 : ({u1, u2, u3} : Finset (Fin n → Bool)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm h32)]
      simp [h12, Ne.symm h31]
    have hle := Finset.card_le_card hsub
    rw [hc3, card_adj_filter] at hle
    have h2 := G.sDeg_le_two_of_mem_S hv
    change 3 ≤ G.sDeg v at hle
    omega
  -- Helper: any vertex v ∈ G.S not in {w 0..w 7} cannot be adjacent to interior w j (1 ≤ j ≤ 6)
  have hnot_adj_interior : ∀ (v : Fin n → Bool), v ∈ G.S → (∀ j : Fin 8, v ≠ w j) →
      ∀ (j : Fin 8), 1 ≤ j.val → j.val ≤ 6 → ¬Adj v (w j) := by
    intro v hvS hvne j hj1 hj6 hadj
    let jm : Fin 8 := ⟨j.val - 1, by omega⟩
    let jp : Fin 8 := ⟨j.val + 1, by omega⟩
    have hne_nb : w jm ≠ w jp := (hw_ind jm jp (by dsimp [jm, jp]; omega)).1
    have ha1 : Adj (w j) (w jm) := by
      have h := hw_adj ⟨j.val - 1, by omega⟩
      have heq1 : (⟨j.val - 1, by omega⟩ : Fin 7).castSucc = jm := Fin.ext rfl
      have heq2 : (⟨j.val - 1, by omega⟩ : Fin 7).succ = j := Fin.ext (by dsimp; omega)
      rw [heq1, heq2] at h; exact adj_symm.mp h
    have ha2 : Adj (w j) (w jp) := by
      have h := hw_adj ⟨j.val, by omega⟩
      have heq1 : (⟨j.val, by omega⟩ : Fin 7).castSucc = j := Fin.ext rfl
      have heq2 : (⟨j.val, by omega⟩ : Fin 7).succ = jp := Fin.ext rfl
      rw [heq1, heq2] at h; exact h
    have heq := huniq_ext (w j) (w jm) (w jp) v
      (hw_S j) (hw_S jm) (hw_S jp) hvS ha1 ha2 (adj_symm.mp hadj) hne_nb (hvne jm)
    exact hvne jp heq
  have hom1_ok : ∀ a, om1 = some a → a < 128 ∧ adj7 (vs.getLastD 0) a = true ∧ a ∉ vs ∧
      ∀ x ∈ vs, x ≠ vs.getLastD 0 → adj7 a x = false := by
    intro a ha
    dsimp only [om1] at ha
    split at ha
    · rename_i hex
      have haeq : a = Classical.choose hex := (Option.some.inj ha).symm
      subst haeq
      have ⟨halt, haS, hadj, hne1⟩ := Classical.choose_spec hex
      have hne_all : ∀ j : Fin 8, embedQ7 (w 0) φ (Classical.choose hex) ≠ w j := by
        intro j heq; rw [heq] at hadj hne1
        by_cases hj0 : j.val = 0
        · have : j = 0 := Fin.ext hj0; subst this; exact adj_irrefl (w 0) hadj
        · by_cases hj1 : j.val = 1
          · have : j = 1 := Fin.ext hj1; subst this; exact hne1 rfl
          · exact (hw_ind 0 j (by omega)).2 hadj
      refine ⟨halt, ?_, ?_, ?_⟩
      · rw [hvs_last]
        exact (embedQ7_adj_iff (w 0) hφ_inj (by omega) halt).mp (by rwa [embedQ7_zero (w 0) hφ_inj])
      · intro hmem
        obtain ⟨j, hj⟩ := (hvs_mem _).mp hmem
        exact hne_all j (by rw [hj, hb_embed])
      · intro x hx hne0
        obtain ⟨j, rfl⟩ := (hvs_mem x).mp hx
        have hj0 : j.val ≠ 0 := by
          intro h0; apply hne0; rw [hvs_last]; have : j = 0 := Fin.ext h0; subst this; rfl
        by_contra htrue
        simp only [Bool.not_eq_false] at htrue
        have hadj_j := (embedQ7_adj_iff (w 0) hφ_inj halt (hb_lt128 j)).mpr htrue
        rw [hb_embed j] at hadj_j
        by_cases hj7 : j.val = 7
        · have : j = 7 := Fin.ext hj7; subst this
          exact hw_ext0 _ haS hadj hne1 hadj_j
        · exact hnot_adj_interior _ haS hne_all j (by omega) (by omega) hadj_j
    · cases ha
  have hop8_ok : ∀ c, op8 = some c → c < 128 ∧ adj7 (vs.headD 0) c = true ∧ c ∉ vs ∧
      ∀ x ∈ vs, x ≠ vs.headD 0 → adj7 c x = false := by
    intro c hc
    dsimp only [op8] at hc
    split at hc
    · rename_i hex
      have hceq : c = Classical.choose hex := (Option.some.inj hc).symm
      subst hceq
      have ⟨hclt, hcS, hadj, hne6⟩ := Classical.choose_spec hex
      have hne_all : ∀ j : Fin 8, embedQ7 (w 0) φ (Classical.choose hex) ≠ w j := by
        intro j heq; rw [heq] at hadj hne6
        by_cases hj7 : j.val = 7
        · have : j = 7 := Fin.ext hj7; subst this; exact adj_irrefl (w 7) hadj
        · by_cases hj6 : j.val = 6
          · have : j = 6 := Fin.ext hj6; subst this; exact hne6 rfl
          · exact (hw_ind j 7 (by omega)).2 (adj_symm.mp hadj)
      refine ⟨hclt, ?_, ?_, ?_⟩
      · rw [hvs_head]
        exact (embedQ7_adj_iff (w 0) hφ_inj (hb_lt128 7) hclt).mp (by rwa [hb_embed 7])
      · intro hmem
        obtain ⟨j, hj⟩ := (hvs_mem _).mp hmem
        exact hne_all j (by rw [hj, hb_embed])
      · intro x hx hne7
        obtain ⟨j, rfl⟩ := (hvs_mem x).mp hx
        have hj7 : j.val ≠ 7 := by
          intro h7; apply hne7; rw [hvs_head]; have : j = 7 := Fin.ext h7; subst this; rfl
        by_contra htrue
        simp only [Bool.not_eq_false] at htrue
        have hadj_j := (embedQ7_adj_iff (w 0) hφ_inj hclt (hb_lt128 j)).mpr htrue
        rw [hb_embed j] at hadj_j
        by_cases hj0 : j.val = 0
        · have : j = 0 := Fin.ext hj0; subst this
          exact hw_ext7 _ hcS hadj hne6 hadj_j
        · exact hnot_adj_interior _ hcS hne_all j (by omega) (by omega) hadj_j
    · cases hc
  have hadm_ok : ∀ a c, om1 = some a → op8 = some c → a ≠ c ∧ adj7 a c = false := by
    intro a c ha hc
    dsimp only [om1] at ha
    dsimp only [op8] at hc
    split at ha
    · rename_i hex1
      split at hc
      · rename_i hex2
        have haeq : a = Classical.choose hex1 := (Option.some.inj ha).symm
        have hceq : c = Classical.choose hex2 := (Option.some.inj hc).symm
        subst haeq; subst hceq
        have ⟨halt, haS, haAdj, haNe1⟩ := Classical.choose_spec hex1
        have ⟨hclt, hcS, hcAdj, hcNe6⟩ := Classical.choose_spec hex2
        have ⟨hne, hna⟩ := hw_ext _ _ haS haAdj haNe1 hcS hcAdj hcNe6
        refine ⟨fun h => hne (congrArg (embedQ7 (w 0) φ) h), ?_⟩
        by_contra htrue
        simp only [Bool.not_eq_false] at htrue
        exact hna ((embedQ7_adj_iff (w 0) hφ_inj halt hclt).mpr htrue)
      · cases hc
    · cases ha
  obtain ⟨u0, r1, r2, r3, hu0_lt, h12, h13, h23, hstar⟩ :=
    checkSingleP8Q7_sound hchkSingle hvs_lt128 hom1_ok hop8_ok hadm_ok
  have hstar_Y : ∀ x ∈ [u0, u0 ^^^ (1 <<< r1.val), u0 ^^^ (1 <<< r2.val), u0 ^^^ (1 <<< r3.val)],
      embedQ7 (w 0) φ x ∈ G.Y ∧ ∃ i : Fin 8, Adj (w i) (embedQ7 (w 0) φ x) := by
    intro x hx
    obtain ⟨hxlt, ⟨v, hv_vs, hadj_vx⟩, hx_not_vs, hx_ne_om1, hx_ne_op8⟩ := hstar x hx
    obtain ⟨i, rfl⟩ := (hvs_mem v).mp hv_vs
    have hadj_wi : Adj (w i) (embedQ7 (w 0) φ x) := by
      rw [← hb_embed i]
      exact (embedQ7_adj_iff (w 0) hφ_inj (hb_lt128 i) hxlt).mpr hadj_vx
    have hne_all : ∀ j : Fin 8, embedQ7 (w 0) φ x ≠ w j := by
      intro j heq
      rw [← hb_embed j] at heq
      have hxj := embedQ7_inj (w 0) hφ_inj hxlt (hb_lt128 j) heq
      exact hx_not_vs ((hvs_mem x).mpr ⟨j, hxj⟩)
    refine ⟨?_, i, hadj_wi⟩
    rw [G.mem_Y]
    intro hxS
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0; subst hi
      have hex : ∃ a : Nat, a < 128 ∧ embedQ7 (w 0) φ a ∈ G.S ∧ Adj (w 0) (embedQ7 (w 0) φ a) ∧ embedQ7 (w 0) φ a ≠ w 1 :=
        ⟨x, hxlt, hxS, hadj_wi, hne_all 1⟩
      have hom1_some : om1 = some (Classical.choose hex) := by simp [om1, hex]
      have ⟨hclt, hcS, hcAdj, hcNe1⟩ := Classical.choose_spec hex
      have heq_vert : embedQ7 (w 0) φ x = embedQ7 (w 0) φ (Classical.choose hex) :=
        huniq_ext (w 0) (w 1) (embedQ7 (w 0) φ (Classical.choose hex)) (embedQ7 (w 0) φ x)
          (hw_S 0) (hw_S 1) hcS hxS (hw_adj 0) hcAdj hadj_wi hcNe1.symm (hne_all 1)
      have heq_nat : x = Classical.choose hex := embedQ7_inj (w 0) hφ_inj hxlt hclt heq_vert
      exact hx_ne_om1 (by rw [hom1_some, heq_nat])
    · by_cases hi7 : i.val = 7
      · have hi : i = 7 := Fin.ext hi7; subst hi
        have hex : ∃ c : Nat, c < 128 ∧ embedQ7 (w 0) φ c ∈ G.S ∧ Adj (w 7) (embedQ7 (w 0) φ c) ∧ embedQ7 (w 0) φ c ≠ w 6 :=
          ⟨x, hxlt, hxS, hadj_wi, hne_all 6⟩
        have hop8_some : op8 = some (Classical.choose hex) := by simp [op8, hex]
        have ⟨hclt, hcS, hcAdj, hcNe6⟩ := Classical.choose_spec hex
        have heq_vert : embedQ7 (w 0) φ x = embedQ7 (w 0) φ (Classical.choose hex) :=
          huniq_ext (w 7) (w 6) (embedQ7 (w 0) φ (Classical.choose hex)) (embedQ7 (w 0) φ x)
            (hw_S 7) (hw_S 6) hcS hxS (adj_symm.mp (hw_adj 6)) hcAdj hadj_wi hcNe6.symm (hne_all 6)
        have heq_nat : x = Classical.choose hex := embedQ7_inj (w 0) hφ_inj hxlt hclt heq_vert
        exact hx_ne_op8 (by rw [hop8_some, heq_nat])
      · exact hnot_adj_interior _ hxS hne_all i (by omega) (by omega) (adj_symm.mp hadj_wi)
  have hY0 := (hstar_Y u0 (by simp)).1
  have hY1 : flip (embedQ7 (w 0) φ u0) (φ r1) ∈ G.Y := by
    rw [← embedQ7_xor_bit (w 0) hφ_inj]; exact (hstar_Y _ (by simp)).1
  have hY2 : flip (embedQ7 (w 0) φ u0) (φ r2) ∈ G.Y := by
    rw [← embedQ7_xor_bit (w 0) hφ_inj]; exact (hstar_Y _ (by simp)).1
  have hY3 : flip (embedQ7 (w 0) φ u0) (φ r3) ∈ G.Y := by
    rw [← embedQ7_xor_bit (w 0) hφ_inj]; exact (hstar_Y _ (by simp)).1
  obtain ⟨u, hu_mem, huY, huDeg⟩ := G.threeLeafStar_exists_le_mStar (by omega)
    (fun h => h12 (hφ_inj h)) (fun h => h13 (hφ_inj h)) (fun h => h23 (hφ_inj h))
    hY0 hY1 hY2 hY3
  have ⟨i, hi_adj⟩ : ∃ i : Fin 8, Adj (w i) u := by
    rcases hu_mem with rfl | rfl | rfl | rfl
    · exact (hstar_Y u0 (by simp)).2
    · rw [← embedQ7_xor_bit (w 0) hφ_inj]; exact (hstar_Y _ (by simp)).2
    · rw [← embedQ7_xor_bit (w 0) hφ_inj]; exact (hstar_Y _ (by simp)).2
    · rw [← embedQ7_xor_bit (w 0) hφ_inj]; exact (hstar_Y _ (by simp)).2
  exact ⟨i, u, huY, huDeg, hi_adj⟩

/-! ### Part 5: Double counting (`zemor_c5_star_coil` and `zemor_c5_star_snake`) -/

private lemma add_mod_eq_ite {a b m : Nat} (ha : a < m) (hb : b < m) :
    (a + b) % m = if a + b < m then a + b else a + b - m := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have h : a + b = (a + b - m) + m := by omega
    conv_lhs => rw [h]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma sum_sDeg_good_eq {n : Nat} (G : CubeSubgraph n) :
    ∑ u ∈ G.Y.filter (fun u => G.sDeg u ≤ mStar n), G.sDeg u =
      ∑ k ∈ Finset.range (mStar n + 1), k * G.ym k := by
  have hmaps : ∀ u ∈ G.Y.filter (fun u => G.sDeg u ≤ mStar n), G.sDeg u ∈ Finset.range (mStar n + 1) := by
    intro u hu
    rw [Finset.mem_range]
    have := (Finset.mem_filter.mp hu).2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k hk
  have hkle : k ≤ mStar n := by rw [Finset.mem_range] at hk; omega
  have hfilt : (G.Y.filter (fun u => G.sDeg u ≤ mStar n)).filter (fun u => G.sDeg u = k) =
      G.Y.filter (fun u => G.sDeg u = k) := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨hu, rfl⟩
    · rintro ⟨hu, rfl⟩; exact ⟨⟨hu, hkle⟩, rfl⟩
  rw [hfilt]
  calc ∑ u ∈ G.Y.filter (fun u => G.sDeg u = k), G.sDeg u
      = ∑ _u ∈ G.Y.filter (fun u => G.sDeg u = k), k :=
        Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2)
    _ = (G.Y.filter (fun u => G.sDeg u = k)).card * k := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = k * G.ym k := by rw [Nat.mul_comm]; rfl

private lemma card_goodPos_le_sum_ym {n t : Nat} (G : CubeSubgraph n)
    (f : Fin t → Fin n → Bool) (hf_inj : Function.Injective f) (hf_img : Finset.univ.image f = G.S) :
    (Finset.univ.filter fun j : Fin t => ∃ u ∈ G.Y, G.sDeg u ≤ mStar n ∧ Adj (f j) u).card ≤
      ∑ k ∈ Finset.range (mStar n + 1), k * G.ym k := by
  let Good := G.Y.filter (fun u => G.sDeg u ≤ mStar n)
  let goodPos := Finset.univ.filter fun j : Fin t => ∃ u ∈ G.Y, G.sDeg u ≤ mStar n ∧ Adj (f j) u
  have h1 : goodPos.card ≤ ∑ j : Fin t, ∑ u ∈ Good, (if Adj (f j) u then 1 else 0) := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : ∃ u ∈ G.Y, G.sDeg u ≤ mStar n ∧ Adj (f j) u
    · simp only [hj, ↓reduceIte]
      obtain ⟨u0, hu0Y, hu0Deg, hu0Adj⟩ := hj
      have hu0G : u0 ∈ Good := Finset.mem_filter.mpr ⟨hu0Y, hu0Deg⟩
      calc 1 = (if Adj (f j) u0 then 1 else 0) := by simp [hu0Adj]
        _ ≤ ∑ u ∈ Good, (if Adj (f j) u then 1 else 0) :=
          Finset.single_le_sum (f := fun u => if Adj (f j) u then 1 else 0)
            (fun _ _ => Nat.zero_le _) hu0G
    · simp only [hj, ↓reduceIte]; exact Nat.zero_le _
  have h2 : ∑ j : Fin t, ∑ u ∈ Good, (if Adj (f j) u then 1 else 0) = ∑ u ∈ Good, G.sDeg u := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.card_filter]
    have hbij : (Finset.univ.filter fun j : Fin t => Adj (f j) u).card = (G.S.filter (Adj u)).card := by
      apply Finset.card_bij (fun j _ => f j)
      · intro j hj
        have hadj := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨?_, adj_symm.mp hadj⟩
        rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
      · intro j₁ _ j₂ _ heq; exact hf_inj heq
      · intro v hv
        have ⟨hvS, hvAdj⟩ := Finset.mem_filter.mp hv
        rw [← hf_img] at hvS
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvS
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm.mp hvAdj⟩, rfl⟩
    rw [hbij, card_adj_filter]; rfl
  rw [← sum_sDeg_good_eq G]
  exact h1.trans (le_of_eq h2)

/-- Heavy-neighbor star cut for coils (`n ≥ 7`, `m > 10`): `m ≤ 8 * ∑_{k=0}^{mStar n} k * y_k`. -/
public theorem zemor_c5_star_coil {n m : Nat} {c : Fin m → Fin n → Bool}
    (hc : IsCoil c) (hn : 7 ≤ n) (hm : 10 < m) :
    m ≤ 8 * ∑ k ∈ Finset.range (mStar n + 1), k * (CubeSubgraph.ofCoil hc).ym k := by
  let G := CubeSubgraph.ofCoil hc
  have hGS : G.S = Finset.univ.image c := CubeSubgraph.ofCoil_S hc
  let goodPos := Finset.univ.filter fun j : Fin m => ∃ u ∈ G.Y, G.sDeg u ≤ mStar n ∧ Adj (c j) u
  have hcyc_nonadj : ∀ (a b : Fin m),
      (a.val + 1) % m ≠ b.val → (b.val + 1) % m ≠ a.val → ¬Adj (c a) (c b) := by
    intro a b h1 h2 hadj
    rcases (hc.2.2 a b).mp hadj with h | h
    · exact h1 h
    · exact h2 h
  have hwin : ∀ k : Fin m, ∃ i : Fin 8, (⟨(k.val + i.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ goodPos := by
    intro k
    let idx (i : Fin 8) : Fin m := ⟨(k.val + i.val) % m, Nat.mod_lt _ (by omega)⟩
    let w (i : Fin 8) : Fin n → Bool := c (idx i)
    have hidx_step : ∀ i : Fin 7, ((idx i.castSucc).val + 1) % m = (idx i.succ).val := by
      intro i
      dsimp only [idx, Fin.val_castSucc, Fin.val_succ]
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hw_S : ∀ i : Fin 8, w i ∈ G.S := fun i => by rw [hGS]; exact Finset.mem_image_of_mem c (Finset.mem_univ _)
    have hw_adj : ∀ i : Fin 7, Adj (w i.castSucc) (w i.succ) :=
      fun i => (hc.2.2 _ _).mpr (Or.inl (hidx_step i))
    have hshift_ne : ∀ d₁ d₂ : Nat, d₁ < m → d₂ < m → d₁ ≠ d₂ → (k.val + d₁) % m ≠ (k.val + d₂) % m := by
      intro d₁ d₂ hd₁ hd₂ hne heq
      rw [add_mod_eq_ite k.isLt hd₁, add_mod_eq_ite k.isLt hd₂] at heq
      split at heq <;> split at heq <;> omega
    have hw_ind : ∀ i j : Fin 8, i.val + 1 < j.val → w i ≠ w j ∧ ¬Adj (w i) (w j) := by
      intro i j hij
      have h1 : (k.val + i.val) % m ≠ (k.val + j.val) % m := hshift_ne i.val j.val (by omega) (by omega) (by omega)
      have h2 : ((k.val + i.val) % m + 1) % m ≠ (k.val + j.val) % m := by
        rw [Nat.mod_add_mod, Nat.add_assoc]; exact hshift_ne (i.val + 1) j.val (by omega) (by omega) (by omega)
      have h3 : ((k.val + j.val) % m + 1) % m ≠ (k.val + i.val) % m := by
        rw [Nat.mod_add_mod, Nat.add_assoc]; exact hshift_ne (j.val + 1) i.val (by omega) (by omega) (by omega)
      exact ⟨fun h => h1 (congrArg Fin.val (hc.2.1 h)), hcyc_nonadj _ _ h2 h3⟩
    have hia_char : ∀ (a : Fin n → Bool), a ∈ G.S → Adj (w 0) a → a ≠ w 1 →
        ∃ ia : Fin m, a = c ia ∧ ia.val = (k.val + m - 1) % m ∧ (ia.val + 1) % m = (idx 0).val := by
      intro a haS haAdj haNe1
      rw [hGS] at haS
      obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp haS
      have hia : (ia.val + 1) % m = (idx 0).val := by
        rcases (hc.2.2 (idx 0) ia).mp haAdj with h1 | h2
        · exfalso; apply haNe1; congr 1; apply Fin.ext
          rw [← h1]; exact hidx_step 0
        · exact h2
      have hia_val : ia.val = (k.val + m - 1) % m := by
        have hia_lt := ia.isLt; have hk_lt := k.isLt
        simp only [idx, Fin.val_zero, Nat.add_zero, Nat.mod_eq_of_lt hk_lt] at hia
        by_cases h0 : k.val = 0
        · rw [h0] at hia ⊢
          simp only [Nat.zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
          by_cases h1 : ia.val + 1 = m
          · omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hia; omega
        · have hkm : (k.val + m - 1) % m = k.val - 1 := by
            rw [show k.val + m - 1 = (k.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hkm]
          by_cases h1 : ia.val + 1 = m
          · rw [h1, Nat.mod_self] at hia; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hia; omega
      exact ⟨ia, rfl, hia_val, hia⟩
    have hib_char : ∀ (b : Fin n → Bool), b ∈ G.S → Adj (w 7) b → b ≠ w 6 →
        ∃ ib : Fin m, b = c ib ∧ ib.val = (k.val + 8) % m := by
      intro b hbS hbAdj hbNe6
      rw [hGS] at hbS
      obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hbS
      have hib : ((idx 7).val + 1) % m = ib.val := by
        rcases (hc.2.2 (idx 7) ib).mp hbAdj with h1 | h2
        · exact h1
        · exfalso; apply hbNe6; congr 1; apply Fin.ext
          have h67 : ((idx 6).val + 1) % m = (idx 7).val := hidx_step 6
          have hib_lt := ib.isLt; have h6_lt := (idx 6).isLt
          by_cases h1 : ib.val + 1 = m
          · rw [h1, Nat.mod_self] at h2
            by_cases h6 : (idx 6).val + 1 = m
            · omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h67; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h2
            by_cases h6 : (idx 6).val + 1 = m
            · rw [h6, Nat.mod_self] at h67; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h67; omega
      have hib_val : ib.val = (k.val + 8) % m := by
        dsimp only [idx] at hib; rw [Nat.mod_add_mod] at hib; exact hib.symm
      exact ⟨ib, rfl, hib_val⟩
    have hw_ext0 : ∀ a : Fin n → Bool, a ∈ G.S → Adj (w 0) a → a ≠ w 1 → ¬Adj a (w 7) := by
      intro a haS haAdj haNe1
      obtain ⟨ia, rfl, hia_val, hia⟩ := hia_char a haS haAdj haNe1
      have hna1 : (ia.val + 1) % m ≠ (idx 7).val := by
        rw [hia]; simp only [idx, Fin.val_zero]
        exact hshift_ne 0 7 (by omega) (by omega) (by omega)
      have hna2 : ((idx 7).val + 1) % m ≠ ia.val := by
        rw [hia_val, show k.val + m - 1 = k.val + (m - 1) by omega]
        dsimp only [idx]; rw [Nat.mod_add_mod]
        exact hshift_ne 8 (m - 1) (by omega) (by omega) (by omega)
      exact hcyc_nonadj ia (idx 7) hna1 hna2
    have hw_ext7 : ∀ b : Fin n → Bool, b ∈ G.S → Adj (w 7) b → b ≠ w 6 → ¬Adj b (w 0) := by
      intro b hbS hbAdj hbNe6
      obtain ⟨ib, rfl, hib_val⟩ := hib_char b hbS hbAdj hbNe6
      have hna1 : (ib.val + 1) % m ≠ (idx 0).val := by
        rw [hib_val, Nat.mod_add_mod, Nat.add_assoc]; simp only [idx, Fin.val_zero]
        exact hshift_ne 9 0 (by omega) (by omega) (by omega)
      have hna2 : ((idx 0).val + 1) % m ≠ ib.val := by
        rw [hib_val]; simp only [idx, Fin.val_zero, Nat.add_zero, Nat.mod_add_mod]
        exact hshift_ne 1 8 (by omega) (by omega) (by omega)
      exact hcyc_nonadj ib (idx 0) hna1 hna2
    have hw_ext : ∀ a b : Fin n → Bool,
        a ∈ G.S → Adj (w 0) a → a ≠ w 1 →
        b ∈ G.S → Adj (w 7) b → b ≠ w 6 →
        a ≠ b ∧ ¬Adj a b := by
      intro a b haS haAdj haNe1 hbS hbAdj hbNe6
      obtain ⟨ia, rfl, hia_val, hia⟩ := hia_char a haS haAdj haNe1
      obtain ⟨ib, rfl, hib_val⟩ := hib_char b hbS hbAdj hbNe6
      have hne_ab : ia.val ≠ ib.val := by
        rw [hia_val, hib_val, show k.val + m - 1 = k.val + (m - 1) by omega]
        exact hshift_ne (m - 1) 8 (by omega) (by omega) (by omega)
      have hna1 : (ia.val + 1) % m ≠ ib.val := by
        rw [hia, hib_val]; simp only [idx, Fin.val_zero]
        exact hshift_ne 0 8 (by omega) (by omega) (by omega)
      have hna2 : (ib.val + 1) % m ≠ ia.val := by
        rw [hib_val, hia_val, Nat.mod_add_mod, Nat.add_assoc, show k.val + m - 1 = k.val + (m - 1) by omega]
        exact hshift_ne 9 (m - 1) (by omega) (by omega) (by omega)
      exact ⟨fun h => hne_ab (congrArg Fin.val (hc.2.1 h)), hcyc_nonadj ia ib hna1 hna2⟩
    obtain ⟨i, u, huY, huDeg, huAdj⟩ := p8_subpath_has_good G hn w hw_S hw_adj hw_ind hw_ext0 hw_ext7 hw_ext
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huY, huDeg, huAdj⟩⟩
  have hdouble_lo : m ≤ ∑ k : Fin m, ∑ i : Fin 8,
      (if (⟨(k.val + i.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ goodPos then 1 else 0) := by
    calc m = ∑ _k : Fin m, (1 : Nat) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        obtain ⟨i0, hi0⟩ := hwin k
        calc 1 = (if (⟨(k.val + i0.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ goodPos then 1 else 0) := by simp [hi0]
          _ ≤ _ := Finset.single_le_sum
            (f := fun i : Fin 8 => if (⟨(k.val + i.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ goodPos then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
  have hdouble_hi : ∑ k : Fin m, ∑ i : Fin 8,
      (if (⟨(k.val + i.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ goodPos then 1 else 0) =
      8 * goodPos.card := by
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin 8,
        ∑ k : Fin m, (if (⟨(k.val + i.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ goodPos then 1 else 0) =
          goodPos.card := by
      intro i
      rw [← Finset.card_filter]
      apply Finset.card_bij (fun k _ => (⟨(k.val + i.val) % m, Nat.mod_lt _ (by omega)⟩ : Fin m))
      · intro k hk; exact (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ heq
        have hv : (k₁.val + i.val) % m = (k₂.val + i.val) % m := congrArg Fin.val heq
        rw [add_mod_eq_ite k₁.isLt (by omega), add_mod_eq_ite k₂.isLt (by omega)] at hv
        apply Fin.ext; split at hv <;> split at hv <;> omega
      · intro j hj
        let k : Fin m := ⟨(j.val + m - i.val) % m, Nat.mod_lt _ (by omega)⟩
        have hki : (k.val + i.val) % m = j.val := by
          dsimp only [k]
          rw [Nat.mod_add_mod, show j.val + m - i.val + i.val = j.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext hki⟩
        convert hj using 1; exact Fin.ext hki
    rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hcard : goodPos.card ≤ ∑ k ∈ Finset.range (mStar n + 1), k * G.ym k :=
    card_goodPos_le_sum_ym G c hc.2.1 hGS.symm
  change m ≤ 8 * ∑ k ∈ Finset.range (mStar n + 1), k * G.ym k
  omega

/-- Heavy-neighbor star cut for open snakes (`n ≥ 7`, `1 ≤ L`):
`L + 1 ≤ 8 * ∑_{k=0}^{mStar n} k * y_k + 7`. -/
public theorem zemor_c5_star_snake {n L : Nat} {p : Fin (L + 1) → Fin n → Bool}
    (hp : IsSnake p) (hn : 7 ≤ n) (hL : 1 ≤ L) :
    L + 1 ≤ 8 * ∑ k ∈ Finset.range (mStar n + 1), k * (CubeSubgraph.ofSnake hp hL).ym k + 7 := by
  by_cases hL7 : L < 7
  · omega
  let G := CubeSubgraph.ofSnake hp hL
  have hGS : G.S = Finset.univ.image p := CubeSubgraph.ofSnake_S hp hL
  let goodPos := Finset.univ.filter fun j : Fin (L + 1) => ∃ u ∈ G.Y, G.sDeg u ≤ mStar n ∧ Adj (p j) u
  have hwin : ∀ k : Fin (L - 6), ∃ i : Fin 8, (⟨k.val + i.val, by omega⟩ : Fin (L + 1)) ∈ goodPos := by
    intro k
    let idx (i : Fin 8) : Fin (L + 1) := ⟨k.val + i.val, by omega⟩
    let w (i : Fin 8) : Fin n → Bool := p (idx i)
    have hw_S : ∀ i : Fin 8, w i ∈ G.S := fun i => by rw [hGS]; exact Finset.mem_image_of_mem p (Finset.mem_univ _)
    have hw_adj : ∀ i : Fin 7, Adj (w i.castSucc) (w i.succ) := by
      intro i; exact (hp.2 _ _).mpr (Or.inl (by dsimp [idx]; omega))
    have hw_ind : ∀ i j : Fin 8, i.val + 1 < j.val → w i ≠ w j ∧ ¬Adj (w i) (w j) := by
      intro i j hij
      refine ⟨fun h => by have := congrArg Fin.val (hp.1 h); dsimp [idx] at this; omega, ?_⟩
      intro hadj
      rcases (hp.2 _ _).mp hadj with h | h <;> (dsimp [idx] at h; omega)
    have hw_ext0 : ∀ a : Fin n → Bool, a ∈ G.S → Adj (w 0) a → a ≠ w 1 → ¬Adj a (w 7) := by
      intro a haS haAdj haNe1
      rw [hGS] at haS; obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp haS
      have hia : ia.val + 1 = k.val := by
        rcases (hp.2 (idx 0) ia).mp haAdj with h1 | h2
        · exfalso; apply haNe1; congr 1; apply Fin.ext; dsimp [idx] at h1 ⊢; omega
        · dsimp [idx] at h2; omega
      intro hadj; rcases (hp.2 ia (idx 7)).mp hadj with h | h <;> (dsimp [idx] at h; omega)
    have hw_ext7 : ∀ b : Fin n → Bool, b ∈ G.S → Adj (w 7) b → b ≠ w 6 → ¬Adj b (w 0) := by
      intro b hbS hbAdj hbNe6
      rw [hGS] at hbS; obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hbS
      have hib : ib.val = k.val + 8 := by
        rcases (hp.2 (idx 7) ib).mp hbAdj with h1 | h2
        · dsimp [idx] at h1; omega
        · exfalso; apply hbNe6; congr 1; apply Fin.ext; dsimp [idx] at h2 ⊢; omega
      intro hadj; rcases (hp.2 ib (idx 0)).mp hadj with h | h <;> (dsimp [idx] at h; omega)
    have hw_ext : ∀ a b : Fin n → Bool,
        a ∈ G.S → Adj (w 0) a → a ≠ w 1 →
        b ∈ G.S → Adj (w 7) b → b ≠ w 6 →
        a ≠ b ∧ ¬Adj a b := by
      intro a b haS haAdj haNe1 hbS hbAdj hbNe6
      rw [hGS] at haS hbS
      obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp haS
      obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hbS
      have hia : ia.val + 1 = k.val := by
        rcases (hp.2 (idx 0) ia).mp haAdj with h1 | h2
        · exfalso; apply haNe1; congr 1; apply Fin.ext; dsimp [idx] at h1 ⊢; omega
        · dsimp [idx] at h2; omega
      have hib : ib.val = k.val + 8 := by
        rcases (hp.2 (idx 7) ib).mp hbAdj with h1 | h2
        · dsimp [idx] at h1; omega
        · exfalso; apply hbNe6; congr 1; apply Fin.ext; dsimp [idx] at h2 ⊢; omega
      refine ⟨fun h => by have := congrArg Fin.val (hp.1 h); omega, ?_⟩
      intro hadj
      rcases (hp.2 ia ib).mp hadj with h | h <;> omega
    obtain ⟨i, u, huY, huDeg, huAdj⟩ := p8_subpath_has_good G hn w hw_S hw_adj hw_ind hw_ext0 hw_ext7 hw_ext
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huY, huDeg, huAdj⟩⟩
  have hdouble_lo : L - 6 ≤ ∑ k : Fin (L - 6), ∑ i : Fin 8,
      (if (⟨k.val + i.val, by omega⟩ : Fin (L + 1)) ∈ goodPos then 1 else 0) := by
    calc L - 6 = ∑ _k : Fin (L - 6), (1 : Nat) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        obtain ⟨i0, hi0⟩ := hwin k
        calc 1 = (if (⟨k.val + i0.val, by omega⟩ : Fin (L + 1)) ∈ goodPos then 1 else 0) := by simp [hi0]
          _ ≤ _ := Finset.single_le_sum
            (f := fun i : Fin 8 => if (⟨k.val + i.val, by omega⟩ : Fin (L + 1)) ∈ goodPos then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
  have hdouble_hi : ∑ k : Fin (L - 6), ∑ i : Fin 8,
      (if (⟨k.val + i.val, by omega⟩ : Fin (L + 1)) ∈ goodPos then 1 else 0) ≤
      8 * goodPos.card := by
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin 8,
        ∑ k : Fin (L - 6), (if (⟨k.val + i.val, by omega⟩ : Fin (L + 1)) ∈ goodPos then 1 else 0) ≤
          goodPos.card := by
      intro i
      rw [← Finset.card_filter]
      let f : Fin (L - 6) → Fin (L + 1) := fun k => ⟨k.val + i.val, by omega⟩
      have hf_inj : Function.Injective f := fun k₁ k₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
      calc (Finset.univ.filter fun k : Fin (L - 6) => f k ∈ goodPos).card
          = ((Finset.univ.filter fun k : Fin (L - 6) => f k ∈ goodPos).image f).card :=
            (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ goodPos.card := Finset.card_le_card (fun x hx => by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hk).2)
    calc _ ≤ ∑ _i : Fin 8, goodPos.card := Finset.sum_le_sum (fun i _ => hinner i)
      _ = 8 * goodPos.card := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hcard : goodPos.card ≤ ∑ k ∈ Finset.range (mStar n + 1), k * G.ym k :=
    card_goodPos_le_sum_ym G p hp.1 hGS.symm
  change L + 1 ≤ 8 * ∑ k ∈ Finset.range (mStar n + 1), k * G.ym k + 7
  omega

end LeapsInBounds.Proofs.HypercubeShell
