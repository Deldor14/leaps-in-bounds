module

public import LeapsInBounds.Proofs.HypercubeShell
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
Parity-sharpened `F_1`-incidence inequalities for coils and open snakes in `Q_n`:
- `yn1_coil_bound` (`2⌈n/2⌉ y_{n-1} ≤ 2|S|`)
- `yn1_snake_bound` (`2⌈n/2⌉ y_{n-1} - 2|S| ≤ 4n - 8` even / `8n - 12` odd)
- `c3_coil_n78` (`4⌈n/2⌉ y_{n-1} + 6 y_{n-2} - y_{n-3} ≤ 4|S|`, `n ≥ 7`)
- `c3_coil_sharp` (`2⌈n/2⌉ y_{n-1} + 4 y_{n-2} - y_{n-3} ≤ 2|S|`, `n ≥ 9`)
- `snake_c3_sharp` (`2⌈n/2⌉ y_{n-1} + 4 y_{n-2} - y_{n-3} - 2|S| ≤ 12n - 12`, `n ≥ 9`)
-/

namespace LeapsInBounds.Proofs.HypercubeShell

open SnakeInTheBox Finset
open scoped Classical

/-- Even parity ceiling `2⌈n/2⌉`: `n` if `n` is even, `n + 1` if `n` is odd. -/
@[expose] public def cTop (n : Nat) : Nat :=
  if n % 2 = 0 then n else n + 1

namespace CubeSubgraph

variable {n : Nat} (G : CubeSubgraph n)

/-! ### Evenness of `twoR` and endpoint incidence `eps1` -/

/-- `twoR x` is always even since `(i, j) ↦ (j, i)` is a fixed-point-free involution. -/
public lemma even_twoR (x : Fin n → Bool) : G.twoR x % 2 = 0 := by
  let A := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ flip x p.1 ∈ G.S ∧ flip x p.2 ∈ G.S ∧ flip (flip x p.1) p.2 ∈ G.S
  let A1 := A.filter fun p => p.1.val < p.2.val
  let A2 := A.filter fun p => p.2.val < p.1.val
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have hunion : A1 ∪ A2 = A := by
    ext p
    simp only [A1, A2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
      have hval : p.1.val ≠ p.2.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have hbij : A1.card = A2.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [A1, A2, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨⟨hp.1.1.symm, hp.1.2.2.1, hp.1.2.1, ?_⟩, hp.2⟩
      rw [flip_comm]; exact hp.1.2.2.2
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      simp only [A2, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hp.1.1.symm, hp.1.2.2.1, hp.1.2.1, ?_⟩, hp.2⟩
      rw [flip_comm]; exact hp.1.2.2.2
  have hcard : G.twoR x = A1.card + A2.card := by
    change A.card = _
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  omega

/-- Number of endpoint neighbors `|N(x) ∩ E_0|`. -/
@[expose] public def eps1 (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => flip x i ∈ G.E0).card

public lemma eps1_eq_zero_of_coil (hcoil : G.isSnake = false) (x : Fin n → Bool) :
    G.eps1 x = 0 := by
  have hE0 : G.E0 = ∅ := by
    have := G.E0_card
    simpa [hcoil] using this
  simp [eps1, hE0]

public lemma eps1_le_two (x : Fin n → Bool) : G.eps1 x ≤ 2 := by
  have hsub : (Finset.univ.filter fun i : Fin n => flip x i ∈ G.E0).image (flip x) ⊆ G.E0 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hi).2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h)] at h1
  change G.eps1 x ≤ G.E0.card at h1
  have h2 := G.E0_card
  cases hsn : G.isSnake <;> simp only [hsn, Bool.false_eq_true, ↓reduceIte] at h2 <;> omega

/-- Endpoint budget: `∑_{x ∈ Y} ε_1(x) = 2(n - 1)` for snakes, `0` for coils. -/
public lemma sum_eps1_Y (hn : 2 ≤ n) :
    ∑ x ∈ G.Y, G.eps1 x = if G.isSnake then 2 * (n - 1) else 0 := by
  have hl : ∑ x ∈ G.Y, G.eps1 x = ∑ x ∈ G.Y, ∑ e ∈ G.E0, if Adj x e then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    unfold eps1
    rw [← card_adj_filter, Finset.card_filter]
  rw [hl, Finset.sum_comm]
  have hr : ∀ e ∈ G.E0, (∑ x ∈ G.Y, if Adj x e then 1 else 0) = n - 1 := by
    intro e he
    have h1 : (∑ x ∈ G.Y, if Adj x e then 1 else 0) = (G.Y.filter (Adj e)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro x _; simp [adj_symm]
    rw [h1, ← G.yDeg_eq_adj]
    have hsy := G.sDeg_add_yDeg e
    have hs := G.sDeg_of_mem_S (G.E0_sub he)
    simp only [he, ↓reduceIte] at hs
    omega
  rw [Finset.sum_congr rfl hr, Finset.sum_const, smul_eq_mul, G.E0_card]
  cases G.isSnake <;> simp

/-- For any `v ∈ S`, `deg_S(v) = 2` if `v ∉ E_0`, and `1` if `v ∈ E_0`. -/
private lemma deg_S_flip_eq {v : Fin n → Bool} (hv : v ∈ G.S) :
    (Finset.univ.filter fun j : Fin n => flip v j ∈ G.S).card =
      if v ∈ G.E0 then 1 else 2 :=
  G.sDeg_of_mem_S hv

/-! ### `Y_{n-1}` balance identity and `3(n - 1)` closed-component obstruction -/

/-- Exact balance at `x ∈ Y_{n-1}` with unique `Y`-neighbor `w = flip x p`:
`2(n - 1) - ε_1(x) = twoR(x) + s*(w)` where `s*(w) = |{i ≠ p : flip x i ∈ S ∧ flip w i ∈ S}|`. -/
private lemma yn1_balance {x : Fin n → Bool} {p : Fin n}
    (hx : x ∈ G.Ym (n - 1)) (hp : flip x p ∈ G.Y) :
    2 * (n - 1) - G.eps1 x =
      G.twoR x + (Finset.univ.filter fun i : Fin n => i ≠ p ∧ flip (flip x p) i ∈ G.S).card := by
  have hxY : x ∈ G.Y := (Finset.mem_filter.mp hx).1
  have hxS : x ∉ G.S := G.mem_Y.mp hxY
  have hxs : G.sDeg x = n - 1 := (Finset.mem_filter.mp hx).2
  have hallS : ∀ i : Fin n, i ≠ p → flip x i ∈ G.S := by
    intro i hip
    by_contra hnot
    have hiY : flip x i ∈ G.Y := G.mem_Y.mpr hnot
    have hsub : ({p, i} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j => flip x j ∈ G.Y) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hip.symm] at hc
    have hsy := G.sDeg_add_yDeg x
    change 2 ≤ G.yDeg x at hc
    omega
  let I := Finset.univ.erase p
  have hIcard : I.card = n - 1 := by simp [I]
  -- Sum sDeg(flip x i) over i ∈ I
  have hsum1 : ∑ i ∈ I, G.sDeg (flip x i) = 2 * (n - 1) - G.eps1 x := by
    have hterm : ∀ i ∈ I, G.sDeg (flip x i) + (if flip x i ∈ G.E0 then 1 else 0) = 2 := by
      intro i hi
      have hiS : flip x i ∈ G.S := hallS i (Finset.mem_erase.mp hi).1
      rw [G.sDeg_of_mem_S hiS]
      split <;> omega
    have hadd : ∑ i ∈ I, G.sDeg (flip x i) + ∑ i ∈ I, (if flip x i ∈ G.E0 then 1 else 0) = 2 * (n - 1) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hIcard, Nat.mul_comm]
    have heps : ∑ i ∈ I, (if flip x i ∈ G.E0 then 1 else 0) = G.eps1 x := by
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · exact fun h => h.2
      · intro hE
        refine ⟨?_, hE⟩
        intro heq; subst heq
        exact (G.mem_Y.mp hp) (G.E0_sub hE)
    omega
  -- Split sDeg(flip x i) into j ∈ I \ {i} (gives twoR) and j = p (gives sStar)
  have hsum2 : ∑ i ∈ I, G.sDeg (flip x i) =
      G.twoR x + (Finset.univ.filter fun i : Fin n => i ≠ p ∧ flip (flip x p) i ∈ G.S).card := by
    have hsplit : ∀ i ∈ I, G.sDeg (flip x i) =
        (I.filter fun j => j ≠ i ∧ flip (flip x i) j ∈ G.S).card +
        (if flip (flip x p) i ∈ G.S then 1 else 0) := by
      intro i hi
      have hip : i ≠ p := (Finset.mem_erase.mp hi).1
      unfold sDeg
      let A := Finset.univ.filter fun j : Fin n => flip (flip x i) j ∈ G.S
      let A1 := I.filter fun j => j ≠ i ∧ flip (flip x i) j ∈ G.S
      by_cases hpi : flip (flip x p) i ∈ G.S
      · simp only [hpi, ↓reduceIte]
        have hpA : p ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [flip_comm]; exact hpi
        have hEq : A.erase p = A1 := by
          ext j
          simp only [A, A1, I, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          constructor
          · rintro ⟨hjp, hjS⟩
            refine ⟨hjp, ?_, hjS⟩
            intro hji; subst hji; rw [flip_self] at hjS; exact hxS hjS
          · rintro ⟨hjp, _, hjS⟩; exact ⟨hjp, hjS⟩
        change A.card = A1.card + 1; rw [← hEq]; exact (Finset.card_erase_add_one hpA).symm
      · simp only [hpi, ↓reduceIte, add_zero]
        congr 1
        ext j
        simp only [I, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        constructor
        · intro hjS
          have hjp : j ≠ p := by
            intro h; subst h; rw [flip_comm] at hjS; exact hpi hjS
          have hji : j ≠ i := by
            intro h; subst h; rw [flip_self] at hjS; exact hxS hjS
          exact ⟨hjp, hji, hjS⟩
        · rintro ⟨_, _, hjS⟩; exact hjS
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · unfold twoR
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun a _ => (a.1, a.2))
      · intro a ha
        simp only [I, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at ha ⊢
        exact ⟨ha.2.2.1.symm, hallS a.1 ha.1, hallS a.2 ha.2.1, ha.2.2.2⟩
      · intro a₁ _ a₂ _ heq
        cases a₁; cases a₂; simp_all
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hb1 : b.1 ≠ p := fun h => by subst h; exact (G.mem_Y.mp hp) hb.2.1
        have hb2 : b.2 ≠ p := fun h => by subst h; exact (G.mem_Y.mp hp) hb.2.2.1
        refine ⟨⟨b.1, b.2⟩, ?_, rfl⟩
        simp only [I, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true]
        exact ⟨hb1, hb2, hb.1.symm, hb.2.2.2⟩
    · rw [← Finset.card_filter]
      congr 1
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
  omega

/-- Closed-component obstruction for `Y_{n-1}`: if `x ∈ Y_{n-1}` with `ε_1(x) = 0`,
`w = flip x p ∈ Y` with `ε_1(w) = 0`, and `flip w i ∈ S` for all `i ≠ p`, then `|S| ≤ 3(n - 1)`. -/
private lemma yn1_full_trap {x : Fin n → Bool} {p : Fin n}
    (hx : x ∈ G.Ym (n - 1)) (hp : flip x p ∈ G.Y)
    (hepsX : G.eps1 x = 0) (hepsW : G.eps1 (flip x p) = 0)
    (hallW : ∀ i : Fin n, i ≠ p → flip (flip x p) i ∈ G.S) :
    G.S.card ≤ 3 * (n - 1) := by
  let w := flip x p
  have hxS : x ∉ G.S := G.mem_Y.mp (Finset.mem_filter.mp hx).1
  have hwS : w ∉ G.S := G.mem_Y.mp hp
  have hxs : G.sDeg x = n - 1 := (Finset.mem_filter.mp hx).2
  have hallX : ∀ i : Fin n, i ≠ p → flip x i ∈ G.S := by
    intro i hip
    by_contra hnot
    have hiY : flip x i ∈ G.Y := G.mem_Y.mpr hnot
    have hsub : ({p, i} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j => flip x j ∈ G.Y) := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hip.symm] at hc
    have hsy := G.sDeg_add_yDeg x
    change 2 ≤ G.yDeg x at hc
    omega
  have hnoE0X : ∀ i : Fin n, flip x i ∉ G.E0 := by
    intro i hE
    have hpos : 0 < G.eps1 x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
    omega
  have hnoE0W : ∀ i : Fin n, flip w i ∉ G.E0 := by
    intro i hE
    have hpos : 0 < G.eps1 w := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
    change G.eps1 w = 0 at hepsW; omega
  let I := Finset.univ.erase p
  have hIcard : I.card = n - 1 := by simp [I]
  let W1 := I.image (flip x)
  let W2 := I.image (flip w)
  let W3 := (Finset.univ.filter fun q : Fin n × Fin n =>
    q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 ≠ q.2 ∧ flip (flip x q.1) q.2 ∈ G.S).image (fun q => flip (flip x q.1) q.2)
  let W4 := (Finset.univ.filter fun q : Fin n × Fin n =>
    q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 ≠ q.2 ∧ flip (flip w q.1) q.2 ∈ G.S).image (fun q => flip (flip w q.1) q.2)
  let T := (W1 ∪ W2) ∪ (W3 ∪ W4)
  have hW1_sub : W1 ⊆ G.S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact hallX i (Finset.mem_erase.mp hi).1
  have hW2_sub : W2 ⊆ G.S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact hallW i (Finset.mem_erase.mp hi).1
  have hW3_sub : W3 ⊆ G.S := by
    intro v hv; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hq).2.2.2.2
  have hW4_sub : W4 ⊆ G.S := by
    intro v hv; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hq).2.2.2.2
  have hTS : T ⊆ G.S := Finset.union_subset (Finset.union_subset hW1_sub hW2_sub) (Finset.union_subset hW3_sub hW4_sub)
  by_cases hn1 : n ≤ 1
  · have hwx : w ≠ x := flip_ne_self x p
    have h2 : ({x, w} : Finset _) ⊆ G.Y := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> [exact (Finset.mem_filter.mp hx).1; exact hp]
    have hY2 : 2 ≤ G.Y.card := by
      have hc := Finset.card_le_card h2; rwa [Finset.card_pair hwx.symm] at hc
    have hss := G.shell_sum
    rw [G.sum_ym_eq_card_Y] at hss
    have hpow : 2 ^ n ≤ 2 := by
      match n, hn1 with
      | 0, _ => decide
      | 1, _ => decide
    omega
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i0, hi0⟩ := hIne
  have hTne : T.Nonempty :=
    ⟨flip x i0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi0))⟩
  have hTclosed : ∀ v ∈ T, ∀ z ∈ G.S, Adj v z → z ∈ T := by
    intro v hv z hz hadj
    rcases Finset.mem_union.mp hv with hv12 | hv34
    · rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hadj
        by_cases hji : j = i
        · subst hji; rw [flip_self] at hz; exact absurd hz hxS
        · by_cases hjp : j = p
          · subst hjp; rw [flip_comm]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
          · have hjI : j ∈ I := Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩
            exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hjI, fun h => hji h.symm, hz⟩, rfl⟩))
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv2
        obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hadj
        by_cases hji : j = i
        · subst hji; rw [flip_self] at hz; exact absurd hz hwS
        · by_cases hjp : j = p
          · rw [hjp, flip_comm, show flip w p = x from flip_self x p]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
          · have hjI : j ∈ I := Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hjI, fun h => hji h.symm, hz⟩, rfl⟩))
    · rcases Finset.mem_union.mp hv34 with hv3 | hv4
      · obtain ⟨⟨a, b⟩, hq, rfl⟩ := Finset.mem_image.mp hv3
        have hq' := (Finset.mem_filter.mp hq).2
        have ha : flip x a ∈ T := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq'.1))
        have hb : flip x b ∈ T := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq'.2.1))
        exact G.all_nbrs_in_of_two_nbrs hTS hq'.2.2.2 ha hb (fun h => hq'.2.2.1 (flip_inj_coord h))
          (adj_symm.mpr (adj_flip _ b)) (by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)) z hz hadj
      · obtain ⟨⟨a, b⟩, hq, rfl⟩ := Finset.mem_image.mp hv4
        have hq' := (Finset.mem_filter.mp hq).2
        have ha : flip w a ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq'.1))
        have hb : flip w b ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq'.2.1))
        exact G.all_nbrs_in_of_two_nbrs hTS hq'.2.2.2 ha hb (fun h => hq'.2.2.1 (flip_inj_coord h))
          (adj_symm.mpr (adj_flip _ b)) (by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)) z hz hadj
  have hTeq : T = G.S := G.connected T hTS hTne hTclosed
  have hW1_card : W1.card = n - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h), hIcard]
  have hW2_card : W2.card = n - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h), hIcard]
  -- Each v ∈ W1 already has neighbor flip w i ∈ W2 (disjoint from W3!), so at most 1 neighbor in W3.
  -- Since each z ∈ W3 has 2 neighbors in W1, 2 * |W3| ≤ |W1|.
  have h2W3 : 2 * W3.card ≤ W1.card := by
    have h1 : 2 * W3.card ≤ ∑ z ∈ W3, (W1.filter (Adj z)).card := by
      calc 2 * W3.card = ∑ _z ∈ W3, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ z ∈ W3, (W1.filter (Adj z)).card := by
          apply Finset.sum_le_sum; intro z hz
          obtain ⟨⟨a, b⟩, hq, rfl⟩ := Finset.mem_image.mp hz
          have hq' := (Finset.mem_filter.mp hq).2
          have hsub : ({flip x a, flip x b} : Finset _) ⊆ W1.filter (Adj (flip (flip x a) b)) := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq'.1, adj_symm.mpr (adj_flip _ b)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq'.2.1, by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair (fun h => hq'.2.2.1 (flip_inj_coord h))] at hc
    have h2 : ∑ z ∈ W3, (W1.filter (Adj z)).card = ∑ v ∈ W1, (W3.filter (Adj v)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro z _; simp [adj_symm]
    have h3 : ∑ v ∈ W1, (W3.filter (Adj v)).card ≤ ∑ _v ∈ W1, 1 := by
      apply Finset.sum_le_sum; intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hip : i ≠ p := (Finset.mem_erase.mp hi).1
      -- flip w i ∈ S is adjacent to flip x i, and flip w i ∉ W3!
      have hwi_in : flip w i ∈ G.S.filter (Adj (flip x i)) :=
        Finset.mem_filter.mpr ⟨hallW i hip, by rw [show flip w i = flip (flip x i) p from flip_comm x p i]; exact adj_flip _ p⟩
      have hwi_not : flip w i ∉ W3 := by
        intro hmem
        obtain ⟨⟨a, b⟩, hq, heq⟩ := Finset.mem_image.mp hmem
        have hq' := (Finset.mem_filter.mp hq).2
        have hap : a ≠ p := (Finset.mem_erase.mp hq'.1).1
        have hbp : b ≠ p := (Finset.mem_erase.mp hq'.2.1).1
        have := flip_eq_flip_iff hq'.2.2.1 hip.symm heq
        rcases this with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hap rfl; exact hbp rfl]
      have hsub : W3.filter (Adj (flip x i)) ⊆ (G.S.filter (Adj (flip x i))).erase (flip w i) := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hwi_not (h ▸ hz'.1), Finset.mem_filter.mpr ⟨hW3_sub hz'.1, hz'.2⟩⟩
      have hc := Finset.card_le_card hsub
      have hdeg := G.deg_eq (flip x i) (hallX i hip)
      have hne0 := hnoE0X i
      simp only [hne0, ↓reduceIte] at hdeg
      have her := Finset.card_erase_add_one hwi_in
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h3
    omega
  -- Symmetrically 2 * |W4| ≤ |W2|
  have h2W4 : 2 * W4.card ≤ W2.card := by
    have h1 : 2 * W4.card ≤ ∑ z ∈ W4, (W2.filter (Adj z)).card := by
      calc 2 * W4.card = ∑ _z ∈ W4, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ z ∈ W4, (W2.filter (Adj z)).card := by
          apply Finset.sum_le_sum; intro z hz
          obtain ⟨⟨a, b⟩, hq, rfl⟩ := Finset.mem_image.mp hz
          have hq' := (Finset.mem_filter.mp hq).2
          have hsub : ({flip w a, flip w b} : Finset _) ⊆ W2.filter (Adj (flip (flip w a) b)) := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq'.1, adj_symm.mpr (adj_flip _ b)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq'.2.1, by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair (fun h => hq'.2.2.1 (flip_inj_coord h))] at hc
    have h2 : ∑ z ∈ W4, (W2.filter (Adj z)).card = ∑ v ∈ W2, (W4.filter (Adj v)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro z _; simp [adj_symm]
    have h3 : ∑ v ∈ W2, (W4.filter (Adj v)).card ≤ ∑ _v ∈ W2, 1 := by
      apply Finset.sum_le_sum; intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hip : i ≠ p := (Finset.mem_erase.mp hi).1
      have hxi_in : flip x i ∈ G.S.filter (Adj (flip w i)) :=
        Finset.mem_filter.mpr ⟨hallX i hip, by
          have : flip x i = flip (flip w i) p := by rw [flip_comm x p i, flip_self]
          rw [this]; exact adj_flip _ p⟩
      have hxi_not : flip x i ∉ W4 := by
        intro hmem
        obtain ⟨⟨a, b⟩, hq, heq⟩ := Finset.mem_image.mp hmem
        have hq' := (Finset.mem_filter.mp hq).2
        have hap : a ≠ p := (Finset.mem_erase.mp hq'.1).1
        have hbp : b ≠ p := (Finset.mem_erase.mp hq'.2.1).1
        have heq' : flip (flip w a) b = flip (flip w p) i := by
          rw [show flip w p = x from flip_self x p]; exact heq
        have := flip_eq_flip_iff hq'.2.2.1 hip.symm heq'
        rcases this with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hap rfl; exact hbp rfl]
      have hsub : W4.filter (Adj (flip w i)) ⊆ (G.S.filter (Adj (flip w i))).erase (flip x i) := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hxi_not (h ▸ hz'.1), Finset.mem_filter.mpr ⟨hW4_sub hz'.1, hz'.2⟩⟩
      have hc := Finset.card_le_card hsub
      have hdeg := G.deg_eq (flip w i) (hallW i hip)
      have hne0 := hnoE0W i
      simp only [hne0, ↓reduceIte] at hdeg
      have her := Finset.card_erase_add_one hxi_in
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h3
    omega
  have hScard : G.S.card ≤ W1.card + W2.card + W3.card + W4.card := by
    rw [← hTeq]
    have h1 := Finset.card_union_le (W1 ∪ W2) (W3 ∪ W4)
    have h2 := Finset.card_union_le W1 W2
    have h3 := Finset.card_union_le W3 W4
    change T.card ≤ _ at h1
    omega
  omega

/-- Unique `Y`-neighbor coordinate for `x ∈ Y_{n-1}`. -/
private lemma yn1_exists_unique_Y_coord (hn : 1 ≤ n) {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 1)) :
    ∃! p : Fin n, flip x p ∈ G.Y := by
  have hxs : G.sDeg x = n - 1 := (Finset.mem_filter.mp hx).2
  have hsy := G.sDeg_add_yDeg x
  have hy1 : (Finset.univ.filter fun i : Fin n => flip x i ∈ G.Y).card = 1 := by
    change G.yDeg x = 1; omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hy1
  refine ⟨p, ?_, ?_⟩
  · have : p ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hp]; simp
    exact (Finset.mem_filter.mp this).2
  · intro q hq
    have : q ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
    rw [hp, Finset.mem_singleton] at this
    exact this

/-- Unified `Y_{n-1}` deficit bound for both coils and open snakes (`|S| > 3(n - 1)`, `n ≥ 5`):
`∑_{x ∈ Y_{n-1}} (cTop n - twoR x) ≤ (if n % 2 = 0 then 2 else 4) * ∑_{x ∈ Y_{n-1}} ε_1(x)`. -/
public theorem yn1_deficit_bound (hn : 5 ≤ n) (hbig : 3 * (n - 1) < G.S.card) :
    ∑ x ∈ G.Ym (n - 1), ((cTop n : Int) - (G.twoR x : Int)) ≤
      (if n % 2 = 0 then (2 : Int) else 4) * ∑ x ∈ G.Ym (n - 1), (G.eps1 x : Int) := by
  let D1 := (G.Ym (n - 1)).filter fun x => 1 ≤ G.eps1 x
  let C0 := (G.Ym (n - 1)).filter fun x => G.eps1 x = 0
  have hpart : G.Ym (n - 1) = D1 ∪ C0 := by
    ext x; simp only [D1, C0, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; by_cases h : G.eps1 x = 0 <;> [exact Or.inr ⟨hx, h⟩; exact Or.inl ⟨hx, by omega⟩]
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint D1 C0 := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  -- On D1: cTop n - twoR x ≤ 2 * eps1 x
  have hD1 : ∀ x ∈ D1, (cTop n : Int) - (G.twoR x : Int) ≤ 2 * (G.eps1 x : Int) := by
    intro x hx
    have hxY := (Finset.mem_filter.mp hx).1
    have heps : 1 ≤ G.eps1 x := (Finset.mem_filter.mp hx).2
    have heps2 : G.eps1 x ≤ 2 := G.eps1_le_two x
    obtain ⟨p, hp, _⟩ := G.yn1_exists_unique_Y_coord (by omega) hxY
    have hbal := G.yn1_balance hxY hp
    have hsle : (Finset.univ.filter fun i : Fin n => i ≠ p ∧ flip (flip x p) i ∈ G.S).card ≤ n - 1 := by
      calc _ ≤ (Finset.univ.erase p).card := Finset.card_le_card (fun i hi => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.1, Finset.mem_univ _⟩)
        _ = n - 1 := by simp
    have heven := G.even_twoR x
    unfold cTop
    split <;> omega
  -- Split C0 into C_bad (where cTop n - twoR x > 0) and C_good (where cTop n - twoR x ≤ 0)
  let Cbad := C0.filter fun x => (0 : Int) < (cTop n : Int) - (G.twoR x : Int)
  let Cgood := C0.filter fun x => (cTop n : Int) - (G.twoR x : Int) ≤ 0
  have hCpart : C0 = Cbad ∪ Cgood := by
    ext x; simp only [Cbad, Cgood, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; by_cases h : (0 : Int) < (cTop n : Int) - (G.twoR x : Int)
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (h | h) <;> exact h.1
  have hCdisj : Disjoint Cbad Cgood := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  -- On Cbad: n must be odd, cTop n - twoR x = 2, and the unique Y-neighbor w_x lies in D1 (injectively!)
  have hCbad_val : ∀ x ∈ Cbad, (cTop n : Int) - (G.twoR x : Int) = 2 ∧ n % 2 ≠ 0 := by
    intro x hx
    have hx0 := (Finset.mem_filter.mp hx).1
    have hgt := (Finset.mem_filter.mp hx).2
    have hxY := (Finset.mem_filter.mp hx0).1
    have heps : G.eps1 x = 0 := (Finset.mem_filter.mp hx0).2
    obtain ⟨p, hp, _⟩ := G.yn1_exists_unique_Y_coord (by omega) hxY
    have hbal := G.yn1_balance hxY hp
    have hsle : (Finset.univ.filter fun i : Fin n => i ≠ p ∧ flip (flip x p) i ∈ G.S).card ≤ n - 1 := by
      calc _ ≤ (Finset.univ.erase p).card := Finset.card_le_card (fun i hi => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.1, Finset.mem_univ _⟩)
        _ = n - 1 := by simp
    have heven := G.even_twoR x
    unfold cTop at hgt ⊢
    by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte] at hgt ⊢ <;> omega
  -- Map x ∈ Cbad ↦ w_x ∈ D1 is injective, so |Cbad| ≤ |D1|
  have hCbad_le : Cbad.card ≤ D1.card := by
    let wOf (x : Fin n → Bool) : Fin n → Bool :=
      if h : x ∈ G.Ym (n - 1) then flip x (Classical.choose (G.yn1_exists_unique_Y_coord (by omega) h)) else x
    have hw_spec : ∀ x (hx : x ∈ Cbad),
        let p := Classical.choose (G.yn1_exists_unique_Y_coord (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
        wOf x ∈ D1 ∧ wOf x = flip x p ∧ (∀ q : Fin n, flip (wOf x) q ∈ G.Y → q = p) := by
      intro x hx
      have hx0 := (Finset.mem_filter.mp hx).1
      have hgt := (Finset.mem_filter.mp hx).2
      have hxY := (Finset.mem_filter.mp hx0).1
      have heps : G.eps1 x = 0 := (Finset.mem_filter.mp hx0).2
      let p := Classical.choose (G.yn1_exists_unique_Y_coord (by omega) hxY)
      have hp : flip x p ∈ G.Y := (Classical.choose_spec (G.yn1_exists_unique_Y_coord (by omega) hxY)).1
      have hw_eq : wOf x = flip x p := by simp [wOf, hxY, p]
      have hbal := G.yn1_balance hxY hp
      have hsle : (Finset.univ.filter fun i : Fin n => i ≠ p ∧ flip (flip x p) i ∈ G.S).card ≤ n - 1 := by
        calc _ ≤ (Finset.univ.erase p).card := Finset.card_le_card (fun i hi => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.1, Finset.mem_univ _⟩)
          _ = n - 1 := by simp
      have heven := G.even_twoR x
      have hodd := (hCbad_val x hx).2
      unfold cTop at hgt
      simp only [hodd, ↓reduceIte] at hgt
      have hsfull : (Finset.univ.filter fun i : Fin n => i ≠ p ∧ flip (flip x p) i ∈ G.S).card = n - 1 := by omega
      have hsub_eq : (Finset.univ.filter fun i : Fin n => i ≠ p ∧ flip (flip x p) i ∈ G.S) = Finset.univ.erase p := by
        apply Finset.eq_of_subset_of_card_le
        · intro i hi; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.1, Finset.mem_univ _⟩
        · simp [hsfull]
      have hallW : ∀ i : Fin n, i ≠ p → flip (flip x p) i ∈ G.S := by
        intro i hip
        have : i ∈ Finset.univ.filter (fun j : Fin n => j ≠ p ∧ flip (flip x p) j ∈ G.S) := by
          rw [hsub_eq]; exact Finset.mem_erase.mpr ⟨hip, Finset.mem_univ _⟩
        exact (Finset.mem_filter.mp this).2.2
      have hws : G.sDeg (flip x p) = n - 1 := by
        have hEq : (Finset.univ.filter fun i : Fin n => flip (flip x p) i ∈ G.S) = Finset.univ.erase p := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · intro hS hip; subst hip; rw [flip_self] at hS; exact (G.mem_Y.mp (Finset.mem_filter.mp hxY).1) hS
          · exact hallW i
        change (Finset.univ.filter fun i : Fin n => flip (flip x p) i ∈ G.S).card = n - 1
        rw [hEq]; simp
      have hwYm : flip x p ∈ G.Ym (n - 1) := Finset.mem_filter.mpr ⟨hp, hws⟩
      have hweps : 1 ≤ G.eps1 (flip x p) := by
        by_contra h0
        have := G.yn1_full_trap hxY hp heps (by omega) hallW
        omega
      refine ⟨hw_eq ▸ Finset.mem_filter.mpr ⟨hwYm, hweps⟩, hw_eq, ?_⟩
      intro q hq
      by_contra hqp
      exact (G.mem_Y.mp hq) (hw_eq ▸ hallW q hqp)
    have himg : Cbad.image wOf ⊆ D1 := by
      intro w hw; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw; exact (hw_spec x hx).1
    have hinj : Set.InjOn wOf Cbad := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 := hw_spec x₁ hx₁
      have h2 := hw_spec x₂ hx₂
      let p1 := Classical.choose (G.yn1_exists_unique_Y_coord (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1)
      let p2 := Classical.choose (G.yn1_exists_unique_Y_coord (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1)
      have hx₁Y : flip (wOf x₁) p1 ∈ G.Y := by
        rw [h1.2.1, flip_self]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1).1
      rw [heq] at hx₁Y
      have hp_eq : p1 = p2 := h2.2.2 p1 hx₁Y
      have hfl : flip (wOf x₁) p1 = flip (wOf x₂) p2 := by rw [heq, hp_eq]
      rw [h1.2.1, h2.2.1, flip_self, flip_self] at hfl
      exact hfl
    calc Cbad.card = (Cbad.image wOf).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ D1.card := Finset.card_le_card himg
  -- Sum up!
  have hsum_eps : ∑ x ∈ G.Ym (n - 1), (G.eps1 x : Int) = ∑ x ∈ D1, (G.eps1 x : Int) := by
    rw [hpart, Finset.sum_union hdisj]
    have h0 : ∑ x ∈ C0, (G.eps1 x : Int) = 0 := by
      apply Finset.sum_eq_zero; intro x hx; simp [(Finset.mem_filter.mp hx).2]
    omega
  have hD1_le_eps : (D1.card : Int) ≤ ∑ x ∈ D1, (G.eps1 x : Int) := by
    calc (D1.card : Int) = ∑ _x ∈ D1, (1 : Int) := by simp
      _ ≤ ∑ x ∈ D1, (G.eps1 x : Int) := Finset.sum_le_sum (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
  rw [hsum_eps, hpart, Finset.sum_union hdisj, hCpart, Finset.sum_union hCdisj]
  have hsumD1 : ∑ x ∈ D1, ((cTop n : Int) - (G.twoR x : Int)) ≤ 2 * ∑ x ∈ D1, (G.eps1 x : Int) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hD1
  have hsumCgood : ∑ x ∈ Cgood, ((cTop n : Int) - (G.twoR x : Int)) ≤ 0 :=
    Finset.sum_nonpos (fun x hx => (Finset.mem_filter.mp hx).2)
  by_cases heven : n % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hCbad_empty : Cbad = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; exact (hCbad_val x hx).2 heven
    rw [hCbad_empty, Finset.sum_empty]
    omega
  · simp only [heven, ↓reduceIte]
    have hsumCbad : ∑ x ∈ Cbad, ((cTop n : Int) - (G.twoR x : Int)) = 2 * (Cbad.card : Int) := by
      have hconst : ∀ x ∈ Cbad, ((cTop n : Int) - (G.twoR x : Int)) = 2 := fun x hx => (hCbad_val x hx).1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    omega

/-- Coil `Y_{n-1}` bound: `cTop n * y_{n-1} ≤ 2|S|` for `n ≥ 5`, `|S| > 3(n - 1)`. -/
public theorem yn1_coil_bound (hn : 5 ≤ n) (hcoil : G.isSnake = false)
    (hbig : 3 * (n - 1) < G.S.card) :
    cTop n * G.ym (n - 1) ≤ 2 * G.S.card := by
  have hdef := G.yn1_deficit_bound hn hbig
  have heps0 : ∑ x ∈ G.Ym (n - 1), (G.eps1 x : Int) = 0 := by
    apply Finset.sum_eq_zero; intro x _; simp [G.eps1_eq_zero_of_coil hcoil x]
  rw [heps0, mul_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, ← ym] at hdef
  have hsum_le : ∑ x ∈ G.Ym (n - 1), G.twoR x ≤ ∑ x ∈ G.Y, G.twoR x :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have htwoR := G.sum_twoR_Y (by omega)
  simp only [hcoil, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at htwoR
  have hsum_int : (∑ x ∈ G.Ym (n - 1), (G.twoR x : Int)) ≤ 2 * (G.S.card : Int) := by
    rw [← Nat.cast_sum]; exact_mod_cast (hsum_le.trans (le_of_eq htwoR))
  have hmain : (cTop n : Int) * (G.ym (n - 1) : Int) ≤ 2 * (G.S.card : Int) := by omega
  exact_mod_cast hmain

/-- Open-snake `Y_{n-1}` bound (Theorem 2.6(ii)):
`cTop n * y_{n-1} - 2|S| ≤ 4n - 8` (even `n`), `≤ 8n - 12` (odd `n`). -/
public theorem yn1_snake_bound (hn : 6 ≤ n) (hsnake : G.isSnake = true)
    (hbig : 3 * (n - 1) < G.S.card) :
    (cTop n : Int) * (G.ym (n - 1) : Int) - 2 * (G.S.card : Int) ≤
      if n % 2 = 0 then 4 * (n : Int) - 8 else 8 * (n : Int) - 12 := by
  have hdef := G.yn1_deficit_bound (by omega) hbig
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, ← ym] at hdef
  have hsum_le : ∑ x ∈ G.Ym (n - 1), G.twoR x ≤ ∑ x ∈ G.Y, G.twoR x :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have htwoR := G.sum_twoR_Y (by omega)
  simp only [hsnake, ↓reduceIte] at htwoR
  have hsum_int : (∑ x ∈ G.Ym (n - 1), (G.twoR x : Int)) ≤ 2 * (G.S.card : Int) - 4 := by
    rw [← Nat.cast_sum]; omega
  have heps_le : ∑ x ∈ G.Ym (n - 1), (G.eps1 x : Int) ≤ 2 * ((n : Int) - 1) := by
    have h1 : ∑ x ∈ G.Ym (n - 1), G.eps1 x ≤ ∑ x ∈ G.Y, G.eps1 x :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h2 := G.sum_eps1_Y (by omega)
    simp only [hsnake, ↓reduceIte] at h2
    rw [← Nat.cast_sum]
    have : ∑ x ∈ G.Ym (n - 1), G.eps1 x ≤ 2 * (n - 1) := h1.trans (le_of_eq h2)
    omega
  by_cases he : n % 2 = 0 <;> simp only [he, ↓reduceIte] at hdef ⊢ <;> omega

/-! ### `Y_{n-2}` structure: `r(x) ≥ 1`, `8`-cycle / `E_c` exclusion, and Claims A.3 & A.4 -/

/-- For `x ∈ Y_{n-2}`, extract its two distinct `Y`-neighbor coordinates `p ≠ q`. -/
private lemma yn2_exists_pair (hn : 2 ≤ n) {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2)) :
    ∃ p q : Fin n, p ≠ q ∧ flip x p ∈ G.Y ∧ flip x q ∈ G.Y ∧
      ∀ k : Fin n, k ≠ p → k ≠ q → flip x k ∈ G.S := by
  have hxs : G.sDeg x = n - 2 := (Finset.mem_filter.mp hx).2
  have hsy := G.sDeg_add_yDeg x
  have hy2 : (Finset.univ.filter fun i : Fin n => flip x i ∈ G.Y).card = 2 := by
    change G.yDeg x = 2; omega
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hy2
  refine ⟨p, q, hpq, ?_, ?_, ?_⟩
  · have : p ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  · have : q ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) := by rw [hset]; simp
    exact (Finset.mem_filter.mp this).2
  · intro k hkp hkq
    by_contra hnot
    have : k ∈ Finset.univ.filter (fun i : Fin n => flip x i ∈ G.Y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.mem_Y.mpr hnot⟩
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> [exact hkp rfl; exact hkq rfl]

/-- Any `x ∈ Y_{n-2}` with `ε_1(x) = 0` and `twoR x = 0` traps `S` inside a closed component
of size at most `4(n - 2)`. Hence `4(n - 2) < |S|` implies `twoR x ≥ 2`. -/
private lemma yn2_twoR_pos (hn : 5 ≤ n) (hbig : 4 * (n - 2) < G.S.card)
    {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2)) (heps : G.eps1 x = 0) :
    2 ≤ G.twoR x := by
  have heven := G.even_twoR x
  by_contra hlt
  have h0 : G.twoR x = 0 := by omega
  have hxS : x ∉ G.S := G.mem_Y.mp (Finset.mem_filter.mp hx).1
  obtain ⟨p, q, hpq, hpY, hqY, hallS⟩ := G.yn2_exists_pair (by omega) hx
  have hnoE0X : ∀ i : Fin n, flip x i ∉ G.E0 := by
    intro i hE
    have hpos : 0 < G.eps1 x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
    omega
  let a := flip x p
  let b := flip x q
  have haS : a ∉ G.S := G.mem_Y.mp hpY
  have hbS : b ∉ G.S := G.mem_Y.mp hqY
  let I := (Finset.univ.erase p).erase q
  have hIcard : I.card = n - 2 := by
    have hqIn : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hqIn]; simp [Nat.sub_sub]
  have hnoII : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → flip (flip x i) j ∉ G.S := by
    intro i hi j hj hij hS
    have hi' := Finset.mem_erase.mp hi
    have hj' := Finset.mem_erase.mp hj
    have hpos : 0 < G.twoR x := Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hij, hallS i (Finset.mem_erase.mp hi'.2).1 hi'.1,
       hallS j (Finset.mem_erase.mp hj'.2).1 hj'.1, hS⟩⟩
    omega
  -- For every i ∈ I, flip x i has deg 2 and no neighbor in I and x ∉ S, so BOTH flip a i and flip b i are in S!
  have hallAB : ∀ i ∈ I, flip a i ∈ G.S ∧ flip b i ∈ G.S := by
    intro i hi
    have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
    have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hiS : flip x i ∈ G.S := hallS i hip hiq
    have hsub : (Finset.univ.filter fun j : Fin n => flip (flip x i) j ∈ G.S) ⊆ {p, q} := by
      intro j hj
      have hjS : flip (flip x i) j ∈ G.S := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      by_cases hji : j = i
      · subst hji; rw [flip_self] at hjS; exact hxS hjS
      · exact hnoII i hi j (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ _⟩⟩) (fun h => hji h.symm) hjS
    have hdeg := G.sDeg_of_mem_S hiS
    simp only [hnoE0X i, ↓reduceIte] at hdeg
    have heq : (Finset.univ.filter fun j : Fin n => flip (flip x i) j ∈ G.S) = {p, q} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq]; exact le_of_eq hdeg.symm)
    have hpMem : p ∈ Finset.univ.filter (fun j : Fin n => flip (flip x i) j ∈ G.S) := by rw [heq]; simp
    have hqMem : q ∈ Finset.univ.filter (fun j : Fin n => flip (flip x i) j ∈ G.S) := by rw [heq]; simp
    exact ⟨by rw [flip_comm]; exact (Finset.mem_filter.mp hpMem).2,
           by rw [flip_comm]; exact (Finset.mem_filter.mp hqMem).2⟩
  -- For every i ∈ I, flip (flip a i) q = flip (flip (flip x i) p) q ∉ S by no_four_cycle!
  have hnoC : ∀ i ∈ I, flip (flip a i) q ∉ G.S := by
    intro i hi
    have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
    have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have h4 : 4 < G.S.card := by omega
    have h := G.no_four_cycle h4 hpq (hallS i hip hiq)
      (by rw [flip_comm]; exact (hallAB i hi).1) (by rw [flip_comm]; exact (hallAB i hi).2)
    simpa [a, flip_comm] using h
  let W1 := I.image (flip x)
  let W2a := I.image (flip a)
  let W2b := I.image (flip b)
  let W3a := (Finset.univ.filter fun r : Fin n × Fin n =>
    r.1 ∈ I ∧ r.2 ∈ I ∧ r.1 ≠ r.2 ∧ flip (flip a r.1) r.2 ∈ G.S).image (fun r => flip (flip a r.1) r.2)
  let W3b := (Finset.univ.filter fun r : Fin n × Fin n =>
    r.1 ∈ I ∧ r.2 ∈ I ∧ r.1 ≠ r.2 ∧ flip (flip b r.1) r.2 ∈ G.S).image (fun r => flip (flip b r.1) r.2)
  let T := (W1 ∪ (W2a ∪ W2b)) ∪ (W3a ∪ W3b)
  have hW1_sub : W1 ⊆ G.S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact hallS i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  have hW2a_sub : W2a ⊆ G.S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact (hallAB i hi).1
  have hW2b_sub : W2b ⊆ G.S := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact (hallAB i hi).2
  have hW3a_sub : W3a ⊆ G.S := by
    intro v hv; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hr).2.2.2.2
  have hW3b_sub : W3b ⊆ G.S := by
    intro v hv; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hr).2.2.2.2
  have hTS : T ⊆ G.S := Finset.union_subset
    (Finset.union_subset hW1_sub (Finset.union_subset hW2a_sub hW2b_sub))
    (Finset.union_subset hW3a_sub hW3b_sub)
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  have hTne : T.Nonempty :=
    ⟨flip x i0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi0))⟩
  have hTclosed : ∀ v ∈ T, ∀ z ∈ G.S, Adj v z → z ∈ T := by
    intro v hv z hz hadj
    rcases Finset.mem_union.mp hv with hv12 | hv3
    · rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv1
        have hia : flip a i ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
        have hib : flip b i ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
        have hne : flip a i ≠ flip b i := fun h => by
          have : flip (flip x i) p = flip (flip x i) q := by simpa [a, b, flip_comm] using h
          exact hpq (flip_inj_coord this)
        exact G.all_nbrs_in_of_two_nbrs hTS (hW1_sub hv1) hia hib hne
          (by rw [show flip a i = flip (flip x i) p from flip_comm x p i]; exact adj_flip _ p)
          (by rw [show flip b i = flip (flip x i) q from flip_comm x q i]; exact adj_flip _ q) z hz hadj
      · rcases Finset.mem_union.mp hv2 with hva | hvb
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hva
          obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hadj
          by_cases hji : j = i
          · subst hji; rw [flip_self] at hz; exact absurd hz haS
          · by_cases hjp : j = p
            · rw [hjp, flip_comm, show flip a p = x from flip_self x p]
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
            · by_cases hjq : j = q
              · subst hjq; exact absurd hz (hnoC i hi)
              · have hjI : j ∈ I := Finset.mem_erase.mpr ⟨hjq, Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩⟩
                exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hjI, fun h => hji h.symm, hz⟩, rfl⟩))
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvb
          obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hadj
          by_cases hji : j = i
          · subst hji; rw [flip_self] at hz; exact absurd hz hbS
          · by_cases hjq : j = q
            · rw [hjq, flip_comm, show flip b q = x from flip_self x q]
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
            · by_cases hjp : j = p
              · rw [hjp] at hz
                have : flip (flip b i) p = flip (flip a i) q := by
                  simp only [a, b]; rw [flip_comm (flip x q) i p, flip_comm x q p, flip_comm (flip x p) q i]
                rw [this] at hz; exact absurd hz (hnoC i hi)
              · have hjI : j ∈ I := Finset.mem_erase.mpr ⟨hjq, Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩⟩
                exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hjI, fun h => hji h.symm, hz⟩, rfl⟩))
    · rcases Finset.mem_union.mp hv3 with hva | hvb
      · obtain ⟨⟨r1, r2⟩, hr, rfl⟩ := Finset.mem_image.mp hva
        have hr' := (Finset.mem_filter.mp hr).2
        have h1 : flip a r1 ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr'.1)))
        have h2 : flip a r2 ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr'.2.1)))
        exact G.all_nbrs_in_of_two_nbrs hTS hr'.2.2.2 h1 h2 (fun h => hr'.2.2.1 (flip_inj_coord h))
          (adj_symm.mpr (adj_flip _ r2)) (by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ r1)) z hz hadj
      · obtain ⟨⟨r1, r2⟩, hr, rfl⟩ := Finset.mem_image.mp hvb
        have hr' := (Finset.mem_filter.mp hr).2
        have h1 : flip b r1 ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr'.1)))
        have h2 : flip b r2 ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr'.2.1)))
        exact G.all_nbrs_in_of_two_nbrs hTS hr'.2.2.2 h1 h2 (fun h => hr'.2.2.1 (flip_inj_coord h))
          (adj_symm.mpr (adj_flip _ r2)) (by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ r1)) z hz hadj
  have hTeq : T = G.S := G.connected T hTS hTne hTclosed
  have hW1c : W1.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h), hIcard]
  have hW2ac : W2a.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h), hIcard]
  have hW2bc : W2b.card = n - 2 := by rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h), hIcard]
  -- 2 * |W3a| ≤ |W2a| since each flip a i already has neighbor flip x i ∉ W3a and deg_S ≤ 2
  have h2W3a : 2 * W3a.card ≤ W2a.card := by
    have h1 : 2 * W3a.card ≤ ∑ z ∈ W3a, (W2a.filter (Adj z)).card := by
      calc 2 * W3a.card = ∑ _z ∈ W3a, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ z ∈ W3a, (W2a.filter (Adj z)).card := by
          apply Finset.sum_le_sum; intro z hz
          obtain ⟨⟨r1, r2⟩, hr, rfl⟩ := Finset.mem_image.mp hz
          have hr' := (Finset.mem_filter.mp hr).2
          have hsub : ({flip a r1, flip a r2} : Finset _) ⊆ W2a.filter (Adj (flip (flip a r1) r2)) := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr'.1, adj_symm.mpr (adj_flip _ r2)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr'.2.1, by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ r1)⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair (fun h => hr'.2.2.1 (flip_inj_coord h))] at hc
    have h2 : ∑ z ∈ W3a, (W2a.filter (Adj z)).card = ∑ v ∈ W2a, (W3a.filter (Adj v)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro z _; simp [adj_symm]
    have h3 : ∑ v ∈ W2a, (W3a.filter (Adj v)).card ≤ ∑ _v ∈ W2a, 1 := by
      apply Finset.sum_le_sum; intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
      have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hxi_in : flip x i ∈ G.S.filter (Adj (flip a i)) :=
        Finset.mem_filter.mpr ⟨hallS i hip hiq, by
          have : flip x i = flip (flip a i) p := by rw [flip_comm x p i, flip_self]
          rw [this]; exact adj_flip _ p⟩
      have hxi_not : flip x i ∉ W3a := by
        intro hmem
        obtain ⟨⟨r1, r2⟩, hr, heq⟩ := Finset.mem_image.mp hmem
        have hr' := (Finset.mem_filter.mp hr).2
        have hr1p : r1 ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr'.1).2).1
        have hr2p : r2 ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr'.2.1).2).1
        have heq' : flip (flip a r1) r2 = flip (flip a p) i := by
          rw [show flip a p = x from flip_self x p]; exact heq
        have := flip_eq_flip_iff hr'.2.2.1 hip.symm heq'
        rcases this with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hr1p rfl; exact hr2p rfl]
      have hsub : W3a.filter (Adj (flip a i)) ⊆ (G.S.filter (Adj (flip a i))).erase (flip x i) := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hxi_not (h ▸ hz'.1), Finset.mem_filter.mpr ⟨hW3a_sub hz'.1, hz'.2⟩⟩
      have hc := Finset.card_le_card hsub
      have hdeg := G.deg_eq (flip a i) (hallAB i hi).1
      have hle2 : (G.S.filter (Adj (flip a i))).card ≤ 2 := by rw [hdeg]; split <;> omega
      have her := Finset.card_erase_add_one hxi_in
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h3
    omega
  -- Symmetrically 2 * |W3b| ≤ |W2b|
  have h2W3b : 2 * W3b.card ≤ W2b.card := by
    have h1 : 2 * W3b.card ≤ ∑ z ∈ W3b, (W2b.filter (Adj z)).card := by
      calc 2 * W3b.card = ∑ _z ∈ W3b, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ z ∈ W3b, (W2b.filter (Adj z)).card := by
          apply Finset.sum_le_sum; intro z hz
          obtain ⟨⟨r1, r2⟩, hr, rfl⟩ := Finset.mem_image.mp hz
          have hr' := (Finset.mem_filter.mp hr).2
          have hsub : ({flip b r1, flip b r2} : Finset _) ⊆ W2b.filter (Adj (flip (flip b r1) r2)) := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr'.1, adj_symm.mpr (adj_flip _ r2)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr'.2.1, by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ r1)⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair (fun h => hr'.2.2.1 (flip_inj_coord h))] at hc
    have h2 : ∑ z ∈ W3b, (W2b.filter (Adj z)).card = ∑ v ∈ W2b, (W3b.filter (Adj v)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro z _; simp [adj_symm]
    have h3 : ∑ v ∈ W2b, (W3b.filter (Adj v)).card ≤ ∑ _v ∈ W2b, 1 := by
      apply Finset.sum_le_sum; intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
      have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hxi_in : flip x i ∈ G.S.filter (Adj (flip b i)) :=
        Finset.mem_filter.mpr ⟨hallS i hip hiq, by
          have : flip x i = flip (flip b i) q := by rw [flip_comm x q i, flip_self]
          rw [this]; exact adj_flip _ q⟩
      have hxi_not : flip x i ∉ W3b := by
        intro hmem
        obtain ⟨⟨r1, r2⟩, hr, heq⟩ := Finset.mem_image.mp hmem
        have hr' := (Finset.mem_filter.mp hr).2
        have hr1q : r1 ≠ q := (Finset.mem_erase.mp hr'.1).1
        have hr2q : r2 ≠ q := (Finset.mem_erase.mp hr'.2.1).1
        have heq' : flip (flip b r1) r2 = flip (flip b q) i := by
          rw [show flip b q = x from flip_self x q]; exact heq
        have := flip_eq_flip_iff hr'.2.2.1 hiq.symm heq'
        rcases this with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hr1q rfl; exact hr2q rfl]
      have hsub : W3b.filter (Adj (flip b i)) ⊆ (G.S.filter (Adj (flip b i))).erase (flip x i) := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hxi_not (h ▸ hz'.1), Finset.mem_filter.mpr ⟨hW3b_sub hz'.1, hz'.2⟩⟩
      have hc := Finset.card_le_card hsub
      have hdeg := G.deg_eq (flip b i) (hallAB i hi).2
      have hle2 : (G.S.filter (Adj (flip b i))).card ≤ 2 := by rw [hdeg]; split <;> omega
      have her := Finset.card_erase_add_one hxi_in
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h3
    omega
  have hScard : G.S.card ≤ W1.card + W2a.card + W2b.card + W3a.card + W3b.card := by
    rw [← hTeq]
    have h1 := Finset.card_union_le (W1 ∪ (W2a ∪ W2b)) (W3a ∪ W3b)
    have h2 := Finset.card_union_le W1 (W2a ∪ W2b)
    have h3 := Finset.card_union_le W2a W2b
    have h4 := Finset.card_union_le W3a W3b
    change T.card ≤ _ at h1
    omega
  omega

/-- Detailed local structure of `x ∈ Y_{n-2}` with `ε_1(x) = 0` and `twoR x = 2`. -/
private structure Yn2R1Data (x : Fin n → Bool) where
  p : Fin n
  q : Fin n
  i0 : Fin n
  j0 : Fin n
  hpq : p ≠ q
  hi0j0 : i0 ≠ j0
  hi0p : i0 ≠ p
  hi0q : i0 ≠ q
  hj0p : j0 ≠ p
  hj0q : j0 ≠ q
  haY : flip x p ∈ G.Y
  hbY : flip x q ∈ G.Y
  hallS : ∀ k : Fin n, k ≠ p → k ≠ q → flip x k ∈ G.S
  hpairS : flip (flip x i0) j0 ∈ G.S
  hpairUniq : ∀ k l : Fin n, k ≠ l → flip x k ∈ G.S → flip x l ∈ G.S →
    flip (flip x k) l ∈ G.S → (k = i0 ∧ l = j0) ∨ (k = j0 ∧ l = i0)
  hotherAB : ∀ k : Fin n, k ≠ p → k ≠ q → k ≠ i0 → k ≠ j0 →
    flip (flip x p) k ∈ G.S ∧ flip (flip x q) k ∈ G.S ∧ flip (flip (flip x p) q) k ∈ G.Y
  hi0_xor : (flip (flip x p) i0 ∈ G.S ∧ flip (flip x q) i0 ∈ G.Y) ∨
            (flip (flip x p) i0 ∈ G.Y ∧ flip (flip x q) i0 ∈ G.S)
  hj0_xor : (flip (flip x p) j0 ∈ G.S ∧ flip (flip x q) j0 ∈ G.Y) ∨
            (flip (flip x p) j0 ∈ G.Y ∧ flip (flip x q) j0 ∈ G.S)
  hc_not_int : flip (flip x p) q ∉ G.S \ G.E0

/-- Construct `Yn2R1Data` for any `x ∈ Y_{n-2}` with `ε_1(x) = 0`, `twoR x = 2`, `8 < |S|`. -/
private lemma yn2_r1_data (hn : 2 ≤ n) (h8 : 8 < G.S.card) {x : Fin n → Bool}
    (hx : x ∈ G.Ym (n - 2)) (heps : G.eps1 x = 0) (hr1 : G.twoR x = 2) :
    Nonempty (G.Yn2R1Data x) := by
  have hxS : x ∉ G.S := G.mem_Y.mp (Finset.mem_filter.mp hx).1
  obtain ⟨p, q, hpq, haY, hbY, hallS⟩ := G.yn2_exists_pair (by omega) hx
  have hnoE0X : ∀ i : Fin n, flip x i ∉ G.E0 := by
    intro i hE
    have hpos : 0 < G.eps1 x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
    omega
  -- Extract the unique unordered pair {i0, j0} from twoR x = 2
  let Pset := Finset.univ.filter fun r : Fin n × Fin n =>
    r.1 ≠ r.2 ∧ flip x r.1 ∈ G.S ∧ flip x r.2 ∈ G.S ∧ flip (flip x r.1) r.2 ∈ G.S
  have hPcard : Pset.card = 2 := hr1
  obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < Pset.card)
  have hr0' := (Finset.mem_filter.mp hr0).2
  let i0 := r0.1
  let j0 := r0.2
  have hi0j0 : i0 ≠ j0 := hr0'.1
  have hr0_sym : (j0, i0) ∈ Pset := by
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi0j0.symm, hr0'.2.2.1, hr0'.2.1, by rw [flip_comm]; exact hr0'.2.2.2⟩
  have hPeq : Pset = {(i0, j0), (j0, i0)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> [exact hr0; exact hr0_sym]
    · rw [Finset.card_pair (fun h => hi0j0 (congrArg Prod.fst h)), hPcard]
  have hi0p : i0 ≠ p := fun h => by subst h; exact (G.mem_Y.mp haY) hr0'.2.1
  have hi0q : i0 ≠ q := fun h => by subst h; exact (G.mem_Y.mp hbY) hr0'.2.1
  have hj0p : j0 ≠ p := fun h => by subst h; exact (G.mem_Y.mp haY) hr0'.2.2.1
  have hj0q : j0 ≠ q := fun h => by subst h; exact (G.mem_Y.mp hbY) hr0'.2.2.1
  have hpairUniq : ∀ k l : Fin n, k ≠ l → flip x k ∈ G.S → flip x l ∈ G.S →
      flip (flip x k) l ∈ G.S → (k = i0 ∧ l = j0) ∨ (k = j0 ∧ l = i0) := by
    intro k l hkl hk hl hklS
    have hmem : (k, l) ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl, hk, hl, hklS⟩
    rw [hPeq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> [exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩;
      exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩]
  -- For k ∉ {p, q, i0, j0}: both flip a k and flip b k are in S, and flip c k ∈ Y
  have hotherAB : ∀ k : Fin n, k ≠ p → k ≠ q → k ≠ i0 → k ≠ j0 →
      flip (flip x p) k ∈ G.S ∧ flip (flip x q) k ∈ G.S ∧ flip (flip (flip x p) q) k ∈ G.Y := by
    intro k hkp hkq hki hkj
    have hkS : flip x k ∈ G.S := hallS k hkp hkq
    have hsub : (Finset.univ.filter fun l : Fin n => flip (flip x k) l ∈ G.S) ⊆ {p, q} := by
      intro l hl
      have hlS := (Finset.mem_filter.mp hl).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      by_cases hlk : l = k
      · subst hlk; rw [flip_self] at hlS; exact hxS hlS
      · rcases hpairUniq k l (fun h => hlk h.symm) hkS (hallS l hnot.1 hnot.2) hlS with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hki rfl
        · exact hkj rfl
    have hdeg := G.sDeg_of_mem_S hkS
    simp only [hnoE0X k, ↓reduceIte] at hdeg
    have heq : (Finset.univ.filter fun l : Fin n => flip (flip x k) l ∈ G.S) = {p, q} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq]; exact le_of_eq hdeg.symm)
    have hpk : flip (flip x p) k ∈ G.S := by
      have : p ∈ Finset.univ.filter (fun l : Fin n => flip (flip x k) l ∈ G.S) := by rw [heq]; simp
      rw [flip_comm]; exact (Finset.mem_filter.mp this).2
    have hqk : flip (flip x q) k ∈ G.S := by
      have : q ∈ Finset.univ.filter (fun l : Fin n => flip (flip x k) l ∈ G.S) := by rw [heq]; simp
      rw [flip_comm]; exact (Finset.mem_filter.mp this).2
    have hck : flip (flip (flip x p) q) k ∈ G.Y := by
      apply G.mem_Y.mpr
      have h := G.no_four_cycle (by omega) hpq hkS (by rw [flip_comm]; exact hpk) (by rw [flip_comm]; exact hqk)
      simpa [flip_comm] using h
    exact ⟨hpk, hqk, hck⟩
  -- Helper for i0 and j0: flip x m has deg 2, already has neighbor flip (flip x m) m', so exactly one of {p, q}
  have hpair_xor : ∀ m m' : Fin n, (m = i0 ∧ m' = j0) ∨ (m = j0 ∧ m' = i0) →
      (flip (flip x p) m ∈ G.S ∧ flip (flip x q) m ∈ G.Y) ∨
      (flip (flip x p) m ∈ G.Y ∧ flip (flip x q) m ∈ G.S) := by
    intro m m' hmm'
    have hmp : m ≠ p := by rcases hmm' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hmq : m ≠ q := by rcases hmm' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hmne : m ≠ m' := by rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hi0j0; exact hi0j0.symm]
    have hmS : flip x m ∈ G.S := hallS m hmp hmq
    have hmm'S : flip (flip x m) m' ∈ G.S := by
      rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr0'.2.2.2
      · rw [flip_comm]; exact hr0'.2.2.2
    have hsub : (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S) ⊆ {m', p, q} := by
      intro l hl
      have hlS := (Finset.mem_filter.mp hl).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      by_cases hlm : l = m
      · subst hlm; rw [flip_self] at hlS; exact hxS hlS
      · rcases hpairUniq m l (fun h => hlm h.symm) hmS (hallS l hnot.2.1 hnot.2.2) hlS with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot.1 h2
          · exact hi0j0 h1.symm
        · rcases hmm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hi0j0 h1
          · exact hnot.1 h2
    have hdeg := G.sDeg_of_mem_S hmS
    simp only [hnoE0X m, ↓reduceIte] at hdeg
    have hm'In : m' ∈ Finset.univ.filter (fun l : Fin n => flip (flip x m) l ∈ G.S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmm'S⟩
    have her : ((Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m').card = 1 := by
      have := Finset.card_erase_add_one hm'In; change (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).card = 2 at hdeg; omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp her
    have hrIn : r ∈ (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m' := by rw [hr]; simp
    have hr_sub : r ∈ ({m', p, q} : Finset _) := hsub (Finset.mem_erase.mp hrIn).2
    have hr_nem' : r ≠ m' := (Finset.mem_erase.mp hrIn).1
    have hrS : flip (flip x m) r ∈ G.S := (Finset.mem_filter.mp (Finset.mem_erase.mp hrIn).2).2
    simp only [Finset.mem_insert, Finset.mem_singleton, hr_nem', false_or] at hr_sub
    rcases hr_sub with rfl | rfl
    · left
      refine ⟨by rw [flip_comm]; exact hrS, G.mem_Y.mpr (fun hqS => ?_)⟩
      have hqm' : q ≠ m' := by rcases hmm' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hj0q.symm; exact hi0q.symm]
      have hqIn : q ∈ (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m' :=
        Finset.mem_erase.mpr ⟨hqm', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [flip_comm]; exact hqS⟩⟩
      rw [hr, Finset.mem_singleton] at hqIn
      exact hpq hqIn.symm
    · right
      refine ⟨G.mem_Y.mpr (fun hpS => ?_), by rw [flip_comm]; exact hrS⟩
      have hpm' : p ≠ m' := by rcases hmm' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hj0p.symm; exact hi0p.symm]
      have hpIn : p ∈ (Finset.univ.filter fun l : Fin n => flip (flip x m) l ∈ G.S).erase m' :=
        Finset.mem_erase.mpr ⟨hpm', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [flip_comm]; exact hpS⟩⟩
      rw [hr, Finset.mem_singleton] at hpIn
      exact hpq hpIn
  have hi0_xor := hpair_xor i0 j0 (Or.inl ⟨rfl, rfl⟩)
  have hj0_xor := hpair_xor j0 i0 (Or.inr ⟨rfl, rfl⟩)
  -- 8-cycle trap: c = flip (flip x p) q cannot lie in S \ E0!
  have hc_not_int : flip (flip x p) q ∉ G.S \ G.E0 := by
    intro hcMem
    let c := flip (flip x p) q
    have hcS : c ∈ G.S := (Finset.mem_sdiff.mp hcMem).1
    have hcE0 : c ∉ G.E0 := (Finset.mem_sdiff.mp hcMem).2
    -- Every neighbor of c in S must be flip c i0 or flip c j0
    have hcSub : (Finset.univ.filter fun l : Fin n => flip c l ∈ G.S) ⊆ {i0, j0} := by
      intro l hl
      have hlS := (Finset.mem_filter.mp hl).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      by_cases hlp : l = p
      · rw [hlp] at hlS; rw [show flip c p = flip x q by simp [c, flip_comm, flip_self]] at hlS
        exact (G.mem_Y.mp hbY) hlS
      · by_cases hlq : l = q
        · rw [hlq] at hlS; rw [show flip c q = flip x p by simp [c, flip_self]] at hlS
          exact (G.mem_Y.mp haY) hlS
        · exact (G.mem_Y.mp (hotherAB l hlp hlq hnot.1 hnot.2).2.2) hlS
    have hcDeg := G.sDeg_of_mem_S hcS
    simp only [hcE0, ↓reduceIte] at hcDeg
    have hcEq : (Finset.univ.filter fun l : Fin n => flip c l ∈ G.S) = {i0, j0} :=
      Finset.eq_of_subset_of_card_le hcSub (by rw [Finset.card_pair hi0j0]; exact le_of_eq hcDeg.symm)
    have hci0 : flip c i0 ∈ G.S := by
      have : i0 ∈ Finset.univ.filter (fun l : Fin n => flip c l ∈ G.S) := by rw [hcEq]; simp
      exact (Finset.mem_filter.mp this).2
    have hcj0 : flip c j0 ∈ G.S := by
      have : j0 ∈ Finset.univ.filter (fun l : Fin n => flip c l ∈ G.S) := by rw [hcEq]; simp
      exact (Finset.mem_filter.mp this).2
    -- Pick w0 ∈ {flip a i0, flip b i0} ∩ S and w2 ∈ {flip a j0, flip b j0} ∩ S
    let r1 : Fin n := if flip (flip x p) i0 ∈ G.S then p else q
    let r2 : Fin n := if flip (flip x p) j0 ∈ G.S then p else q
    let r1' : Fin n := if flip (flip x p) i0 ∈ G.S then q else p
    let r2' : Fin n := if flip (flip x p) j0 ∈ G.S then q else p
    have hw0S : flip (flip x r1) i0 ∈ G.S := by
      rcases hi0_xor with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp [r1, h1]
      · have hnot : flip (flip x p) i0 ∉ G.S := G.mem_Y.mp h1
        simp [r1, hnot, h2]
    have hw2S : flip (flip x r2) j0 ∈ G.S := by
      rcases hj0_xor with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp [r2, h1]
      · have hnot : flip (flip x p) j0 ∉ G.S := G.mem_Y.mp h1
        simp [r2, hnot, h2]
    have hc_r1 : flip (flip (flip x r1) i0) r1' = flip c i0 := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp only [r1, r1', c, h, ↓reduceIte]
      · rw [flip_comm (flip x p) i0 q]
      · rw [flip_comm (flip x q) i0 p, flip_comm x q p]
    have hc_r2 : flip (flip (flip x r2) j0) r2' = flip c j0 := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp only [r2, r2', c, h, ↓reduceIte]
      · rw [flip_comm (flip x p) j0 q]
      · rw [flip_comm (flip x q) j0 p, flip_comm x q p]
    have hr1_ne_r1' : r1 ≠ r1' := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp [r1, r1', h, hpq, hpq.symm]
    have hr2_ne_r2' : r2 ≠ r2' := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp [r2, r2', h, hpq, hpq.symm]
    have hr1_ne_j0 : r1 ≠ j0 := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp [r1, h, hj0p.symm, hj0q.symm]
    have hr2_ne_i0 : r2 ≠ i0 := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp [r2, h, hi0p.symm, hi0q.symm]
    have hr1'_ne_i0 : r1' ≠ i0 := by
      by_cases h : flip (flip x p) i0 ∈ G.S <;> simp [r1', h, hi0p.symm, hi0q.symm]
    have hr2'_ne_j0 : r2' ≠ j0 := by
      by_cases h : flip (flip x p) j0 ∈ G.S <;> simp [r2', h, hj0p.symm, hj0q.symm]
    -- The 8-cycle T
    let v0 := flip x i0
    let v1 := flip (flip x i0) j0
    let v2 := flip x j0
    let w0 := flip (flip x r1) i0
    let w2 := flip (flip x r2) j0
    let u0 := flip c i0
    let u2 := flip c j0
    let T : Finset (Fin n → Bool) := {v0, v1, v2, w0, w2, u0, u2, c}
    have hTS : T ⊆ G.S := by
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hr0'.2.1
      · exact hr0'.2.2.2
      · exact hr0'.2.2.1
      · exact hw0S
      · exact hw2S
      · exact hci0
      · exact hcj0
      · exact hcS
    have hTne : T.Nonempty := ⟨v0, by simp [T]⟩
    have hTcard : T.card ≤ 8 := by
      have h1 := Finset.card_insert_le v0 ({v1, v2, w0, w2, u0, u2, c} : Finset _)
      have h2 := Finset.card_insert_le v1 ({v2, w0, w2, u0, u2, c} : Finset _)
      have h3 := Finset.card_insert_le v2 ({w0, w2, u0, u2, c} : Finset _)
      have h4 := Finset.card_insert_le w0 ({w2, u0, u2, c} : Finset _)
      have h5 := Finset.card_insert_le w2 ({u0, u2, c} : Finset _)
      have h6 := Finset.card_insert_le u0 ({u2, c} : Finset _)
      have h7 := Finset.card_insert_le u2 ({c} : Finset _)
      simp only [Finset.card_singleton] at h7
      change T.card ≤ _ at h1
      omega
    have hTclosed : ∀ z ∈ T, ∀ y ∈ G.S, Adj z y → y ∈ T := by
      intro z hz y hy hadj
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz | hz | hz | hz | hz | hz
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hr0'.2.1 (a := v1) (b := w0) (by simp [T]) (by simp [T])
          (fun h => hr1_ne_j0 (flip_inj_coord (by simpa [v1, w0, flip_comm] using h)).symm)
          (adj_flip v0 j0) (by rw [show w0 = flip v0 r1 from flip_comm x r1 i0]; exact adj_flip v0 r1) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hr0'.2.2.2 (a := v0) (b := v2) (by simp [T]) (by simp [T])
          (fun h => hi0j0 (flip_inj_coord h))
          (adj_symm.mpr (adj_flip v0 j0)) (by change Adj v1 v2; rw [show v1 = flip v2 i0 from flip_comm x i0 j0]; exact adj_symm.mpr (adj_flip v2 i0)) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hr0'.2.2.1 (a := v1) (b := w2) (by simp [T]) (by simp [T])
          (fun h => hr2_ne_i0 (flip_inj_coord (by have h1 : v1 = flip v2 i0 := flip_comm x i0 j0; have h2 : w2 = flip v2 r2 := flip_comm x r2 j0; rw [h1, h2] at h; exact h)).symm)
          (by rw [show v1 = flip v2 i0 from flip_comm x i0 j0]; exact adj_flip v2 i0)
          (by rw [show w2 = flip v2 r2 from flip_comm x r2 j0]; exact adj_flip v2 r2) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hw0S (a := v0) (b := u0) (by simp [T]) (by simp [T])
          (fun h => hr1_ne_r1' (flip_inj_coord (by
            have h1 : v0 = flip w0 r1 := by simp [v0, w0, flip_comm, flip_self]
            have h2 : u0 = flip w0 r1' := hc_r1.symm
            rw [h1, h2] at h; exact h)))
          (by rw [show v0 = flip w0 r1 by simp [v0, w0, flip_comm, flip_self]]; exact adj_flip w0 r1)
          (by rw [show u0 = flip w0 r1' from hc_r1.symm]; exact adj_flip w0 r1') y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hw2S (a := v2) (b := u2) (by simp [T]) (by simp [T])
          (fun h => hr2_ne_r2' (flip_inj_coord (by
            have h1 : v2 = flip w2 r2 := by simp [v2, w2, flip_comm, flip_self]
            have h2 : u2 = flip w2 r2' := hc_r2.symm
            rw [h1, h2] at h; exact h)))
          (by rw [show v2 = flip w2 r2 by simp [v2, w2, flip_comm, flip_self]]; exact adj_flip w2 r2)
          (by rw [show u2 = flip w2 r2' from hc_r2.symm]; exact adj_flip w2 r2') y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hci0 (a := w0) (b := c) (by simp [T]) (by simp [T])
          (fun h => hr1'_ne_i0 (flip_inj_coord (by
            have h1 : w0 = flip u0 r1' := by change w0 = flip (flip c i0) r1'; rw [← hc_r1, flip_self]
            have h2 : c = flip u0 i0 := (flip_self c i0).symm
            rw [h1, h2] at h; exact h)))
          (by change Adj u0 w0; rw [show w0 = flip u0 r1' by change w0 = flip (flip c i0) r1'; rw [← hc_r1, flip_self]]; exact adj_flip u0 r1')
          (adj_symm.mpr (adj_flip c i0)) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hcj0 (a := w2) (b := c) (by simp [T]) (by simp [T])
          (fun h => hr2'_ne_j0 (flip_inj_coord (by
            have h1 : w2 = flip u2 r2' := by change w2 = flip (flip c j0) r2'; rw [← hc_r2, flip_self]
            have h2 : c = flip u2 j0 := (flip_self c j0).symm
            rw [h1, h2] at h; exact h)))
          (by change Adj u2 w2; rw [show w2 = flip u2 r2' by change w2 = flip (flip c j0) r2'; rw [← hc_r2, flip_self]]; exact adj_flip u2 r2')
          (adj_symm.mpr (adj_flip c j0)) y hy hadj
      · rw [hz] at hadj
        exact G.all_nbrs_in_of_two_nbrs hTS hcS (a := u0) (b := u2) (by simp [T]) (by simp [T])
          (fun h => hi0j0 (flip_inj_coord h))
          (adj_flip c i0) (adj_flip c j0) y hy hadj
    have hTeq := G.connected T hTS hTne hTclosed
    rw [hTeq] at hTcard
    omega
  exact ⟨⟨p, q, i0, j0, hpq, hi0j0, hi0p, hi0q, hj0p, hj0q, haY, hbY, hallS, hr0'.2.2.2,
    hpairUniq, hotherAB, hi0_xor, hj0_xor, hc_not_int⟩⟩

/-- Canonical fourth square corner `c(x)` for `x ∈ Y_{n-2}` (defined via `yn2_exists_pair`). -/
private noncomputable def yn2Corner (hn : 2 ≤ n) (x : Fin n → Bool) : Fin n → Bool :=
  if h : x ∈ G.Ym (n - 2) then
    let p := Classical.choose (G.yn2_exists_pair hn h)
    let q := Classical.choose (Classical.choose_spec (G.yn2_exists_pair hn h))
    flip (flip x p) q
  else x

/-- `yn2Corner x` agrees with `flip (flip x d.p) d.q` for any `d : Yn2R1Data x`. -/
private lemma yn2Corner_eq (hn : 2 ≤ n) {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2)) (d : G.Yn2R1Data x) :
    G.yn2Corner hn x = flip (flip x d.p) d.q := by
  simp only [yn2Corner, hx, ↓reduceDIte]
  set p' := Classical.choose (G.yn2_exists_pair (by omega) hx)
  set q' := Classical.choose (Classical.choose_spec (G.yn2_exists_pair (by omega) hx))
  have hspec := Classical.choose_spec (Classical.choose_spec (G.yn2_exists_pair (by omega) hx))
  have hp' : p' = d.p ∨ p' = d.q := by
    by_contra hnot; push Not at hnot
    exact (G.mem_Y.mp hspec.2.1) (d.hallS p' hnot.1 hnot.2)
  have hq' : q' = d.p ∨ q' = d.q := by
    by_contra hnot; push Not at hnot
    exact (G.mem_Y.mp hspec.2.2.1) (d.hallS q' hnot.1 hnot.2)
  rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq'
  · exact absurd (hp'.trans hq'.symm) hspec.1
  · simp only [p', q', hp', hq']
  · simp only [p', q', hp', hq', flip_comm]
  · exact absurd (hp'.trans hq'.symm) hspec.1

/-- `|Ec| ≤ |E0|` where `Ec = {x ∈ Y_{n-2} | ε_1(x) = 0 ∧ twoR x = 2 ∧ yn2Corner x ∈ E_0}`. -/
private lemma Ec_card_le_E0 (hn : 2 ≤ n) (h8 : 8 < G.S.card) :
    ((G.Ym (n - 2)).filter fun x => G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner (by omega) x ∈ G.E0).card ≤ G.E0.card := by
  let Ec := (G.Ym (n - 2)).filter fun x => G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner (by omega) x ∈ G.E0
  have himg : Ec.image (G.yn2Corner (by omega)) ⊆ G.E0 := by
    intro e he; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hx).2.2.2
  -- Show yn2Corner is injective on Ec: for e = yn2Corner x ∈ E0, x is uniquely determined by e!
  have hinj : Set.InjOn (G.yn2Corner (by omega)) Ec := by
    intro x₁ hx₁ x₂ hx₂ heq
    set e := G.yn2Corner (by omega) x₁
    have heE0 : e ∈ G.E0 := (Finset.mem_filter.mp hx₁).2.2.2
    have heS : e ∈ G.S := G.E0_sub heE0
    have hdegE : (Finset.univ.filter fun r : Fin n => flip e r ∈ G.S).card = 1 := by
      have := G.sDeg_of_mem_S heS; simp only [heE0, ↓reduceIte] at this; exact this
    obtain ⟨r1, hr1_eq⟩ := Finset.card_eq_one.mp hdegE
    have hr1S : flip e r1 ∈ G.S := by
      have : r1 ∈ Finset.univ.filter (fun r : Fin n => flip e r ∈ G.S) := by rw [hr1_eq]; simp
      exact (Finset.mem_filter.mp this).2
    -- For ANY x ∈ Ec with yn2Corner x = e, reconstruct x = flip (w_of e) r1 where w_of e is unique!
    have hdet : ∀ x ∈ Ec, G.yn2Corner (by omega) x = e →
        ∃ w : Fin n → Bool, w ∈ G.S ∧ Adj (flip e r1) w ∧ w ≠ e ∧
          flip x r1 ∈ G.S ∧ Adj w (flip x r1) ∧ flip x r1 ≠ flip e r1 := by
      intro x hx hce
      have hx' := Finset.mem_filter.mp hx
      obtain ⟨d⟩ := G.yn2_r1_data (by omega) h8 hx'.1 hx'.2.1 hx'.2.2.1
      have he_eq : flip (flip x d.p) d.q = e := (G.yn2Corner_eq (by omega) hx'.1 d).symm.trans hce
      -- r1 must be i0 or j0
      have hr1_mem : r1 = d.i0 ∨ r1 = d.j0 := by
        by_contra hnot; push Not at hnot
        by_cases hp : r1 = d.p
        · subst hp
          have : flip e d.p = flip x d.q := by rw [← he_eq, flip_comm (flip x d.p) d.q d.p, flip_self]
          rw [this] at hr1S; exact (G.mem_Y.mp d.hbY) hr1S
        · by_cases hq : r1 = d.q
          · subst hq
            have : flip e d.q = flip x d.p := by rw [← he_eq, flip_self]
            rw [this] at hr1S; exact (G.mem_Y.mp d.haY) hr1S
          · exact (G.mem_Y.mp (d.hotherAB r1 hp hq hnot.1 hnot.2).2.2) (he_eq.symm ▸ hr1S)
      have hxor : (flip (flip x d.p) r1 ∈ G.S ∧ flip (flip x d.q) r1 ∈ G.Y) ∨
                  (flip (flip x d.p) r1 ∈ G.Y ∧ flip (flip x d.q) r1 ∈ G.S) := by
        rcases hr1_mem with rfl | rfl <;> [exact d.hi0_xor; exact d.hj0_xor]
      have hr1p : r1 ≠ d.p := by rcases hr1_mem with rfl | rfl <;> [exact d.hi0p; exact d.hj0p]
      have hr1q : r1 ≠ d.q := by rcases hr1_mem with rfl | rfl <;> [exact d.hi0q; exact d.hj0q]
      rcases hxor with ⟨hpS, _⟩ | ⟨_, hqS⟩
      · refine ⟨flip (flip x d.p) r1, hpS, ?_, ?_, d.hallS r1 hr1p hr1q, ?_, ?_⟩
        · have : flip (flip e r1) d.q = flip (flip x d.p) r1 := by
            rw [← he_eq, flip_comm (flip (flip x d.p) d.q) r1 d.q, flip_self]
          rw [← this]; exact adj_flip _ d.q
        · intro h
          have : flip (flip x d.p) r1 = flip (flip x d.p) d.q := h.trans he_eq.symm
          exact hr1q (flip_inj_coord this)
        · rw [flip_comm]; exact adj_symm.mpr (adj_flip _ d.p)
        · intro h
          have : flip (flip x r1) d.p = flip (flip (flip x r1) d.p) d.q := by
            have h1 : flip e r1 = flip (flip (flip x r1) d.p) d.q := by
              rw [← he_eq]; funext k; simp only [flip]; by_cases k = d.p <;> by_cases k = d.q <;> by_cases k = r1 <;> simp_all
            have h2 : flip x r1 = flip (flip (flip x r1) d.p) d.q := h.trans h1
            have := congrFun h2 d.p
            simp [flip, d.hpq] at this
          exact flip_ne_self _ d.q this.symm
      · refine ⟨flip (flip x d.q) r1, hqS, ?_, ?_, d.hallS r1 hr1p hr1q, ?_, ?_⟩
        · have : flip (flip e r1) d.p = flip (flip x d.q) r1 := by
            rw [← he_eq]; funext k; simp only [flip]; by_cases k = d.p <;> by_cases k = d.q <;> by_cases k = r1 <;> simp_all
          rw [← this]; exact adj_flip _ d.p
        · intro h
          have : flip (flip x d.q) r1 = flip (flip x d.q) d.p := by rw [h, ← he_eq, flip_comm]
          exact hr1p (flip_inj_coord this)
        · rw [flip_comm]; exact adj_symm.mpr (adj_flip _ d.q)
        · intro h
          have h1 : flip e r1 = flip (flip (flip x r1) d.p) d.q := by
            rw [← he_eq]; funext k; simp only [flip]; by_cases k = d.p <;> by_cases k = d.q <;> by_cases k = r1 <;> simp_all
          have h2 : flip x r1 = flip (flip (flip x r1) d.p) d.q := h.trans h1
          have := congrFun h2 d.p
          simp [flip, d.hpq] at this
    obtain ⟨w₁, hw₁S, hadj1, hne1, hv1S, hadjv1, hnev1⟩ := hdet x₁ hx₁ rfl
    obtain ⟨w₂, hw₂S, hadj2, hne2, hv2S, hadjv2, hnev2⟩ := hdet x₂ hx₂ heq.symm
    -- flip e r1 has deg_S ≤ 2 and already has neighbor e ∈ S, so w₁ = w₂!
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      have hsub : ({e, w₁, w₂} : Finset _) ⊆ G.S.filter (Adj (flip e r1)) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨heS, adj_symm.mpr (adj_flip e r1)⟩
        · exact Finset.mem_filter.mpr ⟨hw₁S, hadj1⟩
        · exact Finset.mem_filter.mpr ⟨hw₂S, hadj2⟩
      have hc := Finset.card_le_card hsub
      have h3 : ({e, w₁, w₂} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hne1.symm, hne2.symm]
      have hdeg := G.deg_eq (flip e r1) hr1S
      rw [h3, hdeg] at hc; split at hc <;> omega
    subst hw_eq
    -- w₁ has deg_S ≤ 2 and already has neighbor flip e r1 ∈ S, so flip x₁ r1 = flip x₂ r1!
    have hv_eq : flip x₁ r1 = flip x₂ r1 := by
      by_contra hne
      have hsub : ({flip e r1, flip x₁ r1, flip x₂ r1} : Finset _) ⊆ G.S.filter (Adj w₁) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hr1S, adj_symm.mpr hadj1⟩
        · exact Finset.mem_filter.mpr ⟨hv1S, hadjv1⟩
        · exact Finset.mem_filter.mpr ⟨hv2S, hadjv2⟩
      have hc := Finset.card_le_card hsub
      have h3 : ({flip e r1, flip x₁ r1, flip x₂ r1} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hnev1.symm, hnev2.symm]
      have hdeg := G.deg_eq w₁ hw₁S
      rw [h3, hdeg] at hc; split at hc <;> omega
    exact flip_inj_vert hv_eq
  calc Ec.card = (Ec.image (G.yn2Corner (by omega))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ G.E0.card := Finset.card_le_card himg

/-- Helper: for `x ∈ Y_{n-2}` with `d : Yn2R1Data x` and `c = flip (flip x d.p) d.q ∈ Y`,
compute `sDeg(a) + sDeg(b) = 2n - 6` and `sDeg(c) ≤ 2`. -/
private lemma yn2_r1_degrees (hn : 7 ≤ n) {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2))
    (d : G.Yn2R1Data x) (hcY : flip (flip x d.p) d.q ∈ G.Y) :
    let a := flip x d.p
    let b := flip x d.q
    let c := flip (flip x d.p) d.q
    G.sDeg c ≤ 2 ∧
    G.sDeg a + G.sDeg b = 2 * n - 6 ∧
    n - 4 ≤ G.sDeg a ∧ G.sDeg a ≤ n - 2 ∧
    n - 4 ≤ G.sDeg b ∧ G.sDeg b ≤ n - 2 := by
  intro a b c
  have hxY : x ∈ G.Y := (Finset.mem_filter.mp hx).1
  -- Compute sDeg c ≤ 2: flip c k ∈ Y for all k ∉ {i0, j0}
  have hc_le : G.sDeg c ≤ 2 := by
    have hsub : (Finset.univ.filter fun k : Fin n => flip c k ∈ G.S) ⊆ {d.i0, d.j0} := by
      intro k hk
      have hkS := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      by_cases hkp : k = d.p
      · subst hkp; rw [show flip c d.p = b by simp [c, b, flip_comm, flip_self]] at hkS
        exact (G.mem_Y.mp d.hbY) hkS
      · by_cases hkq : k = d.q
        · subst hkq; rw [show flip c d.q = a by simp [c, a, flip_self]] at hkS
          exact (G.mem_Y.mp d.haY) hkS
        · exact (G.mem_Y.mp (d.hotherAB k hkp hkq hnot.1 hnot.2).2.2) hkS
    have := Finset.card_le_card hsub
    rw [Finset.card_pair d.hi0j0] at this
    exact this
  -- Count S-neighbors of a and b:
  -- For k ∈ {p, q}: flip a p = x ∈ Y, flip a q = c ∈ Y, flip b q = x ∈ Y, flip b p = c ∈ Y.
  -- For k ∉ {p, q, i0, j0}: both flip a k ∈ S and flip b k ∈ S (n - 4 coords).
  -- For k ∈ {i0, j0}: exactly one of flip a k, flip b k ∈ S.
  let K := (((Finset.univ.erase d.p).erase d.q).erase d.i0).erase d.j0
  have hKcard : K.card = n - 4 := by
    have h1 : d.q ∈ Finset.univ.erase d.p := Finset.mem_erase.mpr ⟨d.hpq.symm, Finset.mem_univ _⟩
    have h2 : d.i0 ∈ (Finset.univ.erase d.p).erase d.q := Finset.mem_erase.mpr ⟨d.hi0q, Finset.mem_erase.mpr ⟨d.hi0p, Finset.mem_univ _⟩⟩
    have h3 : d.j0 ∈ ((Finset.univ.erase d.p).erase d.q).erase d.i0 :=
      Finset.mem_erase.mpr ⟨d.hi0j0.symm, Finset.mem_erase.mpr ⟨d.hj0q, Finset.mem_erase.mpr ⟨d.hj0p, Finset.mem_univ _⟩⟩⟩
    rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; simp [Nat.sub_sub]
  have hSa : G.sDeg a = K.card + (if flip a d.i0 ∈ G.S then 1 else 0) + (if flip a d.j0 ∈ G.S then 1 else 0) := by
    have hEq : (Finset.univ.filter fun k : Fin n => flip a k ∈ G.S) =
        K ∪ ({d.i0, d.j0} : Finset (Fin n)).filter (fun k => flip a k ∈ G.S) := by
      ext k
      simp only [K, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        true_and, and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hkS
        by_cases h1 : k = d.i0
        · right; exact ⟨Or.inl h1, hkS⟩
        · by_cases h2 : k = d.j0
          · right; exact ⟨Or.inr h2, hkS⟩
          · left
            refine ⟨h2, h1, ?_, ?_⟩
            · intro hq; subst hq; exact (G.mem_Y.mp hcY) hkS
            · intro hp; subst hp; rw [show flip a d.p = x from flip_self x d.p] at hkS; exact (G.mem_Y.mp hxY) hkS
      · rintro (⟨h2, h1, hq, hp⟩ | ⟨_, hkS⟩)
        · exact (d.hotherAB k hp hq h1 h2).1
        · exact hkS
    have hdisj : Disjoint K (({d.i0, d.j0} : Finset (Fin n)).filter (fun k => flip a k ∈ G.S)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have h1 := (Finset.mem_erase.mp hk1).1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk1).2).1
      have h3 := (Finset.mem_filter.mp hk2).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl <;> [exact h2 rfl; exact h1 rfl]
    change (Finset.univ.filter fun k : Fin n => flip a k ∈ G.S).card = _
    rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_filter, Finset.sum_pair d.hi0j0]
    omega
  have hSb : G.sDeg b = K.card + (if flip b d.i0 ∈ G.S then 1 else 0) + (if flip b d.j0 ∈ G.S then 1 else 0) := by
    have hEq : (Finset.univ.filter fun k : Fin n => flip b k ∈ G.S) =
        K ∪ ({d.i0, d.j0} : Finset (Fin n)).filter (fun k => flip b k ∈ G.S) := by
      ext k
      simp only [K, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        true_and, and_true, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hkS
        by_cases h1 : k = d.i0
        · right; exact ⟨Or.inl h1, hkS⟩
        · by_cases h2 : k = d.j0
          · right; exact ⟨Or.inr h2, hkS⟩
          · left
            refine ⟨h2, h1, ?_, ?_⟩
            · intro hq; subst hq; rw [show flip b d.q = x from flip_self x d.q] at hkS; exact (G.mem_Y.mp hxY) hkS
            · intro hp; subst hp; rw [show flip b d.p = c from flip_comm x d.q d.p] at hkS; exact (G.mem_Y.mp hcY) hkS
      · rintro (⟨h2, h1, hq, hp⟩ | ⟨_, hkS⟩)
        · exact (d.hotherAB k hp hq h1 h2).2.1
        · exact hkS
    have hdisj : Disjoint K (({d.i0, d.j0} : Finset (Fin n)).filter (fun k => flip b k ∈ G.S)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have h1 := (Finset.mem_erase.mp hk1).1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk1).2).1
      have h3 := (Finset.mem_filter.mp hk2).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl <;> [exact h2 rfl; exact h1 rfl]
    change (Finset.univ.filter fun k : Fin n => flip b k ∈ G.S).card = _
    rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_filter, Finset.sum_pair d.hi0j0]
    omega
  have hi0_sum : (if flip a d.i0 ∈ G.S then 1 else 0) + (if flip b d.i0 ∈ G.S then 1 else 0) = 1 := by
    rcases d.hi0_xor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2' : flip b d.i0 ∉ G.S := G.mem_Y.mp h2
      simp [a, b, h1, h2']
    · have h1' : flip a d.i0 ∉ G.S := G.mem_Y.mp h1
      simp [a, b, h1', h2]
  have hj0_sum : (if flip a d.j0 ∈ G.S then 1 else 0) + (if flip b d.j0 ∈ G.S then 1 else 0) = 1 := by
    rcases d.hj0_xor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2' : flip b d.j0 ∉ G.S := G.mem_Y.mp h2
      simp [a, b, h1, h2']
    · have h1' : flip a d.j0 ∉ G.S := G.mem_Y.mp h1
      simp [a, b, h1', h2]
  refine ⟨hc_le, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Claim A.3: Balanced `r(x) = 1` vertices in `Y_{n-2}°` have pairwise disjoint `{a, b} ⊆ Y_{n-3}`,
giving `2|B| ≤ y_{n-3}`. -/
private lemma balanced_card_bound (hn : 7 ≤ n) (h8 : 8 < G.S.card) :
    let B := (G.Ym (n - 2)).filter fun x =>
      G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner (by omega) x ∈ G.Y ∧
      ∀ p : Fin n, flip x p ∈ G.Y → G.sDeg (flip x p) = n - 3
    2 * B.card ≤ G.ym (n - 3) := by
  intro B
  -- Every x ∈ B has 2 neighbors in Y_{n-3}, and every a ∈ Y_{n-3} has at most 1 neighbor in B!
  have h1 : 2 * B.card ≤ ∑ x ∈ B, ((G.Ym (n - 3)).filter (Adj x)).card := by
    calc 2 * B.card = ∑ _x ∈ B, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ x ∈ B, ((G.Ym (n - 3)).filter (Adj x)).card := by
        apply Finset.sum_le_sum; intro x hx
        have hx' := Finset.mem_filter.mp hx
        obtain ⟨p, q, hpq, hpY, hqY, _⟩ := G.yn2_exists_pair (by omega) hx'.1
        have hsub : ({flip x p, flip x q} : Finset _) ⊆ (G.Ym (n - 3)).filter (Adj x) := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpY, hx'.2.2.2.2 p hpY⟩, adj_flip x p⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqY, hx'.2.2.2.2 q hqY⟩, adj_flip x q⟩
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair (fun h => hpq (flip_inj_coord h))] at hc
  have h2 : ∑ x ∈ B, ((G.Ym (n - 3)).filter (Adj x)).card =
      ∑ a ∈ G.Ym (n - 3), (B.filter (Adj a)).card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro x _; simp [adj_symm]
  have h3 : ∑ a ∈ G.Ym (n - 3), (B.filter (Adj a)).card ≤ ∑ _a ∈ G.Ym (n - 3), 1 := by
    apply Finset.sum_le_sum; intro a ha
    apply Finset.card_le_one.mpr
    intro x hx x' hx'
    by_contra hxx'
    have hxB := (Finset.mem_filter.mp hx).1
    have hadj : Adj a x := (Finset.mem_filter.mp hx).2
    have hx'B := (Finset.mem_filter.mp hx').1
    have hadj' : Adj a x' := (Finset.mem_filter.mp hx').2
    have hxF := Finset.mem_filter.mp hxB
    have hx'F := Finset.mem_filter.mp hx'B
    obtain ⟨d⟩ := G.yn2_r1_data (by omega) h8 hxF.1 hxF.2.1 hxF.2.2.1
    have hcY : flip (flip x d.p) d.q ∈ G.Y := (G.yn2Corner_eq (by omega) hxF.1 d) ▸ hxF.2.2.2.1
    have hdeg := G.yn2_r1_degrees hn hxF.1 d hcY
    -- Since a ∈ Y and Adj a x, a = flip x d.p or a = flip x d.q. WLOG handle both symmetrically.
    have haY : a ∈ G.Y := (Finset.mem_filter.mp ha).1
    have has : G.sDeg a = n - 3 := (Finset.mem_filter.mp ha).2
    obtain ⟨r, hr⟩ := adj_iff_exists_flip.mp (adj_symm.mpr hadj)
    have hr_pq : r = d.p ∨ r = d.q := by
      by_contra hnot; push Not at hnot
      exact (G.mem_Y.mp haY) (hr ▸ d.hallS r hnot.1 hnot.2)
    -- Symmetric helper given p0, q0 with a = flip x p0, c = flip a q0
    have hcontra : ∀ (p0 q0 : Fin n), p0 ≠ q0 → a = flip x p0 →
        flip x q0 ∈ G.Y → flip (flip x p0) q0 ∈ G.Y →
        (∀ k, k ≠ p0 → k ≠ q0 → k ≠ d.i0 → k ≠ d.j0 → flip a k ∈ G.S) →
        G.sDeg (flip (flip x p0) q0) ≤ 2 →
        False := by
      intro p0 q0 hp0q0 ha_eq hq0Y hc0Y hotherA hcs
      have ha_other : flip a d.i0 ∈ G.Y ∨ flip a d.j0 ∈ G.Y := by
        by_contra hnot; push Not at hnot
        simp only [mem_Y] at hnot
        have h1 : flip a d.i0 ∈ G.S := Classical.byContradiction hnot.1
        have h2 : flip a d.j0 ∈ G.S := Classical.byContradiction hnot.2
        have hsub : (Finset.univ.erase p0).erase q0 ⊆ Finset.univ.filter (fun k => flip a k ∈ G.S) := by
          intro k hk
          have hkq : k ≠ q0 := (Finset.mem_erase.mp hk).1
          have hkp : k ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases hki : k = d.i0
          · rwa [hki]
          · by_cases hkj : k = d.j0
            · rwa [hkj]
            · exact hotherA k hkp hkq hki hkj
        have hc := Finset.card_le_card hsub
        have hqIn : q0 ∈ Finset.univ.erase p0 := Finset.mem_erase.mpr ⟨hp0q0.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hqIn, Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_fin, Nat.sub_sub] at hc
        change n - 2 ≤ G.sDeg a at hc
        omega
      -- Among {d.i0, d.j0}, one (say kY) has flip a kY ∈ Y and the other (kS) has flip a kS ∈ S!
      have hex : ∃ kS kY : Fin n, ((kS = d.i0 ∧ kY = d.j0) ∨ (kS = d.j0 ∧ kY = d.i0)) ∧
          flip a kS ∈ G.S ∧ flip a kY ∈ G.Y := by
        rcases ha_other with hiY | hjY
        · by_cases hjS : flip a d.j0 ∈ G.S
          · exact ⟨d.j0, d.i0, Or.inr ⟨rfl, rfl⟩, hjS, hiY⟩
          · -- Both in Y => yDeg a ≥ 4, contradicting sDeg a = n - 3!
            have hsub : ({p0, q0, d.i0, d.j0} : Finset _) ⊆ Finset.univ.filter (fun k => flip a k ∈ G.Y) := by
              intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hk with rfl | rfl | rfl | rfl
              · rw [ha_eq, flip_self]; exact (Finset.mem_filter.mp hxF.1).1
              · rw [ha_eq]; exact hc0Y
              · exact hiY
              · exact G.mem_Y.mpr hjS
            have hp_pq : p0 = d.p ∨ p0 = d.q := by
              by_contra h'; push Not at h'; exact (G.mem_Y.mp haY) (ha_eq ▸ d.hallS p0 h'.1 h'.2)
            have hq_pq : q0 = d.p ∨ q0 = d.q := by
              by_contra h'; push Not at h'; exact (G.mem_Y.mp hq0Y) (d.hallS q0 h'.1 h'.2)
            have hp0i : p0 ≠ d.i0 := by rcases hp_pq with rfl | rfl <;> [exact d.hi0p.symm; exact d.hi0q.symm]
            have hp0j : p0 ≠ d.j0 := by rcases hp_pq with rfl | rfl <;> [exact d.hj0p.symm; exact d.hj0q.symm]
            have hq0i : q0 ≠ d.i0 := by rcases hq_pq with rfl | rfl <;> [exact d.hi0p.symm; exact d.hi0q.symm]
            have hq0j : q0 ≠ d.j0 := by rcases hq_pq with rfl | rfl <;> [exact d.hj0p.symm; exact d.hj0q.symm]
            have hc := Finset.card_le_card hsub
            have h4 : ({p0, q0, d.i0, d.j0} : Finset _).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair d.hi0j0]
              · simp [hq0i, hq0j]
              · simp [hp0q0, hp0i, hp0j]
            rw [h4] at hc
            have hsy := G.sDeg_add_yDeg a
            change 4 ≤ G.yDeg a at hc
            omega
        · by_cases hiS : flip a d.i0 ∈ G.S
          · exact ⟨d.i0, d.j0, Or.inl ⟨rfl, rfl⟩, hiS, hjY⟩
          · have hsub : ({p0, q0, d.i0, d.j0} : Finset _) ⊆ Finset.univ.filter (fun k => flip a k ∈ G.Y) := by
              intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hk with rfl | rfl | rfl | rfl
              · rw [ha_eq, flip_self]; exact (Finset.mem_filter.mp hxF.1).1
              · rw [ha_eq]; exact hc0Y
              · exact G.mem_Y.mpr hiS
              · exact hjY
            have hp0i : p0 ≠ d.i0 := by
              have hp_pq : p0 = d.p ∨ p0 = d.q := by
                by_contra h'; push Not at h'
                exact (G.mem_Y.mp haY) (ha_eq ▸ d.hallS p0 h'.1 h'.2)
              rcases hp_pq with rfl | rfl <;> [exact d.hi0p.symm; exact d.hi0q.symm]
            have hp0j : p0 ≠ d.j0 := by
              have hp_pq : p0 = d.p ∨ p0 = d.q := by
                by_contra h'; push Not at h'
                exact (G.mem_Y.mp haY) (ha_eq ▸ d.hallS p0 h'.1 h'.2)
              rcases hp_pq with rfl | rfl <;> [exact d.hj0p.symm; exact d.hj0q.symm]
            have hq0i : q0 ≠ d.i0 := by
              have hq_pq : q0 = d.p ∨ q0 = d.q := by
                by_contra h'; push Not at h'
                exact (G.mem_Y.mp hq0Y) (d.hallS q0 h'.1 h'.2)
              rcases hq_pq with rfl | rfl <;> [exact d.hi0p.symm; exact d.hi0q.symm]
            have hq0j : q0 ≠ d.j0 := by
              have hq_pq : q0 = d.p ∨ q0 = d.q := by
                by_contra h'; push Not at h'
                exact (G.mem_Y.mp hq0Y) (d.hallS q0 h'.1 h'.2)
              rcases hq_pq with rfl | rfl <;> [exact d.hj0p.symm; exact d.hj0q.symm]
            have hc := Finset.card_le_card hsub
            have h4 : ({p0, q0, d.i0, d.j0} : Finset _).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair d.hi0j0]
              · simp [hq0i, hq0j]
              · simp [hp0q0, hp0i, hp0j]
            rw [h4] at hc
            have hsy := G.sDeg_add_yDeg a
            change 4 ≤ G.yDeg a at hc
            omega
      obtain ⟨kS, kY, hkPair, hkSS, hkYY⟩ := hex
      -- Now a's Y-neighbors are ONLY {x, flip a q0, flip a kY}!
      obtain ⟨r', hr'⟩ := adj_iff_exists_flip.mp hadj'
      have hx'Y : x' ∈ G.Y := (Finset.mem_filter.mp hx'F.1).1
      have hr'_eq : r' = kY := by
        by_contra hne
        by_cases h1 : r' = p0
        · subst h1; rw [ha_eq, flip_self] at hr'; exact hxx' hr'.symm
        · by_cases h2 : r' = q0
          · subst h2; rw [ha_eq] at hr'
            have hx's : G.sDeg x' = n - 2 := (Finset.mem_filter.mp hx'F.1).2
            rw [hr'] at hx's; omega
          · by_cases h3 : r' = kS
            · subst h3; exact (G.mem_Y.mp hx'Y) (hr' ▸ hkSS)
            · have hi' : r' ≠ d.i0 := by rcases hkPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h3; exact hne]
              have hj' : r' ≠ d.j0 := by rcases hkPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact h3]
              exact (G.mem_Y.mp hx'Y) (hr' ▸ hotherA r' h1 h2 hi' hj')
      rw [hr'_eq] at hr'
      -- Now apply no_four_cycle at v0 = flip x kS ∈ S with flips by kY and p0!
      have hkSp0 : kS ≠ p0 := by
        have hp_pq : p0 = d.p ∨ p0 = d.q := by
          by_contra h'; push Not at h'; exact (G.mem_Y.mp haY) (ha_eq ▸ d.hallS p0 h'.1 h'.2)
        rcases hkPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hp_pq with rfl | rfl <;>
          [exact d.hi0p; exact d.hi0q; exact d.hj0p; exact d.hj0q]
      have hkSq0 : kS ≠ q0 := by
        have hq_pq : q0 = d.p ∨ q0 = d.q := by
          by_contra h'; push Not at h'; exact (G.mem_Y.mp hq0Y) (d.hallS q0 h'.1 h'.2)
        rcases hkPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hq_pq with rfl | rfl <;>
          [exact d.hi0p; exact d.hi0q; exact d.hj0p; exact d.hj0q]
      have hkYp0 : kY ≠ p0 := by
        have hp_pq : p0 = d.p ∨ p0 = d.q := by
          by_contra h'; push Not at h'; exact (G.mem_Y.mp haY) (ha_eq ▸ d.hallS p0 h'.1 h'.2)
        rcases hkPair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hp_pq with rfl | rfl <;>
          [exact d.hj0p; exact d.hj0q; exact d.hi0p; exact d.hi0q]
      have hkSkY : kS ≠ kY := by rcases hkPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact d.hi0j0; exact d.hi0j0.symm]
      have hv0S : flip x kS ∈ G.S := by
        rcases hkPair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact d.hallS d.i0 d.hi0p d.hi0q
        · exact d.hallS d.j0 d.hj0p d.hj0q
      have hv1S : flip (flip x kS) kY ∈ G.S := by
        rcases hkPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact d.hpairS
        · rw [flip_comm]; exact d.hpairS
      have hv2S : flip (flip x kS) p0 ∈ G.S := by
        rw [flip_comm, ← ha_eq]; exact hkSS
      have h4not := G.no_four_cycle (by omega) hkYp0 hv0S hv1S hv2S
      -- Note flip (flip (flip x kS) kY) p0 = flip x' kS!
      have hfx' : flip x' kS ∈ G.Y := by
        apply G.mem_Y.mpr
        rw [hr', ha_eq]
        have : flip (flip (flip x p0) kY) kS = flip (flip (flip x kS) kY) p0 := by
          funext l; simp only [flip]; by_cases l = p0 <;> by_cases l = kY <;> by_cases l = kS <;> simp_all
        rw [this]; exact h4not
      -- Also flip x' kY = a ∈ Y!
      have hfx'Y : flip x' kY ∈ G.Y := by rw [hr', flip_self]; exact haY
      -- So x' ∈ Y_{n-2} has its two Y-neighbors at kY and kS, hence yn2Corner x' = flip (flip x' kY) kS = flip a kS ∈ S!
      obtain ⟨d'⟩ := G.yn2_r1_data (by omega) h8 hx'F.1 hx'F.2.1 hx'F.2.2.1
      have hc'_eq : G.yn2Corner (by omega) x' = flip a kS := by
        rw [G.yn2Corner_eq (by omega) hx'F.1 d']
        have h1 : kY = d'.p ∨ kY = d'.q := by
          by_contra hnot; push Not at hnot; exact (G.mem_Y.mp hfx'Y) (d'.hallS kY hnot.1 hnot.2)
        have h2 : kS = d'.p ∨ kS = d'.q := by
          by_contra hnot; push Not at hnot; exact (G.mem_Y.mp hfx' ) (d'.hallS kS hnot.1 hnot.2)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hkSkY.symm
        · rw [← h1, ← h2, hr', flip_self]
        · rw [← h1, ← h2, flip_comm, hr', flip_self]
        · exact absurd (h1.trans h2.symm) hkSkY.symm
      exact (G.mem_Y.mp (hc'_eq ▸ hx'F.2.2.2.1)) hkSS
    rcases hr_pq with rfl | rfl
    · exact hcontra d.p d.q d.hpq hr d.hbY hcY
        (fun k hkp hkq hki hkj => hr ▸ (d.hotherAB k hkp hkq hki hkj).1) hdeg.1
    · exact hcontra d.q d.p d.hpq.symm hr d.haY (by rw [flip_comm]; exact hcY)
        (fun k hkq hkp hki hkj => hr ▸ (d.hotherAB k hkp hkq hki hkj).2.1) (by rw [flip_comm]; exact hdeg.1)
  rw [Finset.sum_const, smul_eq_mul, mul_one, ← ym] at h3
  omega

/-- Claim A.4: For an unbalanced `x ∈ Y_{n-2}°` with companion `a ∈ Y_{n-2}`:
1. `x` is the unique neighbor of `a` in `Y_{n-2}` (so `x ↦ a` is injective).
2. If `ε_1(a) = 0`, then `twoR a ≥ n - 4` (hence `≥ 4` for `n ≥ 7`, `≥ 6` for `n ≥ 9`). -/
private lemma unbalanced_companion_props (hn : 7 ≤ n) (h8 : 8 < G.S.card)
    {x : Fin n → Bool} (hx : x ∈ G.Ym (n - 2)) (heps : G.eps1 x = 0) (hr1 : G.twoR x = 2)
    (hcY : G.yn2Corner (by omega) x ∈ G.Y)
    {p : Fin n} (hp : flip x p ∈ G.Ym (n - 2)) :
    (∀ x' ∈ G.Ym (n - 2), Adj (flip x p) x' → x' = x) ∧
    (G.eps1 (flip x p) = 0 → n - 4 ≤ G.twoR (flip x p)) := by
  obtain ⟨d⟩ := G.yn2_r1_data (by omega) h8 hx heps hr1
  have hcY' : flip (flip x d.p) d.q ∈ G.Y := (G.yn2Corner_eq (by omega) hx d) ▸ hcY
  have hdeg := G.yn2_r1_degrees hn hx d hcY'
  have haY : flip x p ∈ G.Y := (Finset.mem_filter.mp hp).1
  have has : G.sDeg (flip x p) = n - 2 := (Finset.mem_filter.mp hp).2
  have hp_pq : p = d.p ∨ p = d.q := by
    by_contra hnot; push Not at hnot
    exact (G.mem_Y.mp haY) (d.hallS p hnot.1 hnot.2)
  let q0 : Fin n := if p = d.p then d.q else d.p
  have hpq0 : p ≠ q0 := by rcases hp_pq with rfl | rfl <;> simp [q0, d.hpq, d.hpq.symm]
  have hc_eq : flip (flip x p) q0 = flip (flip x d.p) d.q := by
    rcases hp_pq with rfl | rfl <;> simp [q0, d.hpq.symm, flip_comm]
  have hcY0 : flip (flip x p) q0 ∈ G.Y := hc_eq ▸ hcY'
  have hcs : G.sDeg (flip (flip x p) q0) ≤ 2 := hc_eq ▸ hdeg.1
  let a := flip x p
  -- The two Y-neighbors of a are ONLY x = flip a p and c = flip a q0!
  have ha_nbrs : ∀ r : Fin n, flip a r ∈ G.Y → r = p ∨ r = q0 := by
    intro r hr
    by_contra hnot; push Not at hnot
    have hsub : ({p, q0, r} : Finset _) ⊆ Finset.univ.filter (fun k => flip a k ∈ G.Y) := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hk with hk | hk | hk
      · rw [hk, show flip a p = x from flip_self x p]; exact (Finset.mem_filter.mp hx).1
      · rw [hk]; exact hcY0
      · rw [hk]; exact hr
    have hc := Finset.card_le_card hsub
    have h3 : ({p, q0, r} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hnot.2)]
      simp [hpq0, Ne.symm hnot.1]
    rw [h3] at hc
    have hsy := G.sDeg_add_yDeg a
    change 3 ≤ G.yDeg a at hc
    change G.sDeg a = n - 2 at has
    omega
  constructor
  · -- Part 1: uniqueness of Y_{n-2}-neighbor of a
    intro x' hx' hadj
    obtain ⟨r, rfl⟩ := adj_iff_exists_flip.mp hadj
    rcases ha_nbrs r (Finset.mem_filter.mp hx').1 with hr | hr
    · rw [hr]; exact flip_self x p
    · rw [hr] at hx'
      have hx's : G.sDeg (flip a q0) = n - 2 := (Finset.mem_filter.mp hx').2
      change G.sDeg (flip a q0) ≤ 2 at hcs
      omega
  · -- Part 2: if eps1 a = 0, then n - 4 ≤ twoR a
    intro hepsA
    have hnoE0A : ∀ k : Fin n, flip a k ∉ G.E0 := by
      intro k hE
      have hpos : 0 < G.eps1 a := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
      change G.eps1 a = 0 at hepsA; omega
    let K := (((Finset.univ.erase d.p).erase d.q).erase d.i0).erase d.j0
    have hKcard : K.card = n - 4 := by
      have h1 : d.q ∈ Finset.univ.erase d.p := Finset.mem_erase.mpr ⟨d.hpq.symm, Finset.mem_univ _⟩
      have h2 : d.i0 ∈ (Finset.univ.erase d.p).erase d.q := Finset.mem_erase.mpr ⟨d.hi0q, Finset.mem_erase.mpr ⟨d.hi0p, Finset.mem_univ _⟩⟩
      have h3 : d.j0 ∈ ((Finset.univ.erase d.p).erase d.q).erase d.i0 :=
        Finset.mem_erase.mpr ⟨d.hi0j0.symm, Finset.mem_erase.mpr ⟨d.hj0q, Finset.mem_erase.mpr ⟨d.hj0p, Finset.mem_univ _⟩⟩⟩
      rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; simp [Nat.sub_sub]
    -- For each k ∈ K, flip a k ∈ S \ E0 has deg 2; one neighbor is flip x k (coord p),
    -- cannot be a (coord k) or flip c k (coord q0), so the 2nd neighbor gives (k, l) in twoR a!
    let P := Finset.univ.filter fun r : Fin n × Fin n =>
      r.1 ≠ r.2 ∧ flip a r.1 ∈ G.S ∧ flip a r.2 ∈ G.S ∧ flip (flip a r.1) r.2 ∈ G.S
    have hK_sub : K ⊆ P.image Prod.fst := by
      intro k hk
      have hkj : k ≠ d.j0 := (Finset.mem_erase.mp hk).1
      have hki : k ≠ d.i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkq : k ≠ d.q := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
      have hkp : k ≠ d.p := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).2).1
      have hoth := d.hotherAB k hkp hkq hki hkj
      have hakS : flip a k ∈ G.S := by rcases hp_pq with rfl | rfl <;> [exact hoth.1; exact hoth.2.1]
      have hxkS : flip x k ∈ G.S := d.hallS k hkp hkq
      have hdeg := G.sDeg_of_mem_S hakS
      simp only [hnoE0A k, ↓reduceIte] at hdeg
      have hpIn : p ∈ Finset.univ.filter (fun l : Fin n => flip (flip a k) l ∈ G.S) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [flip_comm, show flip a p = x from flip_self x p]; exact hxkS
      have hpos : 0 < ((Finset.univ.filter fun l : Fin n => flip (flip a k) l ∈ G.S).erase p).card := by
        have := Finset.card_erase_add_one hpIn; change (Finset.univ.filter fun l : Fin n => flip (flip a k) l ∈ G.S).card = 2 at hdeg; omega
      obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
      have hlp : l ≠ p := (Finset.mem_erase.mp hl).1
      have hlS : flip (flip a k) l ∈ G.S := (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
      have hlk : l ≠ k := by
        intro h; subst h; rw [flip_self] at hlS; exact (G.mem_Y.mp haY) hlS
      have hlq0 : l ≠ q0 := by
        intro h; subst h
        have : flip (flip a k) q0 = flip (flip (flip x d.p) d.q) k := by
          rw [flip_comm, hc_eq]
        rw [this] at hlS; exact (G.mem_Y.mp hoth.2.2) hlS
      have halS : flip a l ∈ G.S := by
        by_contra hnot
        rcases ha_nbrs l (G.mem_Y.mpr hnot) with rfl | rfl <;> [exact hlp rfl; exact hlq0 rfl]
      exact Finset.mem_image.mpr ⟨(k, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlk.symm, hakS, halS, hlS⟩, rfl⟩
    calc n - 4 = K.card := hKcard.symm
      _ ≤ (P.image Prod.fst).card := Finset.card_le_card hK_sub
      _ ≤ P.card := Finset.card_image_le

/-! ### Main `C3` (`Y_{n-1}, Y_{n-2}, Y_{n-3}`) theorems for coils and open snakes -/

/-- Unified `Y_{n-2}` deficit bound for `n ≥ 9` and `|S| > 4(n - 2)`:
`4 y_{n-2} - ∑_{x ∈ Y_{n-2}} twoR x ≤ y_{n-3} + 6 ∑_{x ∈ Y_{n-2}} ε_1(x) + 2 |E_0|`. -/
private theorem yn2_deficit_ge9 (hn : 9 ≤ n) (hbig : 4 * (n - 2) < G.S.card) :
    4 * (G.ym (n - 2) : Int) - ∑ x ∈ G.Ym (n - 2), (G.twoR x : Int) ≤
      (G.ym (n - 3) : Int) + 6 * ∑ x ∈ G.Ym (n - 2), (G.eps1 x : Int) + 2 * (G.E0.card : Int) := by
  have h8 : 8 < G.S.card := by omega
  let D1 := (G.Ym (n - 2)).filter fun x => 1 ≤ G.eps1 x
  let Ec := (G.Ym (n - 2)).filter fun x => G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner (by omega) x ∈ G.E0
  let B := (G.Ym (n - 2)).filter fun x =>
    G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner (by omega) x ∈ G.Y ∧
    ∀ p : Fin n, flip x p ∈ G.Y → G.sDeg (flip x p) = n - 3
  let U := (G.Ym (n - 2)).filter fun x =>
    G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner (by omega) x ∈ G.Y ∧
    ∃ p : Fin n, flip x p ∈ G.Ym (n - 2)
  -- Companion map on U: maps each x ∈ U to its unique neighbor a ∈ Y_{n-2}
  let comp (x : Fin n → Bool) : Fin n → Bool :=
    if h : ∃ p : Fin n, flip x p ∈ G.Ym (n - 2) then flip x (Classical.choose h) else x
  have hcomp_mem : ∀ x ∈ U, comp x ∈ G.Ym (n - 2) ∧ Adj x (comp x) := by
    intro x hx
    have hex : ∃ p : Fin n, flip x p ∈ G.Ym (n - 2) := (Finset.mem_filter.mp hx).2.2.2.2
    simp only [comp, hex, ↓reduceDIte]
    exact ⟨Classical.choose_spec hex, adj_flip x _⟩
  have hcomp_inj : Set.InjOn comp U := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁F := Finset.mem_filter.mp hx₁
    have hx₂F := Finset.mem_filter.mp hx₂
    have hex₁ := hx₁F.2.2.2.2
    have hprop := G.unbalanced_companion_props (by omega) h8 hx₁F.1 hx₁F.2.1 hx₁F.2.2.1 hx₁F.2.2.2.1 (Classical.choose_spec hex₁)
    have h1 : comp x₁ = flip x₁ (Classical.choose hex₁) := by simp [comp, hex₁]
    have hadj2 : Adj (comp x₁) x₂ := heq ▸ adj_symm.mpr (hcomp_mem x₂ hx₂).2
    exact (hprop.1 x₂ hx₂F.1 (h1 ▸ hadj2)).symm
  -- Split U into U_bad (comp x ∈ D1) and U_good (comp x ∉ D1, so twoR (comp x) ≥ 6!)
  let Ubad := U.filter fun x => comp x ∈ D1
  let Ugood := U.filter fun x => comp x ∉ D1
  let Cgood := Ugood.image comp
  -- Every a ∈ Cgood has eps1 a = 0 and twoR a ≥ 6!
  have hCgood_props : ∀ a ∈ Cgood, a ∈ G.Ym (n - 2) ∧ G.eps1 a = 0 ∧ 6 ≤ G.twoR a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    have hxU := (Finset.mem_filter.mp hx).1
    have hnotD1 := (Finset.mem_filter.mp hx).2
    have hxF := Finset.mem_filter.mp hxU
    have hex := hxF.2.2.2.2
    have haYm : comp x ∈ G.Ym (n - 2) := (hcomp_mem x hxU).1
    have haEps : G.eps1 (comp x) = 0 := by
      by_contra hne
      exact hnotD1 (Finset.mem_filter.mpr ⟨haYm, by omega⟩)
    have hprop := G.unbalanced_companion_props (by omega) h8 hxF.1 hxF.2.1 hxF.2.2.1 hxF.2.2.2.1 (Classical.choose_spec hex)
    have h1 : comp x = flip x (Classical.choose hex) := by simp [comp, hex]
    have hge : n - 4 ≤ G.twoR (comp x) := h1 ▸ hprop.2 (h1 ▸ haEps)
    have heven := G.even_twoR (comp x)
    exact ⟨haYm, haEps, by omega⟩
  -- Every x ∈ Y_{n-2} \ (D1 ∪ Ec ∪ B ∪ U ∪ Cgood) has twoR x ≥ 4!
  have hUbad_le : Ubad.card ≤ D1.card := by
    have himg : Ubad.image comp ⊆ D1 := by
      intro a ha; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; exact (Finset.mem_filter.mp hx).2
    have hinj : Set.InjOn comp Ubad := hcomp_inj.mono (Finset.filter_subset _ _)
    calc Ubad.card = (Ubad.image comp).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ D1.card := Finset.card_le_card himg
  have hCgood_card : Cgood.card = Ugood.card :=
    Finset.card_image_of_injOn (hcomp_inj.mono (Finset.filter_subset _ _))
  -- Pointwise upper bound on (4 - twoR x) for EVERY x ∈ Y_{n-2}:
  have hpt : ∀ x ∈ G.Ym (n - 2),
      (4 : Int) - (G.twoR x : Int) ≤
        (if x ∈ D1 then 4 else 0) +
        (if x ∈ Ec then 2 else 0) +
        (if x ∈ B then 2 else 0) +
        (if x ∈ Ubad then 2 else 0) +
        (if x ∈ Ugood then 2 else 0) +
        (if x ∈ Cgood then -2 else 0) := by
    intro x hx
    by_cases hxD1 : x ∈ D1
    · have hnotEc : x ∉ Ec := fun h => by have := (Finset.mem_filter.mp hxD1).2; have := (Finset.mem_filter.mp h).2.1; omega
      have hnotB : x ∉ B := fun h => by have := (Finset.mem_filter.mp hxD1).2; have := (Finset.mem_filter.mp h).2.1; omega
      have hnotU : x ∉ U := fun h => by have := (Finset.mem_filter.mp hxD1).2; have := (Finset.mem_filter.mp h).2.1; omega
      have hnotUb : x ∉ Ubad := fun h => hnotU (Finset.mem_filter.mp h).1
      have hnotUg : x ∉ Ugood := fun h => hnotU (Finset.mem_filter.mp h).1
      have hnotCg : x ∉ Cgood := fun h => by have := (Finset.mem_filter.mp hxD1).2; have := (hCgood_props x h).2.1; omega
      simp only [hxD1, hnotEc, hnotB, hnotUb, hnotUg, hnotCg, ↓reduceIte]
      omega
    · have heps0 : G.eps1 x = 0 := by
        by_contra hne; exact hxD1 (Finset.mem_filter.mpr ⟨hx, by omega⟩)
      by_cases hxCg : x ∈ Cgood
      · have hge6 := (hCgood_props x hxCg).2.2
        have hnotEc : x ∉ Ec := fun h => by have := (Finset.mem_filter.mp h).2.2.1; omega
        have hnotB : x ∉ B := fun h => by have := (Finset.mem_filter.mp h).2.2.1; omega
        have hnotU : x ∉ U := fun h => by have := (Finset.mem_filter.mp h).2.2.1; omega
        have hnotUb : x ∉ Ubad := fun h => hnotU (Finset.mem_filter.mp h).1
        have hnotUg : x ∉ Ugood := fun h => hnotU (Finset.mem_filter.mp h).1
        simp only [hxD1, hnotEc, hnotB, hnotUb, hnotUg, hxCg, ↓reduceIte]
        omega
      · have hge2 := G.yn2_twoR_pos (by omega) hbig hx heps0
        have heven := G.even_twoR x
        by_cases hr2 : G.twoR x = 2
        · -- x has eps1 = 0, twoR = 2, so it falls in Ec, B, or U!
          obtain ⟨d⟩ := G.yn2_r1_data (by omega) h8 hx heps0 hr2
          by_cases hcE0 : G.yn2Corner (by omega) x ∈ G.E0
          · have hxEc : x ∈ Ec := Finset.mem_filter.mpr ⟨hx, heps0, hr2, hcE0⟩
            simp only [hxD1, hxEc, hxCg, ↓reduceIte]
            split <;> split <;> split <;> omega
          · have hcY : G.yn2Corner (by omega) x ∈ G.Y := by
              rw [G.yn2Corner_eq (by omega) hx d]
              apply G.mem_Y.mpr
              intro hS
              exact d.hc_not_int (Finset.mem_sdiff.mpr ⟨hS, (G.yn2Corner_eq (by omega) hx d) ▸ hcE0⟩)
            have hdeg := G.yn2_r1_degrees (by omega) hx d ((G.yn2Corner_eq (by omega) hx d) ▸ hcY)
            by_cases hU : ∃ p : Fin n, flip x p ∈ G.Ym (n - 2)
            · have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx, heps0, hr2, hcY, hU⟩
              by_cases hUb : comp x ∈ D1
              · have hxUb : x ∈ Ubad := Finset.mem_filter.mpr ⟨hxU, hUb⟩
                simp only [hxD1, hxUb, hxCg, ↓reduceIte]
                split <;> split <;> split <;> omega
              · have hxUg : x ∈ Ugood := Finset.mem_filter.mpr ⟨hxU, hUb⟩
                simp only [hxD1, hxUg, hxCg, ↓reduceIte]
                split <;> split <;> split <;> omega
            · -- Neither a nor b is in Y_{n-2}, so both have sDeg = n - 3 => x ∈ B!
              have hbal : ∀ r : Fin n, flip x r ∈ G.Y → G.sDeg (flip x r) = n - 3 := by
                intro r hr
                have hr_pq : r = d.p ∨ r = d.q := by
                  by_contra hnot; push Not at hnot; exact (G.mem_Y.mp hr) (d.hallS r hnot.1 hnot.2)
                have hna : G.sDeg (flip x d.p) ≠ n - 2 := fun h => hU ⟨d.p, Finset.mem_filter.mpr ⟨d.haY, h⟩⟩
                have hnb : G.sDeg (flip x d.q) ≠ n - 2 := fun h => hU ⟨d.q, Finset.mem_filter.mpr ⟨d.hbY, h⟩⟩
                rcases hr_pq with rfl | rfl <;> omega
              have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hx, heps0, hr2, hcY, hbal⟩
              simp only [hxD1, hxB, hxCg, ↓reduceIte]
              split <;> split <;> split <;> omega
        · -- twoR x ≥ 4, so 4 - twoR x ≤ 0!
          have hge4 : 4 ≤ G.twoR x := by omega
          simp only [hxD1, hxCg, ↓reduceIte]
          split <;> split <;> split <;> split <;> omega
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, ← ym] at hsum
  simp only [Finset.sum_add_distrib] at hsum
  have hsub_sum : ∀ (A : Finset (Fin n → Bool)) (c : Int), A ⊆ G.Ym (n - 2) →
      ∑ x ∈ G.Ym (n - 2), (if x ∈ A then c else 0) = c * (A.card : Int) := by
    intro A c hsub
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hCgood_sub : Cgood ⊆ G.Ym (n - 2) := by
    intro a ha; exact (hCgood_props a ha).1
  rw [hsub_sum D1 4 (Finset.filter_subset _ _),
      hsub_sum Ec 2 (Finset.filter_subset _ _),
      hsub_sum B 2 (Finset.filter_subset _ _),
      hsub_sum Ubad 2 ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)),
      hsub_sum Ugood 2 ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)),
      hsub_sum Cgood (-2) hCgood_sub] at hsum
  have hB_le : 2 * B.card ≤ G.ym (n - 3) := G.balanced_card_bound (by omega) h8
  have hEc_le : Ec.card ≤ G.E0.card := G.Ec_card_le_E0 (by omega) h8
  have hD1_le : (D1.card : Int) ≤ ∑ x ∈ G.Ym (n - 2), (G.eps1 x : Int) := by
    calc (D1.card : Int) = ∑ _x ∈ D1, (1 : Int) := by simp
      _ ≤ ∑ x ∈ D1, (G.eps1 x : Int) := Finset.sum_le_sum (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
      _ ≤ ∑ x ∈ G.Ym (n - 2), (G.eps1 x : Int) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  omega

/-- Coil `C3` sharp inequality (`n ≥ 9`, `|S| > 4(n - 2)`):
`cTop n * y_{n-1} + 4 y_{n-2} - y_{n-3} ≤ 2|S|`. -/
public theorem c3_coil_sharp (hn : 9 ≤ n) (hcoil : G.isSnake = false)
    (hbig : 4 * (n - 2) < G.S.card) :
    (cTop n : Int) * (G.ym (n - 1) : Int) + 4 * (G.ym (n - 2) : Int) - (G.ym (n - 3) : Int) ≤
      2 * (G.S.card : Int) := by
  have hdef1 := G.yn1_deficit_bound (by omega) (by omega)
  have hdef2 := G.yn2_deficit_ge9 hn hbig
  have heps1 : ∑ x ∈ G.Ym (n - 1), (G.eps1 x : Int) = 0 :=
    Finset.sum_eq_zero (fun x _ => by simp [G.eps1_eq_zero_of_coil hcoil x])
  have heps2 : ∑ x ∈ G.Ym (n - 2), (G.eps1 x : Int) = 0 :=
    Finset.sum_eq_zero (fun x _ => by simp [G.eps1_eq_zero_of_coil hcoil x])
  have hE0 : G.E0.card = 0 := by have := G.E0_card; simp only [hcoil, Bool.false_eq_true, ↓reduceIte] at this; exact this
  rw [heps1, mul_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, ← ym] at hdef1
  rw [heps2, hE0] at hdef2
  have hdisj : Disjoint (G.Ym (n - 1)) (G.Ym (n - 2)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hsub : G.Ym (n - 1) ∪ G.Ym (n - 2) ⊆ G.Y :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_le : ∑ x ∈ G.Ym (n - 1), G.twoR x + ∑ x ∈ G.Ym (n - 2), G.twoR x ≤ ∑ x ∈ G.Y, G.twoR x := by
    rw [← Finset.sum_union hdisj]; exact Finset.sum_le_sum_of_subset hsub
  have htwoR := G.sum_twoR_Y (by omega)
  simp only [hcoil, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at htwoR
  have hsum_int : (∑ x ∈ G.Ym (n - 1), (G.twoR x : Int)) + (∑ x ∈ G.Ym (n - 2), (G.twoR x : Int)) ≤ 2 * (G.S.card : Int) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add]; exact_mod_cast (hsum_le.trans (le_of_eq htwoR))
  omega

/-- Open-snake `C3` sharp inequality (Theorem 2.6(iii), `n ≥ 9`, `|S| > 4(n - 2)`):
`cTop n * y_{n-1} + 4 y_{n-2} - y_{n-3} - 2|S| ≤ 12n - 12`. -/
public theorem snake_c3_sharp (hn : 9 ≤ n) (hsnake : G.isSnake = true)
    (hbig : 4 * (n - 2) < G.S.card) :
    (cTop n : Int) * (G.ym (n - 1) : Int) + 4 * (G.ym (n - 2) : Int) - (G.ym (n - 3) : Int) -
      2 * (G.S.card : Int) ≤ 12 * (n : Int) - 12 := by
  have hdef1 := G.yn1_deficit_bound (by omega) (by omega)
  have hdef2 := G.yn2_deficit_ge9 hn hbig
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, ← ym] at hdef1
  have hE0 : G.E0.card = 2 := by have := G.E0_card; simp [hsnake] at this; exact this
  rw [hE0] at hdef2
  have hdisj : Disjoint (G.Ym (n - 1)) (G.Ym (n - 2)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hsub : G.Ym (n - 1) ∪ G.Ym (n - 2) ⊆ G.Y :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_le : ∑ x ∈ G.Ym (n - 1), G.twoR x + ∑ x ∈ G.Ym (n - 2), G.twoR x ≤ ∑ x ∈ G.Y, G.twoR x := by
    rw [← Finset.sum_union hdisj]; exact Finset.sum_le_sum_of_subset hsub
  have htwoR := G.sum_twoR_Y (by omega)
  simp only [hsnake, ↓reduceIte] at htwoR
  have hsum_int : (∑ x ∈ G.Ym (n - 1), (G.twoR x : Int)) + (∑ x ∈ G.Ym (n - 2), (G.twoR x : Int)) ≤
      2 * (G.S.card : Int) - 4 := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add]; omega
  have heps_sum : ∑ x ∈ G.Ym (n - 1), (G.eps1 x : Int) + ∑ x ∈ G.Ym (n - 2), (G.eps1 x : Int) ≤
      2 * ((n : Int) - 1) := by
    have h1 : ∑ x ∈ G.Ym (n - 1), G.eps1 x + ∑ x ∈ G.Ym (n - 2), G.eps1 x ≤ ∑ x ∈ G.Y, G.eps1 x := by
      rw [← Finset.sum_union hdisj]; exact Finset.sum_le_sum_of_subset hsub
    have h2 := G.sum_eps1_Y (by omega)
    simp only [hsnake, ↓reduceIte] at h2
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add]
    have : ∑ x ∈ G.Ym (n - 1), G.eps1 x + ∑ x ∈ G.Ym (n - 2), G.eps1 x ≤ 2 * (n - 1) := h1.trans (le_of_eq h2)
    omega
  have he1_nn : (0 : Int) ≤ ∑ x ∈ G.Ym (n - 1), (G.eps1 x : Int) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  split at hdef1 <;> omega

/-- Coil `C3` inequality for `n ≥ 7` (`n ∈ {7, 8}`, `|S| > 4(n - 2)`):
`2 * cTop n * y_{n-1} + 6 y_{n-2} - y_{n-3} ≤ 4|S|`. -/
public theorem c3_coil_n78 (hn : 7 ≤ n) (hcoil : G.isSnake = false)
    (hbig : 4 * (n - 2) < G.S.card) :
    (2 * cTop n : Int) * (G.ym (n - 1) : Int) + 6 * (G.ym (n - 2) : Int) - (G.ym (n - 3) : Int) ≤
      4 * (G.S.card : Int) := by
  have h8 : 8 < G.S.card := by omega
  have hE0 : G.E0 = ∅ := by have := G.E0_card; simpa [hcoil] using this
  let B := (G.Ym (n - 2)).filter fun x =>
    G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner (by omega) x ∈ G.Y ∧
    ∀ p : Fin n, flip x p ∈ G.Y → G.sDeg (flip x p) = n - 3
  let U := (G.Ym (n - 2)).filter fun x =>
    G.eps1 x = 0 ∧ G.twoR x = 2 ∧ G.yn2Corner (by omega) x ∈ G.Y ∧
    ∃ p : Fin n, flip x p ∈ G.Ym (n - 2)
  let comp (x : Fin n → Bool) : Fin n → Bool :=
    if h : ∃ p : Fin n, flip x p ∈ G.Ym (n - 2) then flip x (Classical.choose h) else x
  have hcomp_mem : ∀ x ∈ U, comp x ∈ G.Ym (n - 2) ∧ Adj x (comp x) := by
    intro x hx
    have hex := (Finset.mem_filter.mp hx).2.2.2.2
    simp only [comp, hex, ↓reduceDIte]
    exact ⟨Classical.choose_spec hex, adj_flip x _⟩
  have hcomp_inj : Set.InjOn comp U := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁F := Finset.mem_filter.mp hx₁
    have hx₂F := Finset.mem_filter.mp hx₂
    have hex₁ := hx₁F.2.2.2.2
    have hprop := G.unbalanced_companion_props hn h8 hx₁F.1 hx₁F.2.1 hx₁F.2.2.1 hx₁F.2.2.2.1 (Classical.choose_spec hex₁)
    have h1 : comp x₁ = flip x₁ (Classical.choose hex₁) := by simp [comp, hex₁]
    have hadj2 : Adj (comp x₁) x₂ := heq ▸ adj_symm.mpr (hcomp_mem x₂ hx₂).2
    exact (hprop.1 x₂ hx₂F.1 (h1 ▸ hadj2)).symm
  let C := U.image comp
  have hC_props : ∀ a ∈ C, a ∈ G.Ym (n - 2) ∧ 4 ≤ G.twoR a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    have hxF := Finset.mem_filter.mp hx
    have hex := hxF.2.2.2.2
    have haYm : comp x ∈ G.Ym (n - 2) := (hcomp_mem x hx).1
    have hprop := G.unbalanced_companion_props hn h8 hxF.1 hxF.2.1 hxF.2.2.1 hxF.2.2.2.1 (Classical.choose_spec hex)
    have h1 : comp x = flip x (Classical.choose hex) := by simp [comp, hex]
    have hge : n - 4 ≤ G.twoR (comp x) := h1 ▸ hprop.2 (G.eps1_eq_zero_of_coil hcoil _)
    have heven := G.even_twoR (comp x)
    exact ⟨haYm, by omega⟩
  have hC_card : C.card = U.card := Finset.card_image_of_injOn hcomp_inj
  -- Pointwise: 6 - 2 * twoR x ≤ 2*[x ∈ B] + 2*[x ∈ U] - 2*[x ∈ C]
  have hpt : ∀ x ∈ G.Ym (n - 2),
      (6 : Int) - 2 * (G.twoR x : Int) ≤
        (if x ∈ B then 2 else 0) + (if x ∈ U then 2 else 0) + (if x ∈ C then -2 else 0) := by
    intro x hx
    have heps0 := G.eps1_eq_zero_of_coil hcoil x
    by_cases hxC : x ∈ C
    · have hge4 := (hC_props x hxC).2
      have hnotB : x ∉ B := fun h => by have := (Finset.mem_filter.mp h).2.2.1; omega
      have hnotU : x ∉ U := fun h => by have := (Finset.mem_filter.mp h).2.2.1; omega
      simp only [hnotB, hnotU, hxC, ↓reduceIte]; omega
    · have hge2 := G.yn2_twoR_pos (by omega) hbig hx heps0
      have heven := G.even_twoR x
      by_cases hr2 : G.twoR x = 2
      · obtain ⟨d⟩ := G.yn2_r1_data (by omega) h8 hx heps0 hr2
        have hcY : G.yn2Corner (by omega) x ∈ G.Y := by
          rw [G.yn2Corner_eq (by omega) hx d]
          apply G.mem_Y.mpr; intro hS
          exact d.hc_not_int (Finset.mem_sdiff.mpr ⟨hS, by simp [hE0]⟩)
        have hdeg := G.yn2_r1_degrees hn hx d ((G.yn2Corner_eq (by omega) hx d) ▸ hcY)
        by_cases hU : ∃ p : Fin n, flip x p ∈ G.Ym (n - 2)
        · have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx, heps0, hr2, hcY, hU⟩
          simp only [hxU, hxC, ↓reduceIte]; split <;> omega
        · have hbal : ∀ r : Fin n, flip x r ∈ G.Y → G.sDeg (flip x r) = n - 3 := by
            intro r hr
            have hr_pq : r = d.p ∨ r = d.q := by
              by_contra hnot; push Not at hnot; exact (G.mem_Y.mp hr) (d.hallS r hnot.1 hnot.2)
            have hna : G.sDeg (flip x d.p) ≠ n - 2 := fun h => hU ⟨d.p, Finset.mem_filter.mpr ⟨d.haY, h⟩⟩
            have hnb : G.sDeg (flip x d.q) ≠ n - 2 := fun h => hU ⟨d.q, Finset.mem_filter.mpr ⟨d.hbY, h⟩⟩
            rcases hr_pq with rfl | rfl <;> omega
          have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hx, heps0, hr2, hcY, hbal⟩
          simp only [hxB, hxC, ↓reduceIte]; split <;> omega
      · have hge4 : 4 ≤ G.twoR x := by omega
        simp only [hxC, ↓reduceIte]; split <;> split <;> omega
  have hsum2 := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, ← ym, ← Finset.mul_sum] at hsum2
  simp only [Finset.sum_add_distrib] at hsum2
  have hsub_sum : ∀ (A : Finset (Fin n → Bool)) (c : Int), A ⊆ G.Ym (n - 2) →
      ∑ x ∈ G.Ym (n - 2), (if x ∈ A then c else 0) = c * (A.card : Int) := by
    intro A c hsub
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsub_sum B 2 (Finset.filter_subset _ _),
      hsub_sum U 2 (Finset.filter_subset _ _),
      hsub_sum C (-2) (fun a ha => (hC_props a ha).1)] at hsum2
  have hB_le : 2 * B.card ≤ G.ym (n - 3) := G.balanced_card_bound hn h8
  have hdef1 := G.yn1_deficit_bound (by omega) (by omega)
  have heps1 : ∑ x ∈ G.Ym (n - 1), (G.eps1 x : Int) = 0 :=
    Finset.sum_eq_zero (fun x _ => by simp [G.eps1_eq_zero_of_coil hcoil x])
  rw [heps1, mul_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, ← ym] at hdef1
  have hdisj : Disjoint (G.Ym (n - 1)) (G.Ym (n - 2)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hsub : G.Ym (n - 1) ∪ G.Ym (n - 2) ⊆ G.Y :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_le : ∑ x ∈ G.Ym (n - 1), G.twoR x + ∑ x ∈ G.Ym (n - 2), G.twoR x ≤ ∑ x ∈ G.Y, G.twoR x := by
    rw [← Finset.sum_union hdisj]; exact Finset.sum_le_sum_of_subset hsub
  have htwoR := G.sum_twoR_Y (by omega)
  simp only [hcoil, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at htwoR
  have hsum_int : (∑ x ∈ G.Ym (n - 1), (G.twoR x : Int)) + (∑ x ∈ G.Ym (n - 2), (G.twoR x : Int)) ≤ 2 * (G.S.card : Int) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add]; exact_mod_cast (hsum_le.trans (le_of_eq htwoR))
  rw [mul_assoc]
  omega

end CubeSubgraph

end LeapsInBounds.Proofs.HypercubeShell
