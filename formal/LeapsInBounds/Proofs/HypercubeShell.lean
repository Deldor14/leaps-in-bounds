module

public import LeapsInBounds.Statements.SnakeInTheBox
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

/-!
Complement-shell identities and empty-square (`F_5`) incidence inequalities
for induced cycles (`IsCoil`) and induced paths (`IsSnake`) in the `n`-cube `Q_n`.
-/

namespace LeapsInBounds.Proofs.HypercubeShell

open SnakeInTheBox Finset
open scoped Classical

/-! ### Basic hypercube `Q_n` primitives -/

/-- Flip coordinate `i` of a Boolean vector `v : Fin n → Bool`. -/
@[expose] public def flip {n : Nat} (v : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !v j else v j

public lemma flip_self {n : Nat} (v : Fin n → Bool) (i : Fin n) : flip (flip v i) i = v := by
  funext j
  unfold flip
  by_cases h : j = i <;> simp [h]

public lemma flip_comm {n : Nat} (v : Fin n → Bool) (i j : Fin n) :
    flip (flip v i) j = flip (flip v j) i := by
  funext k
  unfold flip
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all

public lemma flip_ne_self {n : Nat} (v : Fin n → Bool) (i : Fin n) : flip v i ≠ v := by
  intro h
  have := congrFun h i
  simp [flip] at this

public lemma flip_inj_coord {n : Nat} {v : Fin n → Bool} {i j : Fin n}
    (h : flip v i = flip v j) : i = j := by
  by_contra hne
  have := congrFun h i
  simp [flip, hne] at this

public lemma flip_inj_vert {n : Nat} {u v : Fin n → Bool} {i : Fin n}
    (h : flip u i = flip v i) : u = v := by
  rw [← flip_self u i, ← flip_self v i, h]

public lemma adj_iff_exists_flip {n : Nat} {u v : Fin n → Bool} :
    Adj u v ↔ ∃ i : Fin n, v = flip u i := by
  unfold Adj
  rw [hammingDist, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    funext j
    unfold flip
    by_cases hji : j = i
    · subst hji
      have hm : j ∈ Finset.univ.filter (fun k => u k ≠ v k) := by rw [hi]; simp
      have hne : u j ≠ v j := (Finset.mem_filter.mp hm).2
      simp only [↓reduceIte]
      cases hu : u j <;> cases hv : v j <;> simp_all
    · simp only [hji, ↓reduceIte]
      by_contra hne
      have hm : j ∈ Finset.univ.filter (fun k => u k ≠ v k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne h.symm⟩
      rw [hi, Finset.mem_singleton] at hm
      exact hji hm
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_singleton, flip]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

public lemma adj_flip {n : Nat} (u : Fin n → Bool) (i : Fin n) : Adj u (flip u i) :=
  adj_iff_exists_flip.mpr ⟨i, rfl⟩

public lemma adj_symm {n : Nat} {u v : Fin n → Bool} : Adj u v ↔ Adj v u := by
  rw [adj_iff_exists_flip, adj_iff_exists_flip]
  constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, (flip_self _ _).symm⟩

public lemma adj_irrefl {n : Nat} (u : Fin n → Bool) : ¬ Adj u u := by
  rw [adj_iff_exists_flip]
  rintro ⟨i, hi⟩
  exact flip_ne_self u i hi.symm

public lemma flip_eq_flip_iff {n : Nat} {u : Fin n → Bool} {i j k l : Fin n}
    (hij : i ≠ j) (hkl : k ≠ l)
    (heq : flip (flip u i) j = flip (flip u k) l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  by_cases hik : i = k
  · subst hik
    have hjl : j = l := by
      apply flip_inj_coord (v := flip u i)
      exact heq
    exact Or.inl ⟨rfl, hjl⟩
  · have hil : i = l := by
      by_contra hne
      have := congrFun heq i
      simp [flip, hij, hik, hne] at this
    subst hil
    have hjk : j = k := by
      rw [flip_comm u k i] at heq
      exact flip_inj_coord heq
    exact Or.inr ⟨rfl, hjk⟩

public lemma card_adj_filter {n : Nat} (A : Finset (Fin n → Bool)) (u : Fin n → Bool) :
    (A.filter (Adj u)).card = (Finset.univ.filter fun i : Fin n => flip u i ∈ A).card := by
  apply Finset.card_bij (fun v _ => Classical.choose (adj_iff_exists_flip.mp (Finset.mem_filter.mp ‹_›).2))
  · intro v hv
    have hv' := Finset.mem_filter.mp hv
    have hspec := Classical.choose_spec (adj_iff_exists_flip.mp hv'.2)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hspec ▸ hv'.1⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    have h1 := Classical.choose_spec (adj_iff_exists_flip.mp (Finset.mem_filter.mp hv₁).2)
    have h2 := Classical.choose_spec (adj_iff_exists_flip.mp (Finset.mem_filter.mp hv₂).2)
    rw [h1, h2, heq]
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    refine ⟨flip u i, Finset.mem_filter.mpr ⟨hi', adj_flip u i⟩, ?_⟩
    have hspec := Classical.choose_spec (adj_iff_exists_flip.mp (adj_flip u i))
    exact flip_inj_coord hspec.symm

/-! ### Even parity of coils in `Q_n` -/

private def parityVec {n : Nat} (v : Fin n → Bool) : Bool :=
  (List.ofFn v).foldr xor false

private lemma parityVec_flip {n : Nat} (v : Fin n → Bool) (i : Fin n) :
    parityVec (flip v i) = !parityVec v := by
  unfold parityVec
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons]
    refine Fin.cases ?_ ?_ i
    · have htail : (fun j : Fin m => flip v 0 j.succ) = (fun j : Fin m => v j.succ) := by
        funext j; simp [flip]
      rw [htail]
      have h0 : flip v 0 0 = !v 0 := by simp [flip]
      rw [h0]
      cases v 0 <;> cases (List.ofFn (fun j : Fin m => v j.succ)).foldr xor false <;> rfl
    · intro i'
      have h0 : flip v i'.succ 0 = v 0 := by simp [flip, (Fin.succ_ne_zero i').symm]
      have htail : (fun j : Fin m => flip v i'.succ j.succ) = flip (fun j : Fin m => v j.succ) i' := by
        funext j; simp [flip]
      rw [h0, htail, ih (fun j => v j.succ) i']
      cases v 0 <;> cases (List.ofFn (fun j : Fin m => v j.succ)).foldr xor false <;> rfl

public lemma coil_even_length {n m : Nat} {c : Fin m → Fin n → Bool} (hc : IsCoil c) :
    m % 2 = 0 := by
  by_contra hodd
  have hm3 : 3 ≤ m := hc.1
  let k := m / 2
  have hm : m = 2 * k + 1 := by omega
  let ix (j : Nat) : Fin m := ⟨min j (2 * k), by omega⟩
  have hix : ∀ j ≤ 2 * k, (ix j).val = j := fun j hj => Nat.min_eq_left hj
  have hstep : ∀ j < 2 * k, parityVec (c (ix (j + 1))) = !parityVec (c (ix j)) := by
    intro j hj
    have hadj : Adj (c (ix j)) (c (ix (j + 1))) := by
      apply (hc.2.2 _ _).mpr
      exact Or.inl (by rw [hix j (by omega), hix (j + 1) (by omega), Nat.mod_eq_of_lt (by omega)])
    obtain ⟨coord, hcoord⟩ := adj_iff_exists_flip.mp hadj
    rw [hcoord, parityVec_flip]
  have heven : ∀ t ≤ k, parityVec (c (ix (2 * t))) = parityVec (c (ix 0)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, hstep _ (by omega), hstep _ (by omega),
          Bool.not_not, ih (by omega)]
  have hclose : Adj (c (ix (2 * k))) (c (ix 0)) := by
    apply (hc.2.2 _ _).mpr
    exact Or.inl (by rw [hix (2 * k) le_rfl, hix 0 (by omega), ← hm, Nat.mod_self])
  obtain ⟨coord, hcoord⟩ := adj_iff_exists_flip.mp hclose
  have hcontra : parityVec (c (ix 0)) = !parityVec (c (ix (2 * k))) := by
    rw [hcoord, parityVec_flip]
  rw [heven k le_rfl] at hcontra
  cases h : parityVec (c (ix 0)) <;> simp [h] at hcontra

/-! ### Unified `CubeSubgraph` structure for coils and open snakes -/

public structure CubeSubgraph (n : Nat) where
  S : Finset (Fin n → Bool)
  isSnake : Bool
  E0 : Finset (Fin n → Bool)
  E0_sub : E0 ⊆ S
  E0_card : E0.card = if isSnake then 2 else 0
  deg_eq : ∀ v ∈ S, (S.filter (Adj v)).card = if v ∈ E0 then 1 else 2
  connected : ∀ T : Finset (Fin n → Bool), T ⊆ S → T.Nonempty →
    (∀ v ∈ T, ∀ w ∈ S, Adj v w → w ∈ T) → T = S

public def CubeSubgraph.ofCoil {n m : Nat} {c : Fin m → Fin n → Bool} (hc : IsCoil c) :
    CubeSubgraph n where
  S := Finset.univ.image c
  isSnake := false
  E0 := ∅
  E0_sub := Finset.empty_subset _
  E0_card := rfl
  deg_eq := by
    intro v hv
    simp only [Finset.notMem_empty, ↓reduceIte]
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hm3 : 3 ≤ m := hc.1
    let iPrev : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    let iNext : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hne : c iPrev ≠ c iNext := by
      intro heq
      have hfin := hc.2.1 heq
      have hv1 : iPrev.val = iNext.val := congrArg Fin.val hfin
      dsimp only [iPrev, iNext] at hv1
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0] at hv1; simp [Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt (show m - 1 < m by omega)] at hv1; omega
      · by_cases hm1 : i.val + 1 = m
        · rw [hm1] at hv1; simp only [Nat.mod_self] at hv1
          have : (i.val + m - 1) % m = i.val - 1 := by
            rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have h1 : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (i.val + m - 1) % m = i.val - 1 := by
            rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
    have hset : (Finset.univ.image c).filter (Adj (c i)) = {c iPrev, c iNext} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, rfl⟩, hadj⟩
        rcases (hc.2.2 i j).mp hadj with h1 | h2
        · right; congr 1; exact Fin.ext h1.symm
        · left; congr 1; apply Fin.ext; dsimp only [iPrev]
          have hi := i.isLt; have hj := j.isLt
          by_cases hj1 : j.val + 1 = m
          · rw [hj1, Nat.mod_self] at h2
            rw [← h2]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h2
            rw [← h2, show j.val + 1 + m - 1 = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      · rintro (rfl | rfl)
        · refine ⟨⟨iPrev, rfl⟩, (hc.2.2 i iPrev).mpr (Or.inr ?_)⟩
          dsimp only [iPrev]
          have hi := i.isLt
          by_cases h0 : i.val = 0
          · rw [h0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
          · have h1 : (i.val + m - 1) % m = i.val - 1 := by
              rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
        · refine ⟨⟨iNext, rfl⟩, (hc.2.2 i iNext).mpr (Or.inl rfl)⟩
    rw [hset, Finset.card_pair hne]
  connected := by
    intro T hTS hTne hclosed
    obtain ⟨v0, hv0⟩ := hTne
    obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp (hTS hv0)
    have hm3 : 3 ≤ m := hc.1
    have hstep : ∀ d : Nat, c ⟨(i0.val + d) % m, Nat.mod_lt _ (by omega)⟩ ∈ T := by
      intro d
      induction d with
      | zero => simpa [Nat.mod_eq_of_lt i0.isLt] using hv0
      | succ d ih =>
        let j1 : Fin m := ⟨(i0.val + d) % m, Nat.mod_lt _ (by omega)⟩
        let j2 : Fin m := ⟨(i0.val + (d + 1)) % m, Nat.mod_lt _ (by omega)⟩
        apply hclosed (c j1) ih (c j2) (Finset.mem_image_of_mem c (Finset.mem_univ j2))
        apply (hc.2.2 j1 j2).mpr
        left
        dsimp only [j1, j2]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    apply Finset.Subset.antisymm hTS
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    let d := (j.val + m - i0.val) % m
    have hmem := hstep d
    have heq : (⟨(i0.val + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
      apply Fin.ext
      dsimp only [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i0.val + (j.val + m - i0.val) = j.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rwa [heq] at hmem

public lemma CubeSubgraph.ofCoil_card {n m : Nat} {c : Fin m → Fin n → Bool} (hc : IsCoil c) :
    (CubeSubgraph.ofCoil hc).S.card = m := by
  unfold CubeSubgraph.ofCoil
  dsimp only
  rw [Finset.card_image_of_injective _ hc.2.1, Finset.card_fin]

public lemma CubeSubgraph.ofCoil_S {n m : Nat} {c : Fin m → Fin n → Bool} (hc : IsCoil c) :
    (CubeSubgraph.ofCoil hc).S = Finset.univ.image c := by unfold CubeSubgraph.ofCoil; rfl

public lemma CubeSubgraph.ofCoil_isSnake {n m : Nat} {c : Fin m → Fin n → Bool} (hc : IsCoil c) :
    (CubeSubgraph.ofCoil hc).isSnake = false := by unfold CubeSubgraph.ofCoil; rfl

public def CubeSubgraph.ofSnake {n L : Nat} {p : Fin (L + 1) → Fin n → Bool}
    (hp : IsSnake p) (hL : 1 ≤ L) : CubeSubgraph n where
  S := Finset.univ.image p
  isSnake := true
  E0 := {p ⟨0, by omega⟩, p ⟨L, by omega⟩}
  E0_sub := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem p (Finset.mem_univ _)
  E0_card := by
    simp only [↓reduceIte]
    apply Finset.card_pair
    intro heq
    have := congrArg Fin.val (hp.1 heq)
    simp at this; omega
  deg_eq := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]
      have hmem : p ⟨0, by omega⟩ ∈ ({p ⟨0, by omega⟩, p ⟨L, by omega⟩} : Finset _) := by simp
      simp only [hmem, ↓reduceIte]
      have hset : (Finset.univ.image p).filter (Adj (p ⟨0, by omega⟩)) = {p ⟨1, by omega⟩} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, hadj⟩
          have := (hp.2 _ _).mp hadj
          congr 1; apply Fin.ext; dsimp only at this ⊢; omega
        · rintro rfl
          exact ⟨⟨⟨1, by omega⟩, rfl⟩, (hp.2 _ _).mpr (Or.inl rfl)⟩
      rw [hset, Finset.card_singleton]
    · by_cases hEnd : i.val = L
      · have hiL : i = ⟨L, by omega⟩ := Fin.ext hEnd
        rw [hiL]
        have hmem : p ⟨L, by omega⟩ ∈ ({p ⟨0, by omega⟩, p ⟨L, by omega⟩} : Finset _) := by simp
        simp only [hmem, ↓reduceIte]
        have hset : (Finset.univ.image p).filter (Adj (p ⟨L, by omega⟩)) = {p ⟨L - 1, by omega⟩} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨j, rfl⟩, hadj⟩
            have := (hp.2 _ _).mp hadj
            have hj := j.isLt
            congr 1; apply Fin.ext; dsimp only at this ⊢; omega
          · rintro rfl
            exact ⟨⟨⟨L - 1, by omega⟩, rfl⟩, (hp.2 _ _).mpr (Or.inr (by dsimp only; omega))⟩
        rw [hset, Finset.card_singleton]
      · have hnot : p i ∉ ({p ⟨0, by omega⟩, p ⟨L, by omega⟩} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => h0 (congrArg Fin.val (hp.1 h)), fun h => hEnd (congrArg Fin.val (hp.1 h))⟩
        simp only [hnot, ↓reduceIte]
        have hi := i.isLt
        let iPrev : Fin (L + 1) := ⟨i.val - 1, by omega⟩
        let iNext : Fin (L + 1) := ⟨i.val + 1, by omega⟩
        have hne : p iPrev ≠ p iNext := by
          intro heq
          have := congrArg Fin.val (hp.1 heq)
          dsimp only [iPrev, iNext] at this; omega
        have hset : (Finset.univ.image p).filter (Adj (p i)) = {p iPrev, p iNext} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨j, rfl⟩, hadj⟩
            rcases (hp.2 i j).mp hadj with h1 | h2
            · right; congr 1; exact Fin.ext h1.symm
            · left; congr 1; exact Fin.ext (by dsimp only [iPrev]; omega)
          · rintro (rfl | rfl)
            · exact ⟨⟨iPrev, rfl⟩, (hp.2 i iPrev).mpr (Or.inr (by dsimp only [iPrev]; omega))⟩
            · exact ⟨⟨iNext, rfl⟩, (hp.2 i iNext).mpr (Or.inl rfl)⟩
        rw [hset, Finset.card_pair hne]
  connected := by
    intro T hTS hTne hclosed
    obtain ⟨v0, hv0⟩ := hTne
    obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp (hTS hv0)
    have hi0 := i0.isLt
    have hup : ∀ d, (hd : i0.val + d ≤ L) → p ⟨i0.val + d, by omega⟩ ∈ T := by
      intro d
      induction d with
      | zero => intro _; simpa using hv0
      | succ d ih =>
        intro hd
        apply hclosed (p ⟨i0.val + d, by omega⟩) (ih (by omega)) (p ⟨i0.val + d + 1, by omega⟩)
          (Finset.mem_image_of_mem p (Finset.mem_univ _))
        exact (hp.2 _ _).mpr (Or.inl rfl)
    have hdown : ∀ d, (hd : d ≤ i0.val) → p ⟨i0.val - d, by omega⟩ ∈ T := by
      intro d
      induction d with
      | zero => intro _; simpa using hv0
      | succ d ih =>
        intro hd
        apply hclosed (p ⟨i0.val - d, by omega⟩) (ih (by omega)) (p ⟨i0.val - (d + 1), by omega⟩)
          (Finset.mem_image_of_mem p (Finset.mem_univ _))
        exact (hp.2 _ _).mpr (Or.inr (by dsimp only; omega))
    apply Finset.Subset.antisymm hTS
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    have hj := j.isLt
    by_cases hle : i0.val ≤ j.val
    · have := hup (j.val - i0.val) (by omega)
      have heq : (⟨i0.val + (j.val - i0.val), by omega⟩ : Fin (L + 1)) = j := Fin.ext (by dsimp only; omega)
      rwa [heq] at this
    · have := hdown (i0.val - j.val) (by omega)
      have heq : (⟨i0.val - (i0.val - j.val), by omega⟩ : Fin (L + 1)) = j := Fin.ext (by dsimp only; omega)
      rwa [heq] at this

public lemma CubeSubgraph.ofSnake_card {n L : Nat} {p : Fin (L + 1) → Fin n → Bool}
    (hp : IsSnake p) (hL : 1 ≤ L) :
    (CubeSubgraph.ofSnake hp hL).S.card = L + 1 := by
  unfold CubeSubgraph.ofSnake
  dsimp only
  rw [Finset.card_image_of_injective _ hp.1, Finset.card_fin]

public lemma CubeSubgraph.ofSnake_S {n L : Nat} {p : Fin (L + 1) → Fin n → Bool}
    (hp : IsSnake p) (hL : 1 ≤ L) :
    (CubeSubgraph.ofSnake hp hL).S = Finset.univ.image p := by unfold CubeSubgraph.ofSnake; rfl

public lemma CubeSubgraph.ofSnake_isSnake {n L : Nat} {p : Fin (L + 1) → Fin n → Bool}
    (hp : IsSnake p) (hL : 1 ≤ L) :
    (CubeSubgraph.ofSnake hp hL).isSnake = true := by unfold CubeSubgraph.ofSnake; rfl

/-! ### Complement shells `Y`, `sDeg`, `yDeg`, `Ym`, `ym` -/

namespace CubeSubgraph

variable {n : Nat} (G : CubeSubgraph n)

/-- Complement vertex set `Y = Q_n \ S`. -/
@[expose] public def Y : Finset (Fin n → Bool) := Finset.univ \ G.S

public lemma mem_Y {x : Fin n → Bool} : x ∈ G.Y ↔ x ∉ G.S := by
  simp [Y]

/-- Number of neighbors of `x` in `S`. -/
@[expose] public def sDeg (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => flip x i ∈ G.S).card

/-- Number of neighbors of `x` in `Y`. -/
@[expose] public def yDeg (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => flip x i ∈ G.Y).card

public lemma sDeg_eq_adj (x : Fin n → Bool) : G.sDeg x = (G.S.filter (Adj x)).card :=
  (card_adj_filter G.S x).symm

public lemma yDeg_eq_adj (x : Fin n → Bool) : G.yDeg x = (G.Y.filter (Adj x)).card :=
  (card_adj_filter G.Y x).symm

public lemma sDeg_add_yDeg (x : Fin n → Bool) : G.sDeg x + G.yDeg x = n := by
  unfold sDeg yDeg
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => flip x i ∈ G.S)
      (Finset.univ.filter fun i : Fin n => flip x i ∈ G.Y) := by
    rw [Finset.disjoint_filter]
    intro i _ hS hY
    exact (G.mem_Y.mp hY) hS
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun i : Fin n => flip x i ∈ G.S) ∪
      (Finset.univ.filter fun i : Fin n => flip x i ∈ G.Y) = Finset.univ := by
    ext i
    by_cases h : flip x i ∈ G.S <;> simp [mem_Y, h]
  rw [hunion, Finset.card_fin]

public lemma sDeg_le_n (x : Fin n → Bool) : G.sDeg x ≤ n := by
  have := G.sDeg_add_yDeg x; omega

public lemma sDeg_of_mem_S {v : Fin n → Bool} (hv : v ∈ G.S) :
    G.sDeg v = if v ∈ G.E0 then 1 else 2 := by
  rw [G.sDeg_eq_adj, G.deg_eq v hv]

public lemma sDeg_le_two_of_mem_S {v : Fin n → Bool} (hv : v ∈ G.S) : G.sDeg v ≤ 2 := by
  rw [G.sDeg_of_mem_S hv]; split <;> omega

/-- Complement shell `Y_m = {x ∈ Y | s(x) = m}`. -/
@[expose] public def Ym (m : Nat) : Finset (Fin n → Bool) :=
  G.Y.filter fun x => G.sDeg x = m

/-- Size `y_m = |Y_m|`. -/
@[expose] public def ym (m : Nat) : Nat := (G.Ym m).card

public lemma sum_ym_eq_card_Y : ∑ m ∈ Finset.range (n + 1), G.ym m = G.Y.card := by
  unfold ym Ym
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨m, _, hx, _⟩; exact hx
    · intro hx; exact ⟨G.sDeg x, Nat.lt_succ_of_le (G.sDeg_le_n x), hx, rfl⟩
  · intro a _ b _ hab
    exact Finset.disjoint_filter.mpr (fun x _ ha hb => hab (ha.symm.trans hb))

public lemma sum_f_over_Y (f : Nat → Nat) :
    ∑ x ∈ G.Y, f (G.sDeg x) = ∑ m ∈ Finset.range (n + 1), f m * G.ym m := by
  have hpart : G.Y = (Finset.range (n + 1)).biUnion G.Ym := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Ym, Finset.mem_filter]
    constructor
    · intro hx; exact ⟨G.sDeg x, Nat.lt_succ_of_le (G.sDeg_le_n x), hx, rfl⟩
    · rintro ⟨m, _, hx, _⟩; exact hx
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro m _
    have hconst : ∑ x ∈ G.Ym m, f (G.sDeg x) = ∑ _x ∈ G.Ym m, f m := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, Nat.mul_comm, ym]
  · intro a _ b _ hab
    exact Finset.disjoint_filter.mpr (fun x _ ha hb => hab (ha.symm.trans hb))

/-- Shell Identity (E1): `|S| + ∑_{m=0}^n y_m = 2^n`. -/
public theorem shell_sum : G.S.card + ∑ m ∈ Finset.range (n + 1), G.ym m = 2 ^ n := by
  rw [G.sum_ym_eq_card_Y]
  unfold Y
  rw [Finset.card_sdiff, Finset.inter_univ]
  have hle : G.S.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ _
  have huniv : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  omega

/-- Double-counting edges between `S` and `Y`. -/
public lemma sum_sDeg_Y_eq_sum_yDeg_S :
    ∑ x ∈ G.Y, G.sDeg x = ∑ v ∈ G.S, G.yDeg v := by
  have hlhs : ∑ x ∈ G.Y, G.sDeg x = ∑ x ∈ G.Y, ∑ v ∈ G.S, if Adj x v then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [G.sDeg_eq_adj, Finset.card_filter]
  have hrhs : ∑ v ∈ G.S, G.yDeg v = ∑ v ∈ G.S, ∑ x ∈ G.Y, if Adj v x then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro v _
    rw [G.yDeg_eq_adj, Finset.card_filter]
  rw [hlhs, hrhs, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro x _
  simp [adj_symm]

/-- Shell Identity (E2): `∑_{m=0}^n m y_m = (n - 2)|S| + 2 * ind_snake` (for `n ≥ 2`). -/
public theorem shell_deg1 (hn : 2 ≤ n) :
    ∑ m ∈ Finset.range (n + 1), m * G.ym m =
      (n - 2) * G.S.card + (if G.isSnake then 2 else 0) := by
  rw [← G.sum_f_over_Y (fun m => m), G.sum_sDeg_Y_eq_sum_yDeg_S]
  have hterm : ∀ v ∈ G.S, G.yDeg v = (n - 2) + if v ∈ G.E0 then 1 else 0 := by
    intro v hv
    have h1 := G.sDeg_add_yDeg v
    have h2 := G.sDeg_of_mem_S hv
    split at h2 <;> simp_all <;> omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm, ← Finset.card_filter]
  have hfilt : G.S.filter (· ∈ G.E0) = G.E0 := by
    ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => G.E0_sub h
  rw [hfilt, G.E0_card]

/-! ### Component-trapping helper & Lemma 1 (`y_n = 0`) -/

/-- If every vertex in a nonempty subset `T ⊆ S` has all its `S`-neighbors inside `T`, then `T = S`.
In particular, if `S.card > T.card`, no such closed subset can exist. -/
public lemma closed_subset_eq {T : Finset (Fin n → Bool)} (hTS : T ⊆ G.S) (hTne : T.Nonempty)
    (hclosed : ∀ v ∈ T, ∀ i : Fin n, flip v i ∈ G.S → flip v i ∈ T) : T = G.S := by
  apply G.connected T hTS hTne
  intro v hv w hw hadj
  obtain ⟨i, rfl⟩ := adj_iff_exists_flip.mp hadj
  exact hclosed v hv i hw

/-- If `z ∈ S` already has 2 distinct neighbors in `T ⊆ S`, then EVERY `S`-neighbor of `z` lies in `T`. -/
public lemma all_nbrs_in_of_two_nbrs {T : Finset (Fin n → Bool)} (hTS : T ⊆ G.S)
    {z : Fin n → Bool} (hz : z ∈ G.S) {a b : Fin n → Bool}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hza : Adj z a) (hzb : Adj z b) :
    ∀ w ∈ G.S, Adj z w → w ∈ T := by
  have hsub : ({a, b} : Finset _) ⊆ G.S.filter (Adj z) := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hTS ha, hza⟩
    · exact Finset.mem_filter.mpr ⟨hTS hb, hzb⟩
  have hcard2 : ({a, b} : Finset _).card = 2 := Finset.card_pair hab
  have hle : (G.S.filter (Adj z)).card ≤ 2 := by rw [G.deg_eq z hz]; split <;> omega
  have heq : ({a, b} : Finset _) = G.S.filter (Adj z) := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro w hw hzw
  have : w ∈ ({a, b} : Finset _) := by rw [heq]; exact Finset.mem_filter.mpr ⟨hw, hzw⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl <;> assumption

/-- Lemma 1 (`yn_eq_zero`): if `|S| > 2n` (coil) or `|S| > 2n - 1` (snake) for `n ≥ 3`, then `y_n = 0`. -/
public theorem yn_eq_zero (hn : 3 ≤ n)
    (hbig : (if G.isSnake then 2 * n - 1 else 2 * n) < G.S.card) : G.ym n = 0 := by
  by_contra hne
  have hpos : 0 < (G.Ym n).card := Nat.pos_of_ne_zero hne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hxY : x ∈ G.Y := (Finset.mem_filter.mp hx).1
  have hxS : x ∉ G.S := G.mem_Y.mp hxY
  have hxs : G.sDeg x = n := (Finset.mem_filter.mp hx).2
  have hall1 : ∀ i : Fin n, flip x i ∈ G.S := by
    have hfull : (Finset.univ.filter fun i : Fin n => flip x i ∈ G.S) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_fin]; exact le_of_eq hxs.symm)
    intro i
    have : i ∈ Finset.univ.filter (fun j : Fin n => flip x j ∈ G.S) := by rw [hfull]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp this).2
  let W1 : Finset (Fin n → Bool) := Finset.univ.image (flip x)
  let W2 : Finset (Fin n → Bool) :=
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ flip (flip x p.1) p.2 ∈ G.S).image
      (fun p => flip (flip x p.1) p.2)
  let T : Finset (Fin n → Bool) := W1 ∪ W2
  have hW1_sub : W1 ⊆ G.S := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hall1 i
  have hW2_sub : W2 ⊆ G.S := by
    intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hp).2.2
  have hTS : T ⊆ G.S := Finset.union_subset hW1_sub hW2_sub
  have hTne : T.Nonempty := ⟨flip x ⟨0, by omega⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hTclosed : ∀ v ∈ T, ∀ w ∈ G.S, Adj v w → w ∈ T := by
    intro v hv w hw hadj
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hadj
      by_cases hij : i = j
      · subst hij; rw [flip_self] at hw; exact absurd hw hxS
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hw⟩, rfl⟩)
    · obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hv2
      have hij : i ≠ j := (Finset.mem_filter.mp hp).2.1
      have hmemS : flip (flip x i) j ∈ G.S := (Finset.mem_filter.mp hp).2.2
      have ha : flip x i ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hb : flip x j ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hab : flip x i ≠ flip x j := fun h => hij (flip_inj_coord h)
      have hza : Adj (flip (flip x i) j) (flip x i) := adj_symm.mpr (adj_flip (flip x i) j)
      have hzb : Adj (flip (flip x i) j) (flip x j) := by
        rw [flip_comm]; exact adj_symm.mpr (adj_flip (flip x j) i)
      exact G.all_nbrs_in_of_two_nbrs hTS hmemS ha hb hab hza hzb w hw hadj
  have hTeq : T = G.S := G.connected T hTS hTne hTclosed
  -- Bound |W1| = n and 2 * |W2| ≤ sum_{v ∈ W1} deg_S(v)
  have hW1_card : W1.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h), Finset.card_fin]
  have hdisj : Disjoint W1 W2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨⟨a, b⟩, hp, hab⟩ := Finset.mem_image.mp hv2
    have hneab : a ≠ b := (Finset.mem_filter.mp hp).2.1
    -- flip x i and flip (flip x a) b differ in parity!
    have hp1 := parityVec_flip x i
    have hp2 : parityVec (flip (flip x a) b) = parityVec x := by
      rw [parityVec_flip, parityVec_flip, Bool.not_not]
    rw [hab, hp1] at hp2
    cases h : parityVec x <;> simp [h] at hp2
  -- Every z ∈ W2 has 2 neighbors in W1 (and E0 ⊆ W1 since every z ∈ W2 has deg_S(z) = 2)
  have hE0_sub_W1 : G.E0 ⊆ W1 := by
    intro e he
    have heT : e ∈ T := hTeq.symm ▸ G.E0_sub he
    rcases Finset.mem_union.mp heT with he1 | he2
    · exact he1
    · obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp he2
      have hneab : a ≠ b := (Finset.mem_filter.mp hp).2.1
      have hmemS : flip (flip x a) b ∈ G.S := (Finset.mem_filter.mp hp).2.2
      have h2 : ({flip x a, flip x b} : Finset _) ⊆ G.S.filter (Adj (flip (flip x a) b)) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hall1 a, adj_symm.mpr (adj_flip _ b)⟩
        · exact Finset.mem_filter.mpr ⟨hall1 b, by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)⟩
      have hc := Finset.card_le_card h2
      rw [Finset.card_pair (fun h => hneab (flip_inj_coord h)), G.deg_eq _ hmemS] at hc
      simp [he] at hc
  -- Double count edges between W1 and W2
  have h2W2 : 2 * W2.card ≤ ∑ v ∈ W1, (G.S.filter (Adj v)).card := by
    have hstep1 : 2 * W2.card ≤ ∑ z ∈ W2, (W1.filter (Adj z)).card := by
      have hge2 : ∀ z ∈ W2, 2 ≤ (W1.filter (Adj z)).card := by
        intro z hz
        obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hz
        have hneab : a ≠ b := (Finset.mem_filter.mp hp).2.1
        have hsub : ({flip x a, flip x b} : Finset _) ⊆ W1.filter (Adj (flip (flip x a) b)) := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a), adj_symm.mpr (adj_flip _ b)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ b), by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)⟩
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair (fun h => hneab (flip_inj_coord h))] at hc
      calc 2 * W2.card = ∑ _z ∈ W2, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ z ∈ W2, (W1.filter (Adj z)).card := Finset.sum_le_sum hge2
    have hstep2 : ∑ z ∈ W2, (W1.filter (Adj z)).card = ∑ v ∈ W1, (W2.filter (Adj v)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro z _; simp [adj_symm]
    have hstep3 : ∑ v ∈ W1, (W2.filter (Adj v)).card ≤ ∑ v ∈ W1, (G.S.filter (Adj v)).card := by
      apply Finset.sum_le_sum
      intro v _
      exact Finset.card_le_card (Finset.filter_subset_filter _ hW2_sub)
    omega
  have hsumW1 : ∑ v ∈ W1, (G.S.filter (Adj v)).card = 2 * n - (if G.isSnake then 2 else 0) := by
    have hterm : ∀ v ∈ W1, (G.S.filter (Adj v)).card + (if v ∈ G.E0 then 1 else 0) = 2 := by
      intro v hv
      rw [G.deg_eq v (hW1_sub hv)]
      split <;> omega
    have hsum_add : ∑ v ∈ W1, (G.S.filter (Adj v)).card + ∑ v ∈ W1, (if v ∈ G.E0 then 1 else 0) = 2 * n := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hW1_card, Nat.mul_comm]
    have hE0_sum : ∑ v ∈ W1, (if v ∈ G.E0 then 1 else 0) = if G.isSnake then 2 else 0 := by
      rw [← Finset.card_filter]
      have : W1.filter (· ∈ G.E0) = G.E0 := by
        ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hE0_sub_W1 h
      rw [this, G.E0_card]
    omega
  have hScard : G.S.card = W1.card + W2.card := by
    rw [← hTeq, Finset.card_union_of_disjoint hdisj]
  cases hsn : G.isSnake <;> simp [hsn] at hbig hsumW1 <;> omega

/-! ### Exact square identities (`F_1`, `F_3`, `F_4`, `F_5`) -/

/-- No 4-cycle lies entirely inside `S` when `|S| > 4`. -/
public lemma no_four_cycle (h4 : 4 < G.S.card) {v : Fin n → Bool} {i j : Fin n}
    (hij : i ≠ j) (hv : v ∈ G.S) (hi : flip v i ∈ G.S) (hj : flip v j ∈ G.S) :
    flip (flip v i) j ∉ G.S := by
  intro hij_mem
  let T : Finset (Fin n → Bool) := {v, flip v i, flip v j, flip (flip v i) j}
  have hTS : T ⊆ G.S := by
    intro u hu
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have hTne : T.Nonempty := ⟨v, by simp [T]⟩
  have hTcard : T.card ≤ 4 := by
    have h1 := Finset.card_insert_le v ({flip v i, flip v j, flip (flip v i) j} : Finset _)
    have h2 := Finset.card_insert_le (flip v i) ({flip v j, flip (flip v i) j} : Finset _)
    have h3 := Finset.card_insert_le (flip v j) ({flip (flip v i) j} : Finset _)
    simp only [Finset.card_singleton] at h3
    change T.card ≤ _ at h1
    omega
  have hTclosed : ∀ u ∈ T, ∀ w ∈ G.S, Adj u w → w ∈ T := by
    intro u hu w hw hadj
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu
    · rw [hu] at hadj
      exact G.all_nbrs_in_of_two_nbrs hTS hv (by simp [T]) (by simp [T])
        (fun h => hij (flip_inj_coord h)) (adj_flip v i) (adj_flip v j) w hw hadj
    · rw [hu] at hadj
      exact G.all_nbrs_in_of_two_nbrs hTS hi (by simp [T]) (by simp [T])
        (fun h => by have := congrFun h j; simp [flip, hij.symm] at this)
        (adj_symm.mpr (adj_flip v i)) (adj_flip (flip v i) j) w hw hadj
    · rw [hu] at hadj
      exact G.all_nbrs_in_of_two_nbrs hTS hj (a := v) (b := flip (flip v i) j) (by simp [T]) (by simp [T])
        (fun h => by have := congrFun h i; simp [flip] at this; exact hij this)
        (adj_symm.mpr (adj_flip v j)) (by rw [flip_comm]; exact adj_flip (flip v j) i) w hw hadj
    · rw [hu] at hadj
      exact G.all_nbrs_in_of_two_nbrs hTS hij_mem (by simp [T]) (by simp [T])
        (fun h => hij (flip_inj_coord h))
        (adj_symm.mpr (adj_flip (flip v i) j)) (by rw [flip_comm]; exact adj_symm.mpr (adj_flip (flip v j) i)) w hw hadj
  have hTeq := G.connected T hTS hTne hTclosed
  rw [hTeq] at hTcard
  omega

/-- Twice `r(x)`: number of ordered pairs `(i, j)` (`i ≠ j`) with `flip x i, flip x j, flip (flip x i) j ∈ S`. -/
@[expose] public def twoR (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ flip x p.1 ∈ G.S ∧ flip x p.2 ∈ G.S ∧ flip (flip x p.1) p.2 ∈ G.S).card

/-- `twoR x` is even (since `(i, j) ↔ (j, i)` is a fixed-point-free involution). -/
public lemma twoR_even (x : Fin n → Bool) : Even (G.twoR x) := by
  let A := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ flip x p.1 ∈ G.S ∧ flip x p.2 ∈ G.S ∧ flip (flip x p.1) p.2 ∈ G.S
  let A1 := A.filter fun p => p.1 < p.2
  let A2 := A.filter fun p => p.2 < p.1
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have hunion : A1 ∪ A2 = A := by
    ext p
    simp only [A1, A2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have hcard : A1.card = A2.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [A1, A2, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.1.symm, hp.1.2.2.1, hp.1.2.1, by rw [flip_comm]; exact hp.1.2.2.2⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [A1, A2, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.1.symm, hp.1.2.2.1, hp.1.2.1, by rw [flip_comm]; exact hp.1.2.2.2⟩, hp.2⟩
  refine ⟨A1.card, ?_⟩
  change A.card = A1.card + A1.card
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard]

/-- `r(x) = twoR(x) / 2`: number of `F_1`-squares containing `x ∈ Y`. -/
@[expose] public def rCount (x : Fin n → Bool) : Nat := G.twoR x / 2

public lemma two_mul_rCount (x : Fin n → Bool) : 2 * G.rCount x = G.twoR x := by
  obtain ⟨k, hk⟩ := G.twoR_even x
  unfold rCount; omega

/-- `∑_{x ∈ Y} 2 r(x) = 2 (|S| - 2 * ind_snake)` when `|S| > 4`. -/
public theorem sum_twoR_Y (h4 : 4 < G.S.card) :
    ∑ x ∈ G.Y, G.twoR x = 2 * G.S.card - (if G.isSnake then 4 else 0) := by
  -- Bijection between {(x, i, j) | x ∈ Y, i ≠ j, flip x i ∈ S, flip x j ∈ S, flip (flip x i) j ∈ S}
  -- and {(v, i, j) | v ∈ S, i ≠ j, flip v i ∈ S, flip v j ∈ S} via v = flip (flip x i) j!
  let Lset := G.Y.sigma fun x => Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ flip x p.1 ∈ G.S ∧ flip x p.2 ∈ G.S ∧ flip (flip x p.1) p.2 ∈ G.S
  let Rset := G.S.sigma fun v => Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ flip v p.1 ∈ G.S ∧ flip v p.2 ∈ G.S
  have hbij : Lset.card = Rset.card := by
    apply Finset.card_bij (fun a _ => ⟨flip (flip a.1 a.2.1) a.2.2, a.2⟩)
    · intro a ha
      simp only [Lset, Rset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      refine ⟨ha.2.2.2.2, ha.2.1, ?_, ?_⟩
      · rw [flip_comm a.1 a.2.1 a.2.2, flip_self]; exact ha.2.2.2.1
      · rw [flip_self]; exact ha.2.2.1
    · intro a₁ _ a₂ _ heq
      have hp : a₁.2 = a₂.2 := congrArg Sigma.snd heq
      have hv : flip (flip a₁.1 a₁.2.1) a₁.2.2 = flip (flip a₂.1 a₂.2.1) a₂.2.2 := congrArg Sigma.fst heq
      rw [hp] at hv
      have hx : a₁.1 = a₂.1 := flip_inj_vert (flip_inj_vert hv)
      exact Sigma.ext hx (by simp [hp])
    · intro b hb
      simp only [Rset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      let x := flip (flip b.1 b.2.1) b.2.2
      have hxY : x ∈ G.Y := G.mem_Y.mpr (G.no_four_cycle h4 hb.2.1 hb.1 hb.2.2.1 hb.2.2.2)
      refine ⟨⟨x, b.2⟩, ?_, ?_⟩
      · simp only [Lset, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hxY, hb.2.1, ?_, ?_, ?_⟩
        · dsimp only [x]; rw [flip_comm b.1 b.2.1 b.2.2, flip_self]; exact hb.2.2.2
        · dsimp only [x]; rw [flip_self]; exact hb.2.2.1
        · dsimp only [x]; rw [flip_comm b.1 b.2.1 b.2.2, flip_self, flip_self]; exact hb.1
      · apply Sigma.ext
        · dsimp only [x]; rw [flip_comm b.1 b.2.1 b.2.2, flip_self, flip_self]
        · rfl
  have hL : Lset.card = ∑ x ∈ G.Y, G.twoR x := Finset.card_sigma _ _
  have hR : Rset.card = ∑ v ∈ G.S, G.sDeg v * (G.sDeg v - 1) := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro v _
    let D := Finset.univ.filter fun i : Fin n => flip v i ∈ G.S
    have hEq : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ flip v p.1 ∈ G.S ∧ flip v p.2 ∈ G.S) =
        (D ×ˢ D).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨i, j⟩; simp [D]; tauto
    rw [hEq]
    have hdiag : (D ×ˢ D).filter (fun p => p.1 = p.2) = D.image (fun i => (i, i)) := by
      ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨hi, _⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨k, hk, h⟩; cases h; exact ⟨⟨hk, hk⟩, rfl⟩
    have hsum_c : ((D ×ˢ D).filter (fun p => p.1 ≠ p.2)).card + ((D ×ˢ D).filter (fun p => p.1 = p.2)).card =
        (D ×ˢ D).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : p.1 = p.2 <;> simp [h]
      · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1 h2
    rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_product] at hsum_c
    change ((D ×ˢ D).filter (fun p => p.1 ≠ p.2)).card = D.card * (D.card - 1)
    have hmul : D.card * (D.card - 1) + D.card = D.card * D.card := by
      cases hc : D.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.add_comm]
    omega
  rw [← hL, hbij, hR]
  have hterm : ∀ v ∈ G.S, G.sDeg v * (G.sDeg v - 1) + (if v ∈ G.E0 then 2 else 0) = 2 := by
    intro v hv
    rw [G.sDeg_of_mem_S hv]
    split <;> simp
  have hsum_add : ∑ v ∈ G.S, G.sDeg v * (G.sDeg v - 1) + ∑ v ∈ G.S, (if v ∈ G.E0 then 2 else 0) = 2 * G.S.card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hE0_sum : ∑ v ∈ G.S, (if v ∈ G.E0 then 2 else 0) = if G.isSnake then 4 else 0 := by
    have : ∑ v ∈ G.S, (if v ∈ G.E0 then 2 else 0) = 2 * (G.S.filter (· ∈ G.E0)).card := by
      rw [Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _; split <;> simp
    rw [this]
    have hfilt : G.S.filter (· ∈ G.E0) = G.E0 := by
      ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => G.E0_sub h
    rw [hfilt, G.E0_card]
    cases G.isSnake <;> rfl
  omega

/-- `8 F_5`: number of directed empty squares `(u, i, j)` with `u ∈ Y, i ≠ j`,
and all four corners `u, flip u i, flip u j, flip (flip u i) j ∈ Y`. -/
@[expose] public def eightF5 : Nat :=
  ∑ u ∈ G.Y, (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ flip u p.1 ∈ G.Y ∧ flip u p.2 ∈ G.Y ∧ flip (flip u p.1) p.2 ∈ G.Y).card

/-- Helper: count of ordered pairs of distinct elements in a `Finset`. -/
private lemma card_offdiag_filter {α : Type*} [DecidableEq α] (D : Finset α) :
    ((D ×ˢ D).filter fun p => p.1 ≠ p.2).card = D.card * (D.card - 1) := by
  have hdiag : (D ×ˢ D).filter (fun p => p.1 = p.2) = D.image (fun i => (i, i)) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨hi, _⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨k, hk, h⟩; cases h; exact ⟨⟨hk, hk⟩, rfl⟩
  have hsum_c : ((D ×ˢ D).filter (fun p => p.1 ≠ p.2)).card + ((D ×ˢ D).filter (fun p => p.1 = p.2)).card =
      (D ×ˢ D).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : p.1 = p.2 <;> simp [h]
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1 h2
  rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_product] at hsum_c
  have hmul : D.card * (D.card - 1) + D.card = D.card * D.card := by
    cases hc : D.card with
    | zero => simp
    | succ k => simp [Nat.mul_succ, Nat.add_comm]
  omega

/-- Exact identity for `8 F_5` in terms of `|S|` and the complement shell distribution `y_m`. -/
public theorem eightF5_identity (hn : 3 ≤ n) (h4 : 4 < G.S.card) :
    (G.eightF5 : Int) =
      (n : Int) * (n - 1) * (2 ^ n : Int)
      - (if G.isSnake then 8 * (n : Int) - 16 else 0)
      - 4 * ((n : Int) * n - 3 * n + 3) * (G.S.card : Int)
      + 2 * ∑ m ∈ Finset.range (n + 1), (m : Int) * ((m : Int) - 1) * (G.ym m : Int) := by
  -- Step 1: 4F_3 + 2F_4 = ∑_{v ∈ S} yDeg(v)*(yDeg(v)-1), and 2F_4 + 8F_5 = ∑_{u ∈ Y} yDeg(u)*(yDeg(u)-1),
  --         2F_1 + 4F_3 = ∑_{u ∈ Y} sDeg(u)*(sDeg(u)-1).
  -- Let's define directed counts directly:
  -- dF1 = ∑_{x ∈ Y} twoR(x)
  -- dF3 = ∑_{x ∈ Y} |{(i,j) | i≠j, flip x i ∈ S, flip x j ∈ S, flip (flip x i) j ∈ Y}|
  -- dF4 = ∑_{x ∈ Y} |{(i,j) | i≠j, flip x i ∈ Y, flip x j ∈ Y, flip (flip x i) j ∈ S}|
  let dF1 := ∑ x ∈ G.Y, G.twoR x
  let dF3 := ∑ x ∈ G.Y, (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ flip x p.1 ∈ G.S ∧ flip x p.2 ∈ G.S ∧ flip (flip x p.1) p.2 ∈ G.Y).card
  let dF4 := ∑ x ∈ G.Y, (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ flip x p.1 ∈ G.Y ∧ flip x p.2 ∈ G.Y ∧ flip (flip x p.1) p.2 ∈ G.S).card
  -- Identity A: dF1 + dF3 = ∑_{x ∈ Y} sDeg(x)*(sDeg(x)-1)
  have hA : dF1 + dF3 = ∑ x ∈ G.Y, G.sDeg x * (G.sDeg x - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold twoR
    rw [← Finset.card_union_of_disjoint]
    · let D := Finset.univ.filter fun i : Fin n => flip x i ∈ G.S
      have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 ≠ p.2 ∧ flip x p.1 ∈ G.S ∧ flip x p.2 ∈ G.S ∧ flip (flip x p.1) p.2 ∈ G.S) ∪
          (Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 ≠ p.2 ∧ flip x p.1 ∈ G.S ∧ flip x p.2 ∈ G.S ∧ flip (flip x p.1) p.2 ∈ G.Y) =
          (D ×ˢ D).filter (fun p => p.1 ≠ p.2) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, D, mem_Y]
        tauto
      rw [hEq, card_offdiag_filter]; rfl
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact (G.mem_Y.mp h2.2.2.2) h1.2.2.2
  -- Identity B: dF4 + G.eightF5 = ∑_{x ∈ Y} yDeg(x)*(yDeg(x)-1)
  have hB : dF4 + G.eightF5 = ∑ x ∈ G.Y, G.yDeg x * (G.yDeg x - 1) := by
    unfold eightF5
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.card_union_of_disjoint]
    · let D := Finset.univ.filter fun i : Fin n => flip x i ∈ G.Y
      have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 ≠ p.2 ∧ flip x p.1 ∈ G.Y ∧ flip x p.2 ∈ G.Y ∧ flip (flip x p.1) p.2 ∈ G.S) ∪
          (Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 ≠ p.2 ∧ flip x p.1 ∈ G.Y ∧ flip x p.2 ∈ G.Y ∧ flip (flip x p.1) p.2 ∈ G.Y) =
          (D ×ˢ D).filter (fun p => p.1 ≠ p.2) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, D, mem_Y]
        tauto
      rw [hEq, card_offdiag_filter]; rfl
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact (G.mem_Y.mp h2.2.2.2) h1.2.2.2
  -- Identity C: dF3 + dF4 = ∑_{v ∈ S} yDeg(v)*(yDeg(v)-1)
  -- Proof: bijection between (dF3 ⊔ dF4) and {(v, i, j) | v ∈ S, i ≠ j, flip v i ∈ Y, flip v j ∈ Y}
  -- Wait: for (x, i, j) in dF3 (x ∈ Y, flip x i ∈ S, flip x j ∈ S, flip (flip x i) j ∈ Y):
  --   map to (v := flip x i ∈ S, i, j): flip v i = x ∈ Y, flip v j = flip (flip x i) j ∈ Y, flip (flip v i) j = flip x j ∈ S!
  -- For (x, i, j) in dF4 (x ∈ Y, flip x i ∈ Y, flip x j ∈ Y, flip (flip x i) j ∈ S):
  --   map to (v := flip (flip x i) j ∈ S, i, j): flip v i = flip x j ∈ Y, flip v j = flip x i ∈ Y, flip (flip v i) j = x ∈ Y!
  have hC : dF3 + dF4 = ∑ v ∈ G.S, G.yDeg v * (G.yDeg v - 1) := by
    let S3 := G.S.sigma fun v => Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 ≠ p.2 ∧ flip v p.1 ∈ G.Y ∧ flip v p.2 ∈ G.Y ∧ flip (flip v p.1) p.2 ∈ G.S
    let S4 := G.S.sigma fun v => Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 ≠ p.2 ∧ flip v p.1 ∈ G.Y ∧ flip v p.2 ∈ G.Y ∧ flip (flip v p.1) p.2 ∈ G.Y
    have h3 : dF3 = S3.card := by
      dsimp only [dF3]
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun a _ => ⟨flip a.1 a.2.1, a.2⟩)
      · intro a ha
        simp only [S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        refine ⟨ha.2.2.1, ha.2.1, ?_, ha.2.2.2.2, ?_⟩
        · rw [flip_self]; exact ha.1
        · rw [flip_self]; exact ha.2.2.2.1
      · intro a₁ _ a₂ _ heq
        have hp : a₁.2 = a₂.2 := congrArg Sigma.snd heq
        have hv : flip a₁.1 a₁.2.1 = flip a₂.1 a₂.2.1 := congrArg Sigma.fst heq
        rw [hp] at hv
        exact Sigma.ext (flip_inj_vert hv) (by simp [hp])
      · intro b hb
        simp only [S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨⟨flip b.1 b.2.1, b.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hb.2.2.1, hb.2.1, ?_, ?_, ?_⟩
          · rw [flip_self]; exact hb.1
          · exact hb.2.2.2.2
          · rw [flip_self]; exact hb.2.2.2.1
        · cases b; simp [flip_self]
    have h4eq : dF4 = S4.card := by
      dsimp only [dF4]
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun a _ => ⟨flip (flip a.1 a.2.1) a.2.2, a.2⟩)
      · intro a ha
        simp only [S4, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        refine ⟨ha.2.2.2.2, ha.2.1, ?_, ?_, ?_⟩
        · rw [flip_comm a.1 a.2.1 a.2.2, flip_self]; exact ha.2.2.2.1
        · rw [flip_self]; exact ha.2.2.1
        · rw [flip_comm a.1 a.2.1 a.2.2, flip_self, flip_self]; exact ha.1
      · intro a₁ _ a₂ _ heq
        have hp : a₁.2 = a₂.2 := congrArg Sigma.snd heq
        have hv : flip (flip a₁.1 a₁.2.1) a₁.2.2 = flip (flip a₂.1 a₂.2.1) a₂.2.2 := congrArg Sigma.fst heq
        rw [hp] at hv
        exact Sigma.ext (flip_inj_vert (flip_inj_vert hv)) (by simp [hp])
      · intro b hb
        simp only [S4, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨⟨flip (flip b.1 b.2.1) b.2.2, b.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hb.2.2.2.2, hb.2.1, ?_, ?_, ?_⟩
          · rw [flip_comm b.1 b.2.1 b.2.2, flip_self]; exact hb.2.2.2.1
          · rw [flip_self]; exact hb.2.2.1
          · rw [flip_comm b.1 b.2.1 b.2.2, flip_self, flip_self]; exact hb.1
        · cases b with | mk fst snd => simp [flip_comm fst snd.1 snd.2, flip_self]
    rw [h3, h4eq, Finset.card_sigma, Finset.card_sigma, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.card_union_of_disjoint]
    · let D := Finset.univ.filter fun i : Fin n => flip v i ∈ G.Y
      have hEq : (Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 ≠ p.2 ∧ flip v p.1 ∈ G.Y ∧ flip v p.2 ∈ G.Y ∧ flip (flip v p.1) p.2 ∈ G.S) ∪
          (Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 ≠ p.2 ∧ flip v p.1 ∈ G.Y ∧ flip v p.2 ∈ G.Y ∧ flip (flip v p.1) p.2 ∈ G.Y) =
          (D ×ˢ D).filter (fun p => p.1 ≠ p.2) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, D, mem_Y]
        tauto
      rw [hEq, card_offdiag_filter]; rfl
    · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact (G.mem_Y.mp h2.2.2.2) h1.2.2.2
  -- Evaluate ∑_{v ∈ S} yDeg(v)*(yDeg(v)-1)
  have hS_sum : ((∑ v ∈ G.S, G.yDeg v * (G.yDeg v - 1) : Nat) : Int) =
      ((n : Int) - 2) * ((n : Int) - 3) * (G.S.card : Int) + (if G.isSnake then 4 * ((n : Int) - 2) else 0) := by
    have hterm : ∀ v ∈ G.S, ((G.yDeg v * (G.yDeg v - 1) : Nat) : Int) =
        ((n : Int) - 2) * ((n : Int) - 3) + (if v ∈ G.E0 then 2 * ((n : Int) - 2) else 0) := by
      intro v hv
      have h1 := G.sDeg_add_yDeg v
      have h2 := G.sDeg_of_mem_S hv
      by_cases he : v ∈ G.E0
      · simp only [he, ↓reduceIte] at h2 ⊢
        have hy : G.yDeg v = n - 1 := by omega
        rw [hy, Nat.cast_mul]
        have h1' : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
        have h2' : ((n - 1 - 1 : Nat) : Int) = (n : Int) - 2 := by omega
        rw [h1', h2']; grind
      · simp only [he, ↓reduceIte] at h2 ⊢
        have hy : G.yDeg v = n - 2 := by omega
        rw [hy, Nat.cast_mul]
        have h1' : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
        have h2' : ((n - 2 - 1 : Nat) : Int) = (n : Int) - 3 := by omega
        rw [h1', h2']; grind
    rw [Nat.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hfilt : G.S.filter (· ∈ G.E0) = G.E0 := by
      ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => G.E0_sub h
    have hE0s : ∑ v ∈ G.S, (if v ∈ G.E0 then 2 * ((n : Int) - 2) else 0) =
        (G.S.filter (· ∈ G.E0)).card * (2 * ((n : Int) - 2)) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro v _; split <;> simp
    rw [hE0s, hfilt, G.E0_card]
    cases G.isSnake <;> simp; grind
  -- Express ∑_{x ∈ Y} yDeg(x)*(yDeg(x)-1) and ∑_{x ∈ Y} sDeg(x)*(sDeg(x)-1) in terms of y_m
  have hY_s : ((∑ x ∈ G.Y, G.sDeg x * (G.sDeg x - 1) : Nat) : Int) =
      ∑ m ∈ Finset.range (n + 1), (m : Int) * ((m : Int) - 1) * (G.ym m : Int) := by
    have := G.sum_f_over_Y (fun m => m * (m - 1))
    rw [this, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro m _
    cases m with
    | zero => simp
    | succ k => simp [Nat.cast_mul, Nat.cast_add]
  have hY_y : ((∑ x ∈ G.Y, G.yDeg x * (G.yDeg x - 1) : Nat) : Int) =
      (n : Int) * ((n : Int) - 1) * (∑ m ∈ Finset.range (n + 1), (G.ym m : Int))
      - 2 * ((n : Int) - 1) * (∑ m ∈ Finset.range (n + 1), (m : Int) * (G.ym m : Int))
      + ∑ m ∈ Finset.range (n + 1), (m : Int) * ((m : Int) - 1) * (G.ym m : Int) := by
    have hterm : ∀ x ∈ G.Y, ((G.yDeg x * (G.yDeg x - 1) : Nat) : Int) =
        (n : Int) * ((n : Int) - 1) - 2 * ((n : Int) - 1) * (G.sDeg x : Int) +
          (G.sDeg x : Int) * ((G.sDeg x : Int) - 1) := by
      intro x _
      have hsy := G.sDeg_add_yDeg x
      have h1 : (G.yDeg x : Int) = (n : Int) - (G.sDeg x : Int) := by omega
      cases hy : G.yDeg x with
      | zero =>
        have hs : (G.sDeg x : Int) = (n : Int) := by omega
        simp [hs]; grind
      | succ k =>
        have hk : (k : Int) = (n : Int) - (G.sDeg x : Int) - 1 := by omega
        simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [hk]; grind
    rw [Nat.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_comm, ← Finset.mul_sum]
    have hsum0 : (G.Y.card : Int) = ∑ m ∈ Finset.range (n + 1), (G.ym m : Int) := by
      rw [← G.sum_ym_eq_card_Y, Nat.cast_sum]
    have hsum1 : (∑ x ∈ G.Y, (G.sDeg x : Int)) = ∑ m ∈ Finset.range (n + 1), (m : Int) * (G.ym m : Int) := by
      have := G.sum_f_over_Y (fun m => m)
      rw [← Nat.cast_sum, this, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro m _; simp
    have hsum2 : (∑ x ∈ G.Y, (G.sDeg x : Int) * ((G.sDeg x : Int) - 1)) =
        ∑ m ∈ Finset.range (n + 1), (m : Int) * ((m : Int) - 1) * (G.ym m : Int) := by
      rw [← hY_s, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro x _
      cases hs : G.sDeg x with
      | zero => simp
      | succ k => simp [Nat.cast_mul, Nat.cast_add]
    rw [hsum0, hsum1, hsum2]
  -- Combine hA, hB, hC, sum_twoR_Y, shell_sum, shell_deg1
  have hdF1 : (dF1 : Int) = 2 * (G.S.card : Int) - (if G.isSnake then 4 else 0) := by
    have := G.sum_twoR_Y h4
    change (dF1 : Int) = _
    cases hsn : G.isSnake <;> simp [hsn] at this ⊢ <;> omega
  have hE1 : (∑ m ∈ Finset.range (n + 1), (G.ym m : Int)) = (2 ^ n : Int) - (G.S.card : Int) := by
    have := G.shell_sum
    have h1 : (G.S.card : Int) + ∑ m ∈ Finset.range (n + 1), (G.ym m : Int) = (2 ^ n : Int) := by
      exact_mod_cast this
    omega
  have hE2 : (∑ m ∈ Finset.range (n + 1), (m : Int) * (G.ym m : Int)) =
      ((n : Int) - 2) * (G.S.card : Int) + (if G.isSnake then 2 else 0) := by
    have := G.shell_deg1 (by omega)
    have h1 : (∑ m ∈ Finset.range (n + 1), (m : Int) * (G.ym m : Int)) =
        ((n - 2 : Nat) : Int) * (G.S.card : Int) + (if G.isSnake then 2 else 0) := by
      cases hsn : G.isSnake <;> simp [hsn] at this ⊢ <;> exact_mod_cast this
    have hn2 : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
    rw [hn2] at h1; exact h1
  have hA' : (dF1 : Int) + (dF3 : Int) = ((∑ x ∈ G.Y, G.sDeg x * (G.sDeg x - 1) : Nat) : Int) := by
    exact_mod_cast hA
  have hB' : (dF4 : Int) + (G.eightF5 : Int) = ((∑ x ∈ G.Y, G.yDeg x * (G.yDeg x - 1) : Nat) : Int) := by
    exact_mod_cast hB
  have hC' : (dF3 : Int) + (dF4 : Int) = ((∑ v ∈ G.S, G.yDeg v * (G.yDeg v - 1) : Nat) : Int) := by
    exact_mod_cast hC
  have h8F5_elim : (G.eightF5 : Int) =
      ((∑ x ∈ G.Y, G.yDeg x * (G.yDeg x - 1) : Nat) : Int) +
      ((∑ x ∈ G.Y, G.sDeg x * (G.sDeg x - 1) : Nat) : Int) -
      ((∑ v ∈ G.S, G.yDeg v * (G.yDeg v - 1) : Nat) : Int) - (dF1 : Int) := by omega
  rw [h8F5_elim, hY_y, hY_s, hS_sum, hdF1, hE1, hE2]
  cases G.isSnake <;> (simp; grind)

/-! ### Empty-square (`F_5`) incidence inequalities (`F5_nonneg`, `F5_univ_p0`, `F5_coil_p0`) -/

/-- For a directed complement edge `(u, flip u i)` (`u, flip u i ∈ Y`), the number of empty squares
through it is at least `(n - 1 - s(u) - s(flip u i))_+`. -/
private lemma sqY_edge_lower {u : Fin n → Bool} {i : Fin n} (_hu : u ∈ G.Y) (hw : flip u i ∈ G.Y) :
    ((n : Int) - 1 - G.sDeg u - G.sDeg (flip u i)) ≤
      ((Finset.univ.filter fun j : Fin n =>
        j ≠ i ∧ flip u j ∈ G.Y ∧ flip (flip u i) j ∈ G.Y).card : Int) := by
  let A := Finset.univ.filter fun j : Fin n => j ≠ i ∧ flip u j ∈ G.Y
  let B := Finset.univ.filter fun j : Fin n => j ≠ i ∧ flip (flip u i) j ∈ G.S
  let C := Finset.univ.filter fun j : Fin n => j ≠ i ∧ flip u j ∈ G.Y ∧ flip (flip u i) j ∈ G.Y
  have hAcard : A.card + 1 = G.yDeg u := by
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => flip u j ∈ G.Y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    have hEq : A = (Finset.univ.filter fun j : Fin n => flip u j ∈ G.Y).erase i := by
      ext j; simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    rw [hEq, Finset.card_erase_add_one hmem]; rfl
  have hBcard : B.card ≤ G.sDeg (flip u i) := by
    apply Finset.card_le_card
    intro j hj
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  have hsub : A ⊆ C ∪ B := by
    intro j hj
    simp only [A, C, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases h : flip (flip u i) j ∈ G.S
    · exact Or.inr ⟨hj.1, h⟩
    · exact Or.inl ⟨hj.1, hj.2, G.mem_Y.mpr h⟩
  have hle := Finset.card_le_card hsub
  have hun := Finset.card_union_le C B
  have hsy := G.sDeg_add_yDeg u
  change ((n : Int) - 1 - G.sDeg u - G.sDeg (flip u i)) ≤ (C.card : Int)
  omega

/-- Pointwise integer envelope `(n - 1 - m - t) - max(k - t, 0) ≤ max(n - 1 - m - k, 0)`. -/
private lemma f5_envelope (n m k t : Int) :
    (n - 1 - m - t) - (if 0 ≤ k - t then k - t else 0) ≤
      (if 0 ≤ n - 1 - m - k then n - 1 - m - k else 0) := by
  split <;> split <;> omega

/-- Universal `(p = 0, t)` empty-square lower bound:
`n (n - 1 - t) y_0 - ∑_{k=t+1}^{n-1} (k - t)(n - k) y_k ≤ 8 F_5`. -/
public theorem f5_univ_p0_lower (t : Nat) (_ht : t ≤ n - 1) (hyn : G.ym n = 0) :
    (n : Int) * ((n : Int) - 1 - t) * (G.ym 0 : Int)
      - ∑ k ∈ Finset.range n, (if t < k then ((k : Int) - t) * ((n : Int) - k) else 0) * (G.ym k : Int)
      ≤ (G.eightF5 : Int) := by
  -- Restrict eightF5 sum to u ∈ Y_0
  have hY0_sub : G.Ym 0 ⊆ G.Y := Finset.filter_subset _ _
  have h1 : (∑ u ∈ G.Ym 0, (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ flip u p.1 ∈ G.Y ∧ flip u p.2 ∈ G.Y ∧ flip (flip u p.1) p.2 ∈ G.Y).card : Int)
      ≤ (G.eightF5 : Int) := by
    unfold eightF5
    exact_mod_cast Finset.sum_le_sum_of_subset hY0_sub
  -- For each u ∈ Y_0, rewrite the pair count as ∑_{i : Fin n} sqY(u, flip u i)
  have h2 : ∀ u ∈ G.Ym 0,
      ((Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ flip u p.1 ∈ G.Y ∧ flip u p.2 ∈ G.Y ∧ flip (flip u p.1) p.2 ∈ G.Y).card : Int) ≥
      ∑ i : Fin n, (((n : Int) - 1 - t) - (if 0 ≤ (G.sDeg (flip u i) : Int) - t then (G.sDeg (flip u i) : Int) - t else 0)) := by
    intro u hu
    have huY : u ∈ G.Y := (Finset.mem_filter.mp hu).1
    have hu0 : G.sDeg u = 0 := (Finset.mem_filter.mp hu).2
    have hallY : ∀ i : Fin n, flip u i ∈ G.Y := by
      intro i
      by_contra hnot
      have hS : flip u i ∈ G.S := by rw [mem_Y] at hnot; exact Classical.byContradiction hnot
      have hpos : 0 < G.sDeg u := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
      omega
    have hsplit : (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ≠ p.2 ∧ flip u p.1 ∈ G.Y ∧ flip u p.2 ∈ G.Y ∧ flip (flip u p.1) p.2 ∈ G.Y).card =
        ∑ i : Fin n, (Finset.univ.filter fun j : Fin n =>
          j ≠ i ∧ flip u j ∈ G.Y ∧ flip (flip u i) j ∈ G.Y).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.symm, hp.2.2.1, hp.2.2.2⟩
      · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Sigma.fst heq) (by simpa using congrArg Sigma.snd heq)
      · intro a ha
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨(a.1, a.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1.symm, hallY a.1, ha.2.1, ha.2.2⟩, rfl⟩
    rw [hsplit, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    have hlb := G.sqY_edge_lower huY (hallY i)
    have hnonneg : (0 : Int) ≤ ((Finset.univ.filter fun j : Fin n =>
        j ≠ i ∧ flip u j ∈ G.Y ∧ flip (flip u i) j ∈ G.Y).card : Int) := Nat.cast_nonneg _
    have henv := f5_envelope n 0 (G.sDeg (flip u i)) t
    rw [hu0] at hlb
    simp only [Nat.cast_zero, sub_zero] at hlb henv
    split at henv <;> omega
  have h3 := Finset.sum_le_sum h2
  -- Expand ∑_{u ∈ Y_0} ∑_{i} (...) = n*(n-1-t)*y_0 - ∑_{u ∈ Y_0} ∑_{i} (s(flip u i) - t)_+
  have h4 : ∑ u ∈ G.Ym 0, ∑ i : Fin n,
        (((n : Int) - 1 - t) - (if 0 ≤ (G.sDeg (flip u i) : Int) - t then (G.sDeg (flip u i) : Int) - t else 0)) =
      (n : Int) * ((n : Int) - 1 - t) * (G.ym 0 : Int) -
      ∑ u ∈ G.Ym 0, ∑ i : Fin n, (if 0 ≤ (G.sDeg (flip u i) : Int) - t then (G.sDeg (flip u i) : Int) - t else 0) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ym]
    grind
  -- Bound the subtracted double sum by swapping u and w = flip u i
  have hswap : ∑ u ∈ G.Ym 0, ∑ i : Fin n,
        (if 0 ≤ (G.sDeg (flip u i) : Int) - t then (G.sDeg (flip u i) : Int) - t else 0) =
      ∑ w ∈ G.Y, ((Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card : Int) *
        (if 0 ≤ (G.sDeg w : Int) - t then (G.sDeg w : Int) - t else 0) := by
    have hl : ∀ u ∈ G.Ym 0,
        ∑ i : Fin n, (if 0 ≤ (G.sDeg (flip u i) : Int) - t then (G.sDeg (flip u i) : Int) - t else 0) =
        ∑ w ∈ G.Y, if Adj u w then (if 0 ≤ (G.sDeg w : Int) - t then (G.sDeg w : Int) - t else 0) else 0 := by
      intro u hu
      have hu0 : G.sDeg u = 0 := (Finset.mem_filter.mp hu).2
      have hallY : ∀ i : Fin n, flip u i ∈ G.Y := by
        intro i; by_contra hnot
        have hS : flip u i ∈ G.S := by rw [mem_Y] at hnot; exact Classical.byContradiction hnot
        have hpos : 0 < G.sDeg u := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
        omega
      conv_rhs => rw [← Finset.sum_filter]
      apply Finset.sum_bij (fun i _ => flip u i)
      · intro i _; exact Finset.mem_filter.mpr ⟨hallY i, adj_flip u i⟩
      · intro i₁ _ i₂ _ heq; exact flip_inj_coord heq
      · intro w hw
        obtain ⟨i, rfl⟩ := adj_iff_exists_flip.mp (Finset.mem_filter.mp hw).2
        exact ⟨i, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [Finset.sum_congr rfl hl, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (G.Ym 0).filter (fun u => Adj u w) = (G.Ym 0).filter (Adj w) := by
      ext u; simp [adj_symm]
    rw [hcard, card_adj_filter]
  -- Bound |N(w) ∩ Y_0| ≤ yDeg(w) = n - sDeg(w)
  have hle_sum : ∑ w ∈ G.Y, ((Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card : Int) *
        (if 0 ≤ (G.sDeg w : Int) - t then (G.sDeg w : Int) - t else 0) ≤
      ∑ k ∈ Finset.range n, (if t < k then ((k : Int) - t) * ((n : Int) - k) else 0) * (G.ym k : Int) := by
    have hpt : ∀ w ∈ G.Y,
        ((Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card : Int) *
          (if 0 ≤ (G.sDeg w : Int) - t then (G.sDeg w : Int) - t else 0) ≤
        (if t < G.sDeg w then ((G.sDeg w : Int) - t) * ((n : Int) - G.sDeg w) else 0) := by
      intro w _
      have hsub : (Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card ≤ G.yDeg w :=
        Finset.card_le_card ((fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY0_sub (Finset.mem_filter.mp hi).2⟩))
      have hsy := G.sDeg_add_yDeg w
      by_cases htk : t < G.sDeg w
      · have hpos : (0 : Int) ≤ (G.sDeg w : Int) - t := by omega
        simp only [htk, hpos, ↓reduceIte]
        have hle' : ((Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card : Int) ≤ (n : Int) - G.sDeg w := by omega
        have := Int.mul_le_mul_of_nonneg_right hle' hpos
        linarith [this]
      · by_cases hpos : (0 : Int) ≤ (G.sDeg w : Int) - t
        · have heq : (G.sDeg w : Int) - t = 0 := by omega
          simp [htk, heq]
        · simp only [htk, hpos, ↓reduceIte, mul_zero, le_refl]
    calc ∑ w ∈ G.Y, _ ≤ ∑ w ∈ G.Y, (if t < G.sDeg w then ((G.sDeg w : Int) - t) * ((n : Int) - G.sDeg w) else 0) :=
          Finset.sum_le_sum hpt
      _ = ∑ k ∈ Finset.range (n + 1), (if t < k then ((k : Int) - t) * ((n : Int) - k) else 0) * (G.ym k : Int) := by
          have hpart : G.Y = (Finset.range (n + 1)).biUnion G.Ym := by
            ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Ym, Finset.mem_filter]
            exact ⟨fun hx => ⟨G.sDeg x, Nat.lt_succ_of_le (G.sDeg_le_n x), hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
          conv_lhs => rw [hpart]
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro k _
            have hconst : ∑ w ∈ G.Ym k, (if t < G.sDeg w then ((G.sDeg w : Int) - t) * ((n : Int) - G.sDeg w) else 0) =
                ∑ _w ∈ G.Ym k, (if t < k then ((k : Int) - t) * ((n : Int) - k) else 0) := by
              apply Finset.sum_congr rfl; intro w hw; rw [(Finset.mem_filter.mp hw).2]
            rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, ym]
          · intro a _ b _ hab; exact Finset.disjoint_filter.mpr (fun x _ ha hb => hab (ha.symm.trans hb))
      _ = ∑ k ∈ Finset.range n, (if t < k then ((k : Int) - t) * ((n : Int) - k) else 0) * (G.ym k : Int) := by
          rw [Finset.sum_range_succ, hyn]; simp
  omega

/-- Coil strengthening of `f5_univ_p0_lower`: for a coil with `|S| > 2n`, every `w ∈ Y_k` (`1 ≤ k ≤ n - 1`)
has at most `n - 1 - k` neighbors in `Y_0`. -/
public theorem f5_coil_p0_lower (hn : 2 ≤ n) (_hcoil : G.isSnake = false) (hbig : 2 * n < G.S.card)
    (t : Nat) (_ht : t ≤ n - 2) (_hyn : G.ym n = 0) :
    (n : Int) * ((n : Int) - 1 - t) * (G.ym 0 : Int)
      - ∑ k ∈ Finset.range (n - 1), (if t < k then ((k : Int) - t) * ((n : Int) - 1 - k) else 0) * (G.ym k : Int)
      ≤ (G.eightF5 : Int) := by
  -- First prove the coil neighbor bound: for w ∈ Y with 1 ≤ sDeg(w) ≤ n - 1, |N(w) ∩ Y_0| ≤ n - 1 - sDeg(w)
  have hcoil_nbr : ∀ w ∈ G.Y, 1 ≤ G.sDeg w →
      (Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card ≤ G.yDeg w - 1 := by
    intro w hw hpos
    have hwS : w ∉ G.S := G.mem_Y.mp hw
    have hY0_sub : G.Ym 0 ⊆ G.Y := Finset.filter_subset _ _
    have hle : (Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card ≤ G.yDeg w :=
      Finset.card_le_card ((fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY0_sub (Finset.mem_filter.mp hi).2⟩))
    by_contra hgt
    have heq : (Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card = G.yDeg w := by omega
    have hset_eq : (Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0) =
        (Finset.univ.filter fun i : Fin n => flip w i ∈ G.Y) :=
      Finset.eq_of_subset_of_card_le ((fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY0_sub (Finset.mem_filter.mp hi).2⟩)) (le_of_eq heq.symm)
    -- Every Y-neighbor of w is in Y_0, so its S-degree is 0!
    have hY_in_Y0 : ∀ r : Fin n, flip w r ∈ G.Y → G.sDeg (flip w r) = 0 := by
      intro r hr
      have : r ∈ Finset.univ.filter (fun i : Fin n => flip w i ∈ G.Ym 0) := by
        rw [hset_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp this).2).2
    -- Now trap S inside W1_S ∪ W2_S where W1_S = {flip w i | flip w i ∈ S} (size k ≤ n - 1)
    let I := Finset.univ.filter fun i : Fin n => flip w i ∈ G.S
    let W1 := I.image (flip w)
    let W2 := (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≠ p.2 ∧ flip (flip w p.1) p.2 ∈ G.S).image (fun p => flip (flip w p.1) p.2)
    let T := W1 ∪ W2
    have hW1_sub : W1 ⊆ G.S := by
      intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hi).2
    have hW2_sub : W2 ⊆ G.S := by
      intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hp).2.2.2.2
    have hTS : T ⊆ G.S := Finset.union_subset hW1_sub hW2_sub
    have hTne : T.Nonempty := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨flip w i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩
    have hTclosed : ∀ v ∈ T, ∀ z ∈ G.S, Adj v z → z ∈ T := by
      intro v hv z hz hadj
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hadj
        by_cases hij : i = j
        · subst hij; rw [flip_self] at hz; exact absurd hz hwS
        · by_cases hjI : j ∈ I
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hjI, hij, hz⟩, rfl⟩)
          · -- flip w j ∈ Y, so flip w j ∈ Y_0, contradicting flip (flip w j) i = flip (flip w i) j ∈ S!
            have hjY : flip w j ∈ G.Y := G.mem_Y.mpr (by simpa [I] using hjI)
            have h0 := hY_in_Y0 j hjY
            have hpos' : 0 < G.sDeg (flip w j) := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rw [flip_comm]; exact hz⟩⟩
            omega
      · obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hv2
        have hp' := (Finset.mem_filter.mp hp).2
        have ha : flip w a ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp'.1)
        have hb : flip w b ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp'.2.1)
        have hab : flip w a ≠ flip w b := fun h => hp'.2.2.1 (flip_inj_coord h)
        exact G.all_nbrs_in_of_two_nbrs hTS hp'.2.2.2 ha hb hab
          (adj_symm.mpr (adj_flip _ b)) (by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)) z hz hadj
    have hTeq : T = G.S := G.connected T hTS hTne hTclosed
    have hW1_card : W1.card = G.sDeg w := Finset.card_image_of_injective _ (fun _ _ h => flip_inj_coord h)
    -- 2 * |W2| ≤ 2 * |W1| since every z ∈ W2 has 2 neighbors in W1 and every v ∈ W1 has deg_S ≤ 2
    have h2W2 : 2 * W2.card ≤ 2 * W1.card := by
      have h1 : 2 * W2.card ≤ ∑ z ∈ W2, (W1.filter (Adj z)).card := by
        calc 2 * W2.card = ∑ _z ∈ W2, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ z ∈ W2, (W1.filter (Adj z)).card := by
            apply Finset.sum_le_sum; intro z hz
            obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hz
            have hp' := (Finset.mem_filter.mp hp).2
            have hsub : ({flip w a, flip w b} : Finset _) ⊆ W1.filter (Adj (flip (flip w a) b)) := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp'.1, adj_symm.mpr (adj_flip _ b)⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp'.2.1, by rw [flip_comm]; exact adj_symm.mpr (adj_flip _ a)⟩
            have hc := Finset.card_le_card hsub
            rwa [Finset.card_pair (fun h => hp'.2.2.1 (flip_inj_coord h))] at hc
      have h2 : ∑ z ∈ W2, (W1.filter (Adj z)).card = ∑ v ∈ W1, (W2.filter (Adj v)).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro z _; simp [adj_symm]
      have h3 : ∑ v ∈ W1, (W2.filter (Adj v)).card ≤ ∑ v ∈ W1, 2 := by
        apply Finset.sum_le_sum; intro v hv
        calc (W2.filter (Adj v)).card ≤ (G.S.filter (Adj v)).card := Finset.card_le_card (Finset.filter_subset_filter _ hW2_sub)
          _ ≤ 2 := by rw [G.deg_eq v (hW1_sub hv)]; split <;> omega
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm] at h3
      omega
    have hScard : G.S.card ≤ W1.card + W2.card := by rw [← hTeq]; exact Finset.card_union_le _ _
    have hsw : G.sDeg w ≤ n := G.sDeg_le_n w
    omega
  -- Now repeat the exact same envelope sum as f5_univ_p0_lower, using hcoil_nbr!
  have hY0_sub : G.Ym 0 ⊆ G.Y := Finset.filter_subset _ _
  have h1 : (∑ u ∈ G.Ym 0, (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ flip u p.1 ∈ G.Y ∧ flip u p.2 ∈ G.Y ∧ flip (flip u p.1) p.2 ∈ G.Y).card : Int)
      ≤ (G.eightF5 : Int) := by
    unfold eightF5
    exact_mod_cast Finset.sum_le_sum_of_subset hY0_sub
  have h2 : ∀ u ∈ G.Ym 0,
      ((Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ flip u p.1 ∈ G.Y ∧ flip u p.2 ∈ G.Y ∧ flip (flip u p.1) p.2 ∈ G.Y).card : Int) ≥
      ∑ i : Fin n, (((n : Int) - 1 - t) - (if 0 ≤ (G.sDeg (flip u i) : Int) - t then (G.sDeg (flip u i) : Int) - t else 0)) := by
    intro u hu
    have huY : u ∈ G.Y := (Finset.mem_filter.mp hu).1
    have hu0 : G.sDeg u = 0 := (Finset.mem_filter.mp hu).2
    have hallY : ∀ i : Fin n, flip u i ∈ G.Y := by
      intro i; by_contra hnot
      have hS : flip u i ∈ G.S := by rw [mem_Y] at hnot; exact Classical.byContradiction hnot
      have hpos : 0 < G.sDeg u := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
      omega
    have hsplit : (Finset.univ.filter fun p : Fin n × Fin n =>
          p.1 ≠ p.2 ∧ flip u p.1 ∈ G.Y ∧ flip u p.2 ∈ G.Y ∧ flip (flip u p.1) p.2 ∈ G.Y).card =
        ∑ i : Fin n, (Finset.univ.filter fun j : Fin n =>
          j ≠ i ∧ flip u j ∈ G.Y ∧ flip (flip u i) j ∈ G.Y).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.symm, hp.2.2.1, hp.2.2.2⟩
      · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Sigma.fst heq) (by simpa using congrArg Sigma.snd heq)
      · intro a ha
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨(a.1, a.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1.symm, hallY a.1, ha.2.1, ha.2.2⟩, rfl⟩
    rw [hsplit, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    have hlb := G.sqY_edge_lower huY (hallY i)
    have hnonneg : (0 : Int) ≤ ((Finset.univ.filter fun j : Fin n =>
        j ≠ i ∧ flip u j ∈ G.Y ∧ flip (flip u i) j ∈ G.Y).card : Int) := Nat.cast_nonneg _
    have henv := f5_envelope n 0 (G.sDeg (flip u i)) t
    rw [hu0] at hlb
    simp only [Nat.cast_zero, sub_zero] at hlb henv
    split at henv <;> omega
  have h3 := Finset.sum_le_sum h2
  have h4 : ∑ u ∈ G.Ym 0, ∑ i : Fin n,
        (((n : Int) - 1 - t) - (if 0 ≤ (G.sDeg (flip u i) : Int) - t then (G.sDeg (flip u i) : Int) - t else 0)) =
      (n : Int) * ((n : Int) - 1 - t) * (G.ym 0 : Int) -
      ∑ u ∈ G.Ym 0, ∑ i : Fin n, (if 0 ≤ (G.sDeg (flip u i) : Int) - t then (G.sDeg (flip u i) : Int) - t else 0) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ym]
    grind
  have hswap : ∑ u ∈ G.Ym 0, ∑ i : Fin n,
        (if 0 ≤ (G.sDeg (flip u i) : Int) - t then (G.sDeg (flip u i) : Int) - t else 0) =
      ∑ w ∈ G.Y, ((Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card : Int) *
        (if 0 ≤ (G.sDeg w : Int) - t then (G.sDeg w : Int) - t else 0) := by
    have hl : ∀ u ∈ G.Ym 0,
        ∑ i : Fin n, (if 0 ≤ (G.sDeg (flip u i) : Int) - t then (G.sDeg (flip u i) : Int) - t else 0) =
        ∑ w ∈ G.Y, if Adj u w then (if 0 ≤ (G.sDeg w : Int) - t then (G.sDeg w : Int) - t else 0) else 0 := by
      intro u hu
      have hu0 : G.sDeg u = 0 := (Finset.mem_filter.mp hu).2
      have hallY : ∀ i : Fin n, flip u i ∈ G.Y := by
        intro i; by_contra hnot
        have hS : flip u i ∈ G.S := by rw [mem_Y] at hnot; exact Classical.byContradiction hnot
        have hpos : 0 < G.sDeg u := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
        omega
      conv_rhs => rw [← Finset.sum_filter]
      apply Finset.sum_bij (fun i _ => flip u i)
      · intro i _; exact Finset.mem_filter.mpr ⟨hallY i, adj_flip u i⟩
      · intro i₁ _ i₂ _ heq; exact flip_inj_coord heq
      · intro w hw
        obtain ⟨i, rfl⟩ := adj_iff_exists_flip.mp (Finset.mem_filter.mp hw).2
        exact ⟨i, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [Finset.sum_congr rfl hl, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (G.Ym 0).filter (fun u => Adj u w) = (G.Ym 0).filter (Adj w) := by
      ext u; simp [adj_symm]
    rw [hcard, card_adj_filter]
  have hle_sum : ∑ w ∈ G.Y, ((Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card : Int) *
        (if 0 ≤ (G.sDeg w : Int) - t then (G.sDeg w : Int) - t else 0) ≤
      ∑ k ∈ Finset.range (n - 1), (if t < k then ((k : Int) - t) * ((n : Int) - 1 - k) else 0) * (G.ym k : Int) := by
    have hpt : ∀ w ∈ G.Y,
        ((Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card : Int) *
          (if 0 ≤ (G.sDeg w : Int) - t then (G.sDeg w : Int) - t else 0) ≤
        (if t < G.sDeg w ∧ G.sDeg w < n - 1 then ((G.sDeg w : Int) - t) * ((n : Int) - 1 - G.sDeg w) else 0) := by
      intro w hw
      have hsy := G.sDeg_add_yDeg w
      by_cases htk : t < G.sDeg w
      · have hpos : (0 : Int) ≤ (G.sDeg w : Int) - t := by omega
        have hcn := hcoil_nbr w hw (by omega)
        by_cases hlt : G.sDeg w < n - 1
        · simp only [htk, hlt, and_self, hpos, ↓reduceIte]
          have hle' : ((Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card : Int) ≤ (n : Int) - 1 - G.sDeg w := by omega
          have := Int.mul_le_mul_of_nonneg_right hle' hpos
          linarith [this]
        · -- G.sDeg w ≥ n - 1 => yDeg w ≤ 1 => yDeg w - 1 = 0 => card = 0!
          have h0 : (Finset.univ.filter fun i : Fin n => flip w i ∈ G.Ym 0).card = 0 := by omega
          simp [hlt, h0]
      · by_cases hpos : (0 : Int) ≤ (G.sDeg w : Int) - t
        · have heq : (G.sDeg w : Int) - t = 0 := by omega
          simp [htk, heq]
        · simp only [htk, false_and, hpos, ↓reduceIte, mul_zero, le_refl]
    calc ∑ w ∈ G.Y, _ ≤ ∑ w ∈ G.Y,
          (if t < G.sDeg w ∧ G.sDeg w < n - 1 then ((G.sDeg w : Int) - t) * ((n : Int) - 1 - G.sDeg w) else 0) :=
          Finset.sum_le_sum hpt
      _ = ∑ k ∈ Finset.range (n + 1),
          (if t < k ∧ k < n - 1 then ((k : Int) - t) * ((n : Int) - 1 - k) else 0) * (G.ym k : Int) := by
          have hpart : G.Y = (Finset.range (n + 1)).biUnion G.Ym := by
            ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Ym, Finset.mem_filter]
            exact ⟨fun hx => ⟨G.sDeg x, Nat.lt_succ_of_le (G.sDeg_le_n x), hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
          conv_lhs => rw [hpart]
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro k _
            have hconst : ∑ w ∈ G.Ym k,
                  (if t < G.sDeg w ∧ G.sDeg w < n - 1 then ((G.sDeg w : Int) - t) * ((n : Int) - 1 - G.sDeg w) else 0) =
                ∑ _w ∈ G.Ym k, (if t < k ∧ k < n - 1 then ((k : Int) - t) * ((n : Int) - 1 - k) else 0) := by
              apply Finset.sum_congr rfl; intro w hw; rw [(Finset.mem_filter.mp hw).2]
            rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, ym]
          · intro a _ b _ hab; exact Finset.disjoint_filter.mpr (fun x _ ha hb => hab (ha.symm.trans hb))
      _ = ∑ k ∈ Finset.range (n - 1),
          (if t < k then ((k : Int) - t) * ((n : Int) - 1 - k) else 0) * (G.ym k : Int) := by
          rw [show n + 1 = (n - 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [show ¬(n - 1 < n - 1) by omega, show ¬(n - 1 + 1 < n - 1) by omega, and_false, ↓reduceIte,
            zero_mul, add_zero]
          apply Finset.sum_congr rfl
          intro k hk
          have hkn : k < n - 1 := Finset.mem_range.mp hk
          simp [hkn]
  omega

end CubeSubgraph

end LeapsInBounds.Proofs.HypercubeShell
