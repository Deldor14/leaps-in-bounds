module

public import LeapsInBounds.Statements.SortingNetwork
public import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

/-!
# Information bound for comparator networks

Run the network backwards from the sorted permutation. Each comparator
has at most two possible predecessors, obtained by either keeping or
exchanging its wires. Every permutation must occur among these inputs.
-/

namespace LeapsInBounds.Proofs.SortingNetworkInformation

open LeapsInBounds.SortingNetwork

private abbrev Input := ℕ → ℕ
private abbrev Comp := ℕ × ℕ
private def lo (c : Comp) := min c.1 c.2
private def hi (c : Comp) := max c.1 c.2
private def flip (c : Comp) (v : Input) : Input := v ∘ Equiv.swap (lo c) (hi c)

private lemma flip_twice (c : Comp) (v : Input) : flip c (flip c v) = v := by
  funext k; simp [flip]

private lemma comparator (v : Input) (c : Comp) :
    applyComparator v c = v ∨ applyComparator v c = flip c v := by
  let a := lo c
  let b := hi c
  change (fun k => if k = a then min (v a) (v b) else if k = b then max (v a) (v b) else v k) = v ∨ _
  by_cases h : v a ≤ v b
  · left; funext k
    rw [min_eq_left h, max_eq_right h]
    split_ifs with ha hb <;> simp_all
  · right
    have ba := le_of_lt (lt_of_not_ge h)
    have ne : a ≠ b := fun eq => h (le_of_eq (congrArg v eq))
    funext k
    change (if k = a then min (v a) (v b) else if k = b then max (v a) (v b) else v k) =
      v (Equiv.swap a b k)
    by_cases ha : k = a
    · subst k; simp [min_eq_right ba]
    · by_cases hb : k = b
      · subst k; simp [ne.symm, max_eq_left ba]
      · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]

private def predecessors : List Comp → Input → List Input
  | [], w => [w]
  | c :: cs, w =>
    let tail := predecessors cs w
    tail ++ tail.map (flip c)

private lemma count_predecessors (net : List Comp) (w : Input) :
    (predecessors net w).length = 2^net.length := by
  induction net with
  | nil => simp [predecessors]
  | cons c cs ih => simp [predecessors, ih, pow_succ]; omega

private lemma possible (net : List Comp) (v : Input) : v ∈ predecessors net (run net v) := by
  induction net generalizing v with
  | nil => simp [predecessors, run]
  | cons c cs ih =>
    change v ∈ predecessors cs (run cs (applyComparator v c)) ++ _
    have mem := ih (applyComparator v c)
    rcases comparator v c with eq | eq
    · apply List.mem_append_left; simpa only [eq] using mem
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,mem,by rw [eq, flip_twice]⟩

private def extend {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  if h : k < n then (p ⟨k,h⟩).val else k

private lemma extend_injective (n : ℕ) : Function.Injective (@extend n) := by
  intro p q eq
  ext i
  have h := congrFun eq i.val
  simpa [extend, i.isLt] using h

private lemma flip_extend {n : ℕ} (p : Equiv.Perm (Fin n)) (c : Comp)
    (ha : lo c < n) (hb : hi c < n) :
    flip c (extend p) = extend ((Equiv.swap ⟨lo c, ha⟩ ⟨hi c, hb⟩).trans p) := by
  funext k
  by_cases h1 : k = lo c
  · subst k; simp [flip, extend, ha, hb]
  · by_cases h2 : k = hi c
    · subst k; simp [flip, extend, ha, hb]
    · by_cases hk : k < n
      · have na : (⟨k,hk⟩ : Fin n) ≠ ⟨lo c,ha⟩ := by simpa [Fin.ext_iff] using h1
        have nb : (⟨k,hk⟩ : Fin n) ≠ ⟨hi c,hb⟩ := by simpa [Fin.ext_iff] using h2
        simp [flip, extend, hk, Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne na nb]
      · simp [flip, extend, hk, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma runs_permutation {n : ℕ} (net : List Comp) (network : IsNetwork n net)
    (p : Equiv.Perm (Fin n)) : ∃ q : Equiv.Perm (Fin n), run net (extend p) = extend q := by
  induction net generalizing p with
  | nil => exact ⟨p,rfl⟩
  | cons c cs ih =>
    obtain ⟨ha,hb,-⟩ := network c (by simp)
    have tail : IsNetwork n cs := fun x hx => network x (by simp [hx])
    change ∃ q : Equiv.Perm (Fin n), run cs (applyComparator (extend p) c) = extend q
    rcases comparator (extend p) c with h | h
    · rw [h]; exact ih tail p
    · rw [h, flip_extend p c (lt_of_le_of_lt (min_le_left _ _) ha) (max_lt ha hb)]
      exact ih tail _

private lemma sorted (n : ℕ) (net : List Comp) (network : IsNetwork n net)
    (sorts : Sorts n net) (p : Equiv.Perm (Fin n)) : run net (extend p) = id := by
  obtain ⟨q, hq⟩ := runs_permutation net network p
  have mono : Monotone q := by
    intro i j hij
    have h := sorts (extend p) i j hij j.isLt
    rw [hq] at h
    simpa [extend, i.isLt, j.isLt] using h
  have eq := (mono.strictMono_of_injective q.injective).eq_id
  rw [hq]
  funext k
  by_cases hk : k < n
  · have fixed := congrFun eq ⟨k,hk⟩
    simp [extend, hk, fixed]
  · simp [extend, hk]

/-- Every sorting network of size s on n wires satisfies n! ≤ 2^s. -/
public theorem factorial_le (n : ℕ) (net : List (ℕ × ℕ)) (network : IsNetwork n net)
    (sorts : Sorts n net) : n.factorial ≤ 2^net.length := by
  classical
  let S := (predecessors net id).toFinset
  have mem (p : Equiv.Perm (Fin n)) : extend p ∈ S := by
    have h := possible net (extend p)
    rw [sorted n net network sorts p] at h
    exact List.mem_toFinset.mpr h
  let embed (p : Equiv.Perm (Fin n)) : S := ⟨extend p, mem p⟩
  have inj : Function.Injective embed := fun _ _ h => extend_injective n (congrArg Subtype.val h)
  calc n.factorial = Fintype.card (Equiv.Perm (Fin n)) := by simp [Fintype.card_perm]
       _ ≤ Fintype.card S := Fintype.card_le_of_injective embed inj
       _ = S.card := Fintype.card_coe _
       _ ≤ (predecessors net id).length := List.toFinset_card_le _
       _ = 2^net.length := count_predecessors net id

/-- The information bound gives 118 comparisons on 32 wires. -/
public theorem lower_32 : SizeLowerBound 32 118 := by
  intro net hn hs
  by_contra! h
  have high := factorial_le 32 net hn hs
  have low : 2^net.length ≤ (2:ℕ)^117 := Nat.pow_le_pow_right (by decide) (by omega)
  exact (by decide : ¬ (32 : ℕ).factorial ≤ 2^117) (high.trans low)

end LeapsInBounds.Proofs.SortingNetworkInformation
