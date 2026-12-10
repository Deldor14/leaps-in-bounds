module

public import LeapsInBounds.Proofs.BookRamseyGen.HistAcc

/-!
# Book Ramsey cells: the degree histograms checked at the leaves of the enumeration

`histAcc` compares the enumeration `enumA` with a literal sorted list of histograms. For large cells that list is
too big, so here the enumeration `covA` runs a test `cov` at every leaf instead (same accumulators, same pruning):
every histogram listed by `enumA` passes `cov` (`covA_enumA`), so `upper_of_cov` needs only the window check
`histWin` and one proof that `cov` implies `NoHist`.

The enumeration tree can be cut into many small theorems: `nodeOK cov vals pre` is the subtree below a prefix
`pre` of counts (its accumulators are dot products of `pre`), and `nodeOK_of_children` assembles a node from its
children, each of them pruned (`prunedP`) or checked.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- `cov` holds at every count vector of the enumeration below the state `(ds, left, aF, aP, aD)`; `pre` is the
reversed prefix. -/
def covA (cov : List ℕ → Bool) : List ℕ → ℕ → ℤ → ℤ → ℤ → List ℕ → Bool
  | [], left, aF, aP, aD, pre =>
      !(decide (left = 0) && decide (aF % 2 = 0) && decide (aP ≤ aF) && decide (aD % 2 = 0)) || cov pre.reverse
  | d :: ds, left, aF, aP, aD, pre =>
      (List.range (left + 1)).all (fun (k : ℕ) =>
        forceInt (aF + fN d * (k : ℤ)) (fun aF' => forceNat (left - k) (fun left' =>
          decide (aF' + maxL (ds.map fN) * (left' : ℤ) < 0) ||
            forceInt (aP + pN d * (k : ℤ)) (fun aP' => forceInt (aD + iN d * (k : ℤ)) (fun aD' =>
              covA cov ds left' aF' aP' aD' (k :: pre))))))

theorem covA_enumA (cov : List ℕ → Bool) : ∀ (ds : List ℕ) (left : ℕ) (aF aP aD : ℤ) (pre : List ℕ),
    covA cov ds left aF aP aD pre = true → ∀ v ∈ enumA ds left aF aP aD, cov (pre.reverse ++ v) = true
  | [], left, aF, aP, aD, pre, h, v, hv => by
    simp only [enumA] at hv
    split_ifs at hv with hc
    · simp only [List.mem_singleton] at hv
      subst hv
      simp only [covA, hc, Bool.not_true, Bool.false_or] at h
      simpa using h
    · simp at hv
  | d :: ds, left, aF, aP, aD, pre, h, v, hv => by
    simp only [enumA, List.mem_flatMap, List.mem_range, forceInt_eq, forceNat_eq] at hv
    obtain ⟨k, hk, hv⟩ := hv
    split_ifs at hv with hp
    · simp at hv
    · simp only [List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      simp only [covA, List.all_eq_true, List.mem_range, forceInt_eq, forceNat_eq] at h
      have hk' := h k hk
      simp only [hp, decide_false, Bool.false_or] at hk'
      have := covA_enumA cov ds _ _ _ _ (k :: pre) hk' w hw
      simpa [List.reverse_cons, List.append_assoc] using this

/-- The window checks of `histAcc`. -/
def histWin (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) : Bool :=
  decide vals.Nodup && decide (vals.map fN = fs) && decide (vals.map pN = ps) &&
    fs.all (fun f => decide (f ≤ M)) &&
    (List.range Cell.N).all (fun d => decide (fN d ≤ M) && (vals.contains d || decide (fN d + (NV - 1) * M < 0)))

/-- If the window is complete, every leaf of the enumeration passes `cov`, and `cov` excludes its histogram, then
`R(B_m, B_n) ≤ N`. -/
theorem upper_of_cov (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (cov : List ℕ → Bool)
    (hw : histWin vals fs ps M = true) (hc : covA cov vals Cell.N 0 0 0 [] = true)
    (hno : ∀ hv, cov hv = true → NoHist vals hv) : LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  apply upper_of_acc vals fs ps M (enumA vals Cell.N 0 0 0)
  · simp only [histAcc, decide_true, Bool.and_true]
    exact hw
  · intro hv hmem
    exact hno hv (by simpa using covA_enumA cov vals _ _ _ _ [] hc hv hmem)

/-! ## Cutting the enumeration at prefixes -/

/-- `∑ g(d_i) k_i` over a prefix `ks` of counts of the degrees `ds`. -/
def dotL (g : ℕ → ℤ) : List ℕ → List ℕ → ℤ
  | d :: ds, k :: ks => g d * (k : ℤ) + dotL g ds ks
  | _, _ => 0

omit [Cell] in
theorem dotL_snoc (g : ℕ → ℤ) : ∀ (ds pre : List ℕ) (k : ℕ) (h : pre.length < ds.length),
    dotL g ds (pre ++ [k]) = dotL g ds pre + g ds[pre.length] * (k : ℤ)
  | [], _, _, h => by simp at h
  | d :: ds, [], k, _ => by simp [dotL]
  | d :: ds, p :: pre, k, h => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    simp only [List.cons_append, dotL, List.length_cons, List.getElem_cons_succ, dotL_snoc g ds pre k h]
    ring

/-- The subtree of the enumeration below the prefix `pre`. -/
def nodeOK (cov : List ℕ → Bool) (vals pre : List ℕ) : Bool :=
  covA cov (vals.drop pre.length) (Cell.N - pre.sum) (dotL fN vals pre) (dotL pN vals pre) (dotL iN vals pre)
    pre.reverse

/-- The prefix `pre` is cut off by the budget test of the enumeration. -/
def prunedP (vals pre : List ℕ) : Bool :=
  decide (dotL fN vals pre + maxL ((vals.drop pre.length).map fN) * ((Cell.N - pre.sum : ℕ) : ℤ) < 0)

theorem nodeOK_root (cov : List ℕ → Bool) (vals : List ℕ) :
    nodeOK cov vals [] = covA cov vals Cell.N 0 0 0 [] := by
  cases vals <;> rfl

/-- A node of the enumeration is checked if each child is pruned or checked. -/
theorem nodeOK_of_children (cov : List ℕ → Bool) (vals pre : List ℕ) (hlen : pre.length < vals.length)
    (h : ∀ k, k ≤ Cell.N - pre.sum → prunedP vals (pre ++ [k]) = true ∨ nodeOK cov vals (pre ++ [k]) = true) :
    nodeOK cov vals pre = true := by
  have hd : vals.drop pre.length = vals[pre.length] :: vals.drop (pre.length + 1) := List.drop_eq_getElem_cons hlen
  unfold nodeOK
  rw [hd]
  simp only [covA, List.all_eq_true, List.mem_range, forceInt_eq, forceNat_eq, Bool.or_eq_true, decide_eq_true_eq]
  intro k hk
  have e1 : ((pre ++ [k]).length) = pre.length + 1 := by simp
  have e2 : (pre ++ [k]).sum = pre.sum + k := by simp
  have e3 : (pre ++ [k]).reverse = k :: pre.reverse := by simp
  rcases h k (by omega) with hp | hn
  · left
    simp only [prunedP, decide_eq_true_eq, e1, e2, dotL_snoc fN vals pre k hlen] at hp
    rw [show Cell.N - pre.sum - k = Cell.N - (pre.sum + k) by omega]
    exact hp
  · right
    simp only [nodeOK, e1, e2, e3, dotL_snoc fN vals pre k hlen, dotL_snoc pN vals pre k hlen,
      dotL_snoc iN vals pre k hlen] at hn
    rw [show Cell.N - pre.sum - k = Cell.N - (pre.sum + k) by omega]
    exact hn

end LeapsInBounds.Proofs.BookRamseyGen
