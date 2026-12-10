module

public import LeapsInBounds.Proofs.BookRamseyGen.PageRows
public import LeapsInBounds.Proofs.BookRamseyGen.HistCov
public import LeapsInBounds.Proofs.BookRamseyGen.GBudget
public import LeapsInBounds.Proofs.BookRamseyGen.PrefixBound

/-!
# Book Ramsey cells: a pair-state filter valid for every completion of a partial histogram

A node of the histogram search fixes some class counts and leaves the rest open. It is a list of rows
`(d, lo, al)`: the count of degree `d` is at least `lo`, and equals `lo` unless `al` (the degree is still allowed for
the `R = N - ∑ lo` open vertices). Every real pair state `(i, j, a, c)` passes the filter `envFilt` of the node:

* in the colour of the pair (a view, `PageRows`), every common neighbour `w` of the pair has view degree at most
  `N + 3l - u - v` (`tri_ieX` and the edge caps), so the codegree `t` is at most the number `availN` of other vertices
  that may have such a degree;
* if `t ≥ 2` and `Z = N - u - v + t < b + 2 - 4l`, the common neighbours are pairwise adjacent and any two have
  degree sum at most `5l + Z - 4` (`two_page` and the caps), so all but one have degree at most `⌊(5l + Z - 4)/2⌋`.

The prefix envelope (these filters, the rooted cut with open slots, and optional-degree elimination) is due to
ChatGPT (GPT-6.2); formalised and checked here.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

section Generic
variable {V : Type*} [Fintype V] [DecidableEq V] (X : V → V → ℤ)
  (hsym : ∀ x y, X x y = X y x) (h01 : ∀ x y, X x y = 0 ∨ X x y = 1) (hdiag : ∀ x, X x x = 0) (l b : ℤ)
  (hcap : ∀ x y, x ≠ y → cX X x y ≤ X x y * (l + b - dX X x - dX X y) + (dX X x + dX X y - b))

omit [DecidableEq V] in
include hcap in
theorem ecapX {x y : V} (ne : x ≠ y) (h : X x y = 1) : cX X x y ≤ l := by
  have := hcap x y ne; rw [h] at this; linarith

omit [DecidableEq V] in
include hcap in
theorem ncapX {x y : V} (ne : x ≠ y) (h : X x y = 0) : cX X x y ≤ dX X x + dX X y - b := by
  have := hcap x y ne; rw [h] at this; linarith

/-- The indicator of `d ≤ T`. -/
def indLe (d T : ℤ) : ℤ := if d ≤ T then 1 else 0

omit [Fintype V] [DecidableEq V] in
include h01 in
theorem prod01 (x y w : V) : X x w * X y w = 0 ∨ X x w * X y w = 1 := by
  rcases h01 x w with a | a <;> rcases h01 y w with c | c <;> simp [a, c]

omit [DecidableEq V] in
include h01 hdiag hcap in
/-- Every common neighbour of an edge `ov` has degree at most `N + 3l - d_o - d_v`. -/
theorem pages_tri {o v : V} (ne : o ≠ v) (hov : X o v = 1) :
    cX X o v = ∑ w, X o w * X v w * indLe (dX X w) (Fintype.card V + 3 * l - dX X o - dX X v) := by
  simp only [cX]
  apply sum_congr rfl; intro w _
  rcases h01 o w with a | a
  · simp [a]
  rcases h01 v w with c | c
  · simp [c]
  have wo : o ≠ w := by rintro rfl; rw [hdiag] at a; omega
  have wv : v ≠ w := by rintro rfl; rw [hdiag] at c; omega
  have t := tri_ieX X h01 o v w
  have c1 := ecapX X l b hcap ne hov
  have c2 := ecapX X l b hcap wv c
  have c3 := ecapX X l b hcap wo a
  have q : dX X w ≤ (Fintype.card V : ℤ) + 3 * l - dX X o - dX X v := by linarith
  simp [a, c, indLe, q]

include hdiag h01 in
/-- The common neighbours of `o ≠ v` with degree at most `T` are among the other vertices of such degree. -/
theorem pages_avail {o v : V} (ne : o ≠ v) (T : ℤ) :
    ∑ w, X o w * X v w * indLe (dX X w) T ≤
      ∑ w, indLe (dX X w) T - indLe (dX X o) T - indLe (dX X v) T := by
  have e : ∑ w, indLe (dX X w) T - indLe (dX X o) T - indLe (dX X v) T =
      ∑ w, (indLe (dX X w) T - (if w = o then indLe (dX X o) T else 0) - (if w = v then indLe (dX X v) T else 0)) := by
    rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq']; simp
  rw [e]
  apply sum_le_sum; intro w _
  have i01 : indLe (dX X w) T = 0 ∨ indLe (dX X w) T = 1 := by unfold indLe; split_ifs <;> simp
  by_cases e1 : w = o
  · subst e1; simp [hdiag, ne]
  by_cases e2 : w = v
  · subst e2; simp [hdiag, e1]
  simp only [e1, e2, ↓reduceIte, sub_zero]
  rcases prod01 X h01 o v w with p | p <;> rw [p] <;> rcases i01 with q | q <;> rw [q] <;> norm_num

include hsym h01 hdiag hcap in
/-- If `t ≥ 2` and `Z < b + 2 - 4l`, all but one common neighbour have degree at most `⌊(5l + Z - 4)/2⌋`. -/
theorem pages_two {o v : V} (ne : o ≠ v) (hov : X o v = 1)
    (hz : (Fintype.card V : ℤ) - dX X o - dX X v + cX X o v < b + 2 - 4 * l) :
    cX X o v - 1 ≤ ∑ w, X o w * X v w * indLe (dX X w) (min (Fintype.card V + 3 * l - dX X o - dX X v)
      ((5 * l + ((Fintype.card V : ℤ) - dX X o - dX X v + cX X o v) - 4) / 2)) := by
  set Z := (Fintype.card V : ℤ) - dX X o - dX X v + cX X o v with hZ
  set s := (5 * l + Z - 4) / 2 with hs
  set th := (Fintype.card V : ℤ) + 3 * l - dX X o - dX X v
  -- at most one common neighbour above `s`
  have big : ∑ w, X o w * X v w * (if s < dX X w then 1 else 0) ≤ 1 := by
    by_contra hb
    push Not at hb
    set S := univ.filter (fun w => X o w = 1 ∧ X v w = 1 ∧ s < dX X w)
    have e : ∑ w, X o w * X v w * (if s < dX X w then (1 : ℤ) else 0) = (S.card : ℤ) := by
      simp only [S, card_filter, Nat.cast_sum]
      apply sum_congr rfl; intro w _
      rcases h01 o w with a | a <;> rcases h01 v w with c | c <;> by_cases q : s < dX X w <;> simp [a, c, q]
    rw [e] at hb
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by exact_mod_cast hb)
    simp only [S, mem_filter, mem_univ, true_and] at hx hy
    obtain ⟨hox, hvx, sx⟩ := hx
    obtain ⟨hoy, hvy, sy⟩ := hy
    have nd : ∀ {a c : V}, X a c = 1 → a ≠ c := by intro a c h e; subst e; rw [hdiag] at h; omega
    have tp := two_page X hsym h01 hdiag hov hox hvx hoy hvy
    have c1 := ecapX X l b hcap (Ne.symm (nd hox)) (by rw [hsym]; exact hox)
    have c2 := ecapX X l b hcap (Ne.symm (nd hvx)) (by rw [hsym]; exact hvx)
    have c3 := ecapX X l b hcap (Ne.symm (nd hoy)) (by rw [hsym]; exact hoy)
    have c4 := ecapX X l b hcap (Ne.symm (nd hvy)) (by rw [hsym]; exact hvy)
    rcases h01 x y with a | a
    · have := ncapX X l b hcap hxy a
      rw [a] at tp
      linarith
    · have := ecapX X l b hcap hxy a
      rw [a] at tp
      omega
  have pt : ∀ w, X o w * X v w * indLe (dX X w) th - X o w * X v w * (if s < dX X w then 1 else 0) ≤
      X o w * X v w * indLe (dX X w) (min th s) := by
    intro w
    rcases prod01 X h01 o v w with p | p <;> rw [p]
    · simp
    · simp only [indLe, one_mul]
      by_cases q1 : dX X w ≤ th <;> by_cases q2 : s < dX X w <;> simp [q1, q2] <;> omega
  have sm := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  rw [sum_sub_distrib, ← pages_tri X h01 hdiag l b hcap ne hov] at sm
  linarith

end Generic

variable [Cell]
set_option linter.concreteInstances false

/-- The book size and `b` of a view. -/
def lV (rd : Bool) : ℤ := bif rd then (CR : ℤ) else (CB : ℤ)
def bV (rd : Bool) : ℤ := bif rd then bR else bB

section View
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include red blue in
/-- The edge and non-edge caps of a view. -/
theorem view_cap (rd : Bool) : ∀ x y, x ≠ y → cX (viewX G rd) x y ≤ viewX G rd x y *
    (lV rd + bV rd - dX (viewX G rd) x - dX (viewX G rd) y) + (dX (viewX G rd) x + dX (viewX G rd) y - bV rd) := by
  intro x y ne
  have t := tdef_nonneg G red blue x y
  cases rd
  · have h := hD_blue G x y
    simp only [ne, ↓reduceIte, add_zero] at h
    show cX (ab G) x y ≤ ab G x y * ((CB : ℤ) + bB - dX (ab G) x - dX (ab G) y) + (dX (ab G) x + dX (ab G) y - bB)
    linarith
  · have h := hD_red G x y
    simp only [ne, ↓reduceIte, add_zero] at h
    show cX (ar G) x y ≤ ar G x y * ((CR : ℤ) + bR - dX (ar G) x - dX (ar G) y) + (dX (ar G) x + dX (ar G) y - bR)
    linarith

end View

/-! ## Nodes and the filter -/

/-- A node row: degree, lower bound of its count, still open. -/
abbrev Row := ℤ × ℤ × Bool

/-- A node row and a real class `(degree, count)`. -/
def RowFit (r : Row) (p : ℤ × ℤ) : Prop := r.1 = p.1 ∧ 0 ≤ r.2.1 ∧ r.2.1 ≤ p.2 ∧ (r.2.2 = false → p.2 = r.2.1)

/-- The open vertices `R = N - ∑ lo`. -/
def openR (nd : List Row) : ℤ := NV - (nd.map (fun r => r.2.1)).sum

/-- An upper bound for the number of vertices of view degree at most `T`, other than two vertices of degrees `i, j`. -/
def availN (nd : List Row) (R : ℤ) (rd : Bool) (T i j : ℤ) : ℤ :=
  (nd.map (fun r => r.2.1 * indLe (vD rd r.1) T)).sum +
    R * (if nd.any (fun r => r.2.2 && decide (vD rd r.1 ≤ T)) then 1 else 0) -
    indLe (vD rd i) T - indLe (vD rd j) T

/-- The pair-state filter of a node (`R` its open vertices): the triangle and two-page thresholds of the pages. -/
def envFilt (nd : List Row) (R : ℤ) : StFilt := fun i j a c =>
  decide (vC (decide (a = 1)) i j a c ≤ availN nd R (decide (a = 1))
      (NV + 3 * lV (decide (a = 1)) - vD (decide (a = 1)) i - vD (decide (a = 1)) j) i j) &&
    (!(decide (2 ≤ vC (decide (a = 1)) i j a c) &&
        decide (NV - vD (decide (a = 1)) i - vD (decide (a = 1)) j + vC (decide (a = 1)) i j a c <
          bV (decide (a = 1)) + 2 - 4 * lV (decide (a = 1)))) ||
      decide (vC (decide (a = 1)) i j a c - 1 ≤ availN nd R (decide (a = 1))
        (min (NV + 3 * lV (decide (a = 1)) - vD (decide (a = 1)) i - vD (decide (a = 1)) j)
          ((5 * lV (decide (a = 1)) + (NV - vD (decide (a = 1)) i - vD (decide (a = 1)) j +
            vC (decide (a = 1)) i j a c) - 4) / 2)) i j))

/-- `envFilt` with its first availability bound `A1` given. -/
def envFiltA (nd : List Row) (R : ℤ) (i j a A1 c : ℤ) : Bool :=
  decide (vC (decide (a = 1)) i j a c ≤ A1) &&
    (!(decide (2 ≤ vC (decide (a = 1)) i j a c) &&
        decide (NV - vD (decide (a = 1)) i - vD (decide (a = 1)) j + vC (decide (a = 1)) i j a c <
          bV (decide (a = 1)) + 2 - 4 * lV (decide (a = 1)))) ||
      decide (vC (decide (a = 1)) i j a c - 1 ≤ availN nd R (decide (a = 1))
        (min (NV + 3 * lV (decide (a = 1)) - vD (decide (a = 1)) i - vD (decide (a = 1)) j)
          ((5 * lV (decide (a = 1)) + (NV - vD (decide (a = 1)) i - vD (decide (a = 1)) j +
            vC (decide (a = 1)) i j a c) - 4) / 2)) i j))

omit [Cell] in
/-- Open counts above their lower bounds are bounded by `M` each. -/
theorem fit_sum (g : ℤ → ℤ) (M : ℤ) : ∀ (nd : List Row) (cls : List (ℤ × ℤ)), List.Forall₂ RowFit nd cls →
    (∀ r ∈ nd, ∀ p ∈ cls, RowFit r p → r.2.1 < p.2 → g r.1 ≤ M) →
    (cls.map (fun p => p.2 * g p.1)).sum ≤ (nd.map (fun r => r.2.1 * g r.1)).sum +
      ((cls.map Prod.snd).sum - (nd.map (fun r => r.2.1)).sum) * M
  | [], [], _, _ => by simp
  | r :: nd, p :: cls, h, hM => by
    rcases List.forall₂_cons.mp h with ⟨h1, h2⟩
    have ih := fit_sum g M nd cls h2
      (fun r' hr p' hp => hM r' (List.mem_cons_of_mem _ hr) p' (List.mem_cons_of_mem _ hp))
    have one : p.2 * g p.1 ≤ r.2.1 * g r.1 + (p.2 - r.2.1) * M := by
      obtain ⟨e, -, hl, -⟩ := id h1
      rcases lt_or_eq_of_le hl with lt | eq
      · have := hM r (by simp) p (by simp) h1 lt
        rw [← e]; nlinarith
      · rw [← e, ← eq]; ring_nf; rfl
    simp only [List.map_cons, List.sum_cons]
    linarith
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)

/-! ## The degree budget as a node rejection (`GBudget`) -/

/-- The minimum of a list (`0` for the empty list). -/
def minZ : List ℤ → ℤ
  | [] => 0
  | [a] => a
  | a :: b :: l => min a (minZ (b :: l))

omit [Cell] in
theorem minZ_le : ∀ (l : List ℤ) (x : ℤ), x ∈ l → minZ l ≤ x
  | [], _, h => by simp at h
  | [a], x, h => by simp only [List.mem_singleton] at h; simp [minZ, h]
  | a :: b :: l, x, h => by
    simp only [minZ]
    rcases List.mem_cons.mp h with e | h'
    · rw [e]; exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (minZ_le (b :: l) x h')

/-- The minimum of `g` over the open rows. -/
def gMin (g : ℤ → ℤ) (nd : List Row) : ℤ := minZ ((nd.filter fun r => r.2.2).map fun r => g r.1)

/-- The budget rejection of a node. -/
def gRej (g : ℤ → ℤ) (nd : List Row) : Bool :=
  decide (0 < (nd.map fun r => r.2.1 * g r.1).sum + openR nd * gMin g nd)

/-- A node rejected by the budget has no fitting class list that satisfies the budget. -/
theorem gRej_sound (g : ℤ → ℤ) (nd : List Row) (cls : List (ℤ × ℤ)) (hfit : List.Forall₂ RowFit nd cls)
    (hN : (cls.map Prod.snd).sum = NV) (hb : (cls.map fun p => p.2 * g p.1).sum ≤ 0) : gRej g nd = false := by
  have key := fit_sum (fun d => -g d) (-gMin g nd) nd cls hfit (by
    intro r hr p _ hrp hlt
    have ho : r.2.2 = true := by
      by_contra h
      have := hrp.2.2.2 (by simpa using h)
      omega
    have := minZ_le ((nd.filter fun r => r.2.2).map fun r => g r.1) (g r.1)
      (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simpa using ho⟩, rfl⟩)
    simp only [gMin]
    linarith)
  have neg : ∀ {β : Type} (l : List β) (a b : β → ℤ),
      (l.map fun x => a x * -b x).sum = -(l.map fun x => a x * b x).sum := by
    intro β l a b
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [neg cls (fun p => p.2) (fun p => g p.1), neg nd (fun r => r.2.1) (fun r => g r.1), hN] at key
  unfold gRej openR
  rw [decide_eq_false_iff_not, not_lt]
  nlinarith

section Real
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
  (nd : List Row) (hfit : List.Forall₂ RowFit nd cls)

include hnd hmem hcnt in
/-- The class counts sum to `N`. -/
theorem sum_cnt : (cls.map Prod.snd).sum = NV := by
  have := wfiber1 G cls hnd hmem hcnt (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin] at this
  rw [← cardNVc] at *
  simp only [Fintype.card_fin] at *
  rw [List.map_congr_left (fun p _ => (mul_one p.2).symm) ] at this
  simpa [NV] using this.symm

include hnd hmem hcnt hfit in
/-- The number of vertices of view degree at most `T`. -/
theorem avail_real (rd : Bool) (T : ℤ) :
    ∑ w, indLe (dX (viewX G rd) w) T ≤ (nd.map (fun r => r.2.1 * indLe (vD rd r.1) T)).sum +
      openR nd * (if nd.any (fun r => r.2.2 && decide (vD rd r.1 ≤ T)) then 1 else 0) := by
  simp only [view_d]
  rw [wfiber1 G cls hnd hmem hcnt (fun d => indLe (vD rd d) T)]
  have := fit_sum (fun d => indLe (vD rd d) T) (if nd.any (fun r => r.2.2 && decide (vD rd r.1 ≤ T)) then 1 else 0)
    nd cls hfit (by
      intro r hr p _ hrp lt
      have al : r.2.2 = true := by
        by_contra h
        have := hrp.2.2.2 (by simpa using h)
        omega
      by_cases q : vD rd r.1 ≤ T
      · have : nd.any (fun r => r.2.2 && decide (vD rd r.1 ≤ T)) = true :=
          List.any_eq_true.mpr ⟨r, hr, by simp [al, q]⟩
        simp [this, indLe, q]
      · simp only [indLe, q, ↓reduceIte]; split_ifs <;> norm_num)
  rw [sum_cnt G cls hnd hmem hcnt] at this
  simpa [openR] using this

include hnd hmem hcnt hfit red blue in
/-- Every real pair state passes the filter of a node that the real classes fit. -/
theorem envFilt_real (R : ℤ) (hR : R = openR nd) {o v : Fin Cell.N} (ne : o ≠ v) :
    envFilt nd R (degR G o) (degR G v) (ar G o v) (cRR G o v) = true := by
  set rd := decide (ar G o v = 1) with hrd
  have h01 := view01 G rd
  have hsym := viewSym G rd
  have hdiag := viewDiag G rd
  have hd := view_d G rd
  have hac := view_ac G rd ne
  have hcap := view_cap G red blue rd
  have hav := avail_real G cls hnd hmem hcnt nd hfit rd
  have hov : viewX G rd o v = 1 := by
    rw [hac.1]
    rcases ar_zero_or_one G o v with a | a <;> simp [hrd, a, vA]
  have key : ∀ T, ∑ w, viewX G rd o w * viewX G rd v w * indLe (dX (viewX G rd) w) T ≤
      availN nd R rd T (degR G o) (degR G v) := by
    intro T
    have h1 := pages_avail (viewX G rd) h01 hdiag ne T
    have h2 := hav T
    rw [hd o, hd v] at h1
    simp only [availN, hR]
    linarith
  have ct := hac.2
  simp only [envFilt, ← hrd, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rw [← ct, ← hd o, ← hd v]
  have cardV : ((Fintype.card (Fin Cell.N) : ℕ) : ℤ) = NV := cardNVc
  refine ⟨?_, ?_⟩
  · have := pages_tri (viewX G rd) h01 hdiag (lV rd) (bV rd) hcap ne hov
    rw [cardV] at this
    rw [this]; exact key _
  · by_cases g : 2 ≤ cX (viewX G rd) o v ∧
        NV - dX (viewX G rd) o - dX (viewX G rd) v + cX (viewX G rd) o v < bV rd + 2 - 4 * lV rd
    · right
      have := pages_two (viewX G rd) hsym h01 hdiag (lV rd) (bV rd) hcap ne hov (by rw [cardV]; exact g.2)
      rw [cardV] at this
      exact this.trans (key _)
    · left
      by_contra hc
      push Not at hc
      exact g ⟨by omega, by omega⟩

end Real

/-! ## The rooted cut with open vertices -/

/-- The allowed codegrees of a pair of degrees `i, j` and colour `a`. -/
def stF (ok : StFilt) (i j a : ℤ) : List ℤ := (rngQ8 i j a).filter (fun c => ok i j a c)

/-- The vertex bound of `CutRows` from the two colour maxima. -/
def ubZ (θ : ℤ) : Option ℤ → Option ℤ → ℤ
  | some x, some y => x + max (y - x - θ) 0
  | none, some y => y - θ
  | some x, none => x
  | none, none => 0

omit [Cell] in
theorem ubZ_eq (ok : StFilt) (p q β i θ j : ℤ) [Cell] :
    ub0Q8 ok p q β i θ j = ubZ θ (zQ8 ok p q β i j 0) (zQ8 ok p q β i j 1) := by
  unfold ub0Q8
  cases zQ8 ok p q β i j 0 <;> cases zQ8 ok p q β i j 1 <;> rfl

/-- A row with the two colour maxima of its term. -/
abbrev ZRow := ℤ × ℤ × Bool × Option ℤ × Option ℤ

def zrow (ok : StFilt) (p q β i : ℤ) (r : Row) : ZRow := (r.1, r.2.1, r.2.2, zQ8 ok p q β i r.1 0, zQ8 ok p q β i r.1 1)

/-- The largest bound of an open vertex. -/
def fmZ (θ : ℤ) (zr : List ZRow) : ℤ :=
  (maxOptL ((zr.filter (fun z => z.2.2.1 && (z.2.2.2.1.isSome || z.2.2.2.2.isSome))).map
    (fun z => ubZ θ z.2.2.2.1 z.2.2.2.2))).getD 0

/-- The upper bound of the rooted cut inequality at a root of degree `i`, with `R` open vertices. -/
def boundZ (zr : List ZRow) (zi0 zi1 : Option ℤ) (p q i θ R : ℤ) : ℤ :=
  constQ8 p q i + (zr.map (fun z => z.2.1 * ubZ θ z.2.2.2.1 z.2.2.2.2)).sum - ubZ θ zi0 zi1 + θ * i + R * fmZ θ zr

/-- The gains tried as `θ`. -/
def thetasZ (zr : List ZRow) : List ℤ :=
  0 :: 1073741824 :: -1073741824 ::
    (((maxOptL ((zr.filter (fun z => z.2.2.1)).filterMap (fun z => z.2.2.2.2))).getD 0) -
      ((maxOptL ((zr.filter (fun z => z.2.2.1)).filterMap (fun z => z.2.2.2.1))).getD 0)) ::
    zr.filterMap (fun z => match z.2.2.2.1, z.2.2.2.2 with
      | some x, some y => some (y - x)
      | _, _ => none)

def forceIL {α : Type} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | z :: l, k => forceInt z (fun z' => forceIL l (fun l' => k (z' :: l')))

omit [Cell] in
theorem forceIL_eq {α : Type} : ∀ (l : List ℤ) (k : List ℤ → α), forceIL l k = k l
  | [], _ => rfl
  | z :: l, k => by simp only [forceIL, forceInt_eq, forceIL_eq l]

/-- Evaluates rows once. -/
abbrev StRow := ℤ × ℤ × Bool × List (ℤ × ℤ × ℤ) × List (ℤ × ℤ × ℤ)

def forceSt {α : Type} : List StRow → (List StRow → α) → α
  | [], k => k []
  | (d, lo, al, f0, f1) :: l, k => forceInt d (fun d' => forceInt lo (fun lo' => forceTrips f0 (fun f0' =>
      forceTrips f1 (fun f1' => match al with
        | true => forceSt l (fun l' => k ((d', lo', true, f0', f1') :: l'))
        | false => forceSt l (fun l' => k ((d', lo', false, f0', f1') :: l'))))))

omit [Cell] in
theorem forceSt_eq {α : Type} : ∀ (l : List StRow) (k : List StRow → α), forceSt l k = k l
  | [], _ => rfl
  | (d, lo, al, f0, f1) :: l, k => by
    cases al <;> simp only [forceSt, forceInt_eq, forceTrips_eq, forceSt_eq l]

def forceOpt {α : Type} (o : Option ℤ) (k : Option ℤ → α) : α :=
  match o with
  | none => k none
  | some x => forceInt x (fun x' => k (some x'))

omit [Cell] in
theorem forceOpt_eq {α : Type} (o : Option ℤ) (k : Option ℤ → α) : forceOpt o k = k o := by
  cases o <;> simp [forceOpt, forceInt_eq]

def forceZ {α : Type} : List ZRow → (List ZRow → α) → α
  | [], k => k []
  | (d, lo, al, z0, z1) :: l, k => forceInt d (fun d' => forceInt lo (fun lo' => forceOpt z0 (fun z0' =>
      forceOpt z1 (fun z1' => match al with
        | true => forceZ l (fun l' => k ((d', lo', true, z0', z1') :: l'))
        | false => forceZ l (fun l' => k ((d', lo', false, z0', z1') :: l'))))))

omit [Cell] in
theorem forceZ_eq {α : Type} : ∀ (l : List ZRow) (k : List ZRow → α), forceZ l k = k l
  | [], _ => rfl
  | (d, lo, al, z0, z1) :: l, k => by
    cases al <;> simp only [forceZ, forceInt_eq, forceOpt_eq, forceZ_eq l]

/-- `envFiltA` with the view quantities evaluated once. -/
def envFiltB (nd : List Row) (R : ℤ) (rd : Bool) (i j a A1 c : ℤ) : Bool :=
  forceInt (vC rd i j a c) (fun t => forceInt (NV - vD rd i - vD rd j + vC rd i j a c) (fun Z =>
    decide (t ≤ A1) && (!(decide (2 ≤ t) && decide (Z < bV rd + 2 - 4 * lV rd)) ||
      decide (t - 1 ≤ availN nd R rd (min (NV + 3 * lV rd - vD rd i - vD rd j) ((5 * lV rd + Z - 4) / 2)) i j))))

theorem envFiltB_eq (nd : List Row) (R i j a A1 c : ℤ) :
    envFiltB nd R (decide (a = 1)) i j a A1 c = envFiltA nd R i j a A1 c := by
  simp only [envFiltB, forceInt_eq, envFiltA]

/-- The allowed codegrees, with the first availability bound computed once. -/
def stFE (nd : List Row) (R i j a : ℤ) : List ℤ :=
  forceInt (availN nd R (decide (a = 1))
      (NV + 3 * lV (decide (a = 1)) - vD (decide (a = 1)) i - vD (decide (a = 1)) j) i j)
    (fun A1 => match decide (a = 1) with
      | true => (rngQ8 i j a).filter (fun c => envFiltB nd R true i j a A1 c)
      | false => (rngQ8 i j a).filter (fun c => envFiltB nd R false i j a A1 c))

theorem stFE_eq (nd : List Row) (R i j a : ℤ) : stFE nd R i j a = stF (envFilt nd R) i j a := by
  simp only [stFE, forceInt_eq]
  have : ∀ c, envFilt nd R i j a c = envFiltA nd R i j a (availN nd R (decide (a = 1))
      (NV + 3 * lV (decide (a = 1)) - vD (decide (a = 1)) i - vD (decide (a = 1)) j) i j) c := fun c => rfl
  unfold stF
  rw [List.filter_congr (fun c _ => this c)]
  cases h : decide (a = 1) <;> simp only [] <;>
    exact List.filter_congr (fun c _ => by rw [← h, envFiltB_eq])

/-- The red cut, blue cut and walk terms of a state. -/
def tripQ (i j a c : ℤ) : ℤ × ℤ × ℤ :=
  (Fcut CR bR i j a c, Fcut CB bB (NV - 1 - i) (NV - 1 - j) (1 - a) (NV - 2 - i - j + 2 * a + c), c - a * (j - 1))

def linQ (par : ℤ × ℤ × ℤ) (t : ℤ × ℤ × ℤ) : ℤ := par.1 * t.1 + par.2.1 * t.2.1 + par.2.2 * t.2.2

theorem zQ8_E (nd : List Row) (R : ℤ) (par : ℤ × ℤ × ℤ) (i j a : ℤ) :
    maxOptL (((stFE nd R i j a).map (tripQ i j a)).map (linQ par)) =
      zQ8 (envFilt nd R) par.1 par.2.1 par.2.2 i j a := by
  rw [stFE_eq, List.map_map]; rfl

/-- The bound of `boundZ` with the rows of zero lower count dropped and the open rows listed. -/
def boundF (zf zo : List ZRow) (zi0 zi1 : Option ℤ) (p q i θ R : ℤ) : ℤ :=
  constQ8 p q i + (zf.map (fun z => z.2.1 * ubZ θ z.2.2.2.1 z.2.2.2.2)).sum - ubZ θ zi0 zi1 + θ * i +
    R * (maxOptL (zo.map (fun z => ubZ θ z.2.2.2.1 z.2.2.2.2))).getD 0

omit [Cell] in
theorem sum_filter_zero {α : Type*} (P : α → Bool) (f : α → ℤ) : ∀ l : List α, (∀ x ∈ l, P x = false → f x = 0) →
    ((l.filter P).map f).sum = (l.map f).sum
  | [], _ => rfl
  | x :: l, h => by
    have ih := sum_filter_zero P f l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hx : P x
    · rw [List.filter_cons_of_neg (by simp [hx]), ih, List.map_cons, List.sum_cons, h x (by simp) hx, zero_add]
    · rw [List.filter_cons_of_pos hx, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]

omit [Cell] in
theorem sum_filter_lo (u : ZRow → ℤ) (zr : List ZRow) :
    ((zr.filter (fun z => decide (z.2.1 ≠ 0))).map (fun z => z.2.1 * u z)).sum = (zr.map (fun z => z.2.1 * u z)).sum :=
  sum_filter_zero _ _ zr (fun z _ h => by simp at h; simp [h])

theorem boundF_eq (zr : List ZRow) (zi0 zi1 : Option ℤ) (p q i θ R : ℤ) :
    boundF (zr.filter (fun z => decide (z.2.1 ≠ 0))) (zr.filter (fun z => z.2.2.1 && (z.2.2.2.1.isSome || z.2.2.2.2.isSome)))
      zi0 zi1 p q i θ R = boundZ zr zi0 zi1 p q i θ R := by
  simp only [boundF, boundZ, fmZ, sum_filter_lo]

/-- The gains tried as `θ`: those of the fixed rows and of the open vertices. -/
def thetasF (zf zo : List ZRow) : List ℤ :=
  0 :: 1073741824 :: -1073741824 ::
    ((maxOptL (zo.filterMap (fun z => z.2.2.2.2))).getD 0 - (maxOptL (zo.filterMap (fun z => z.2.2.2.1))).getD 0) ::
    zf.filterMap (fun z => match z.2.2.2.1, z.2.2.2.2 with
      | some x, some y => some (y - x)
      | _, _ => none)

/-- Evaluates rows once. -/
def forceRw {α : Type} : List Row → (List Row → α) → α
  | [], k => k []
  | (d, lo, al) :: l, k => forceInt d (fun d' => forceInt lo (fun lo' => match al with
      | true => forceRw l (fun l' => k ((d', lo', true) :: l'))
      | false => forceRw l (fun l' => k ((d', lo', false) :: l'))))

omit [Cell] in
theorem forceRw_eq {α : Type} : ∀ (l : List Row) (k : List Row → α), forceRw l k = k l
  | [], _ => rfl
  | (d, lo, al) :: l, k => by cases al <;> simp only [forceRw, forceInt_eq, forceRw_eq l]

/-- The rows that enter the rooted cut: a fixed vertex or an open degree. -/
def relRow (r : Row) : Bool := decide (r.2.1 ≠ 0) || r.2.2

omit [Cell] in
theorem filter_rel {β : Type*} (f : Row → β) (q : β → Bool) (hq : ∀ r, q (f r) = true → relRow r = true) :
    ∀ l : List Row, ((l.filter relRow).map f).filter q = (l.map f).filter q
  | [] => rfl
  | r :: l => by
    have ih := filter_rel f q hq l
    cases h : relRow r
    · have : q (f r) = false := by
        cases e : q (f r)
        · rfl
        · rw [hq r e] at h; exact absurd h (by simp)
      simp [h, this, ih]
    · simp [List.filter_cons, h, ih]

omit [Cell] in
theorem availN_rel (nd : List Row) (R : ℤ) (rd : Bool) (T i j : ℤ) [Cell] :
    availN (nd.filter relRow) R rd T i j = availN nd R rd T i j := by
  have h1 : ((nd.filter relRow).map (fun r => r.2.1 * indLe (vD rd r.1) T)).sum =
      (nd.map (fun r => r.2.1 * indLe (vD rd r.1) T)).sum :=
    sum_filter_zero _ _ nd (fun r _ h => by
      simp only [relRow, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at h; simp [h.1])
  have h2 : (nd.filter relRow).any (fun r => r.2.2 && decide (vD rd r.1 ≤ T)) =
      nd.any (fun r => r.2.2 && decide (vD rd r.1 ≤ T)) := by
    rw [List.any_filter]
    congr 1; funext r
    cases h : r.2.2 <;> simp [relRow, h]
  simp only [availN, h1, h2]

theorem envFilt_rel (nd : List Row) (R : ℤ) : envFilt (nd.filter relRow) R = envFilt nd R := by
  funext i j a c
  simp only [envFilt, availN_rel]

/-- The bound of one parameter set `(p, q, β)` and one `θ` (its index `τ` in `thetasF`), the parameter set
evaluated once. -/
def rootRejP (par : ℤ × ℤ × ℤ) (τ : ℕ) (R i : ℤ) (sts : List StRow) (ri0 ri1 : List (ℤ × ℤ × ℤ)) : Bool :=
  match par with
  | (p, q, β) => forceInt p (fun p => forceInt q (fun q => forceInt β (fun β =>
    forceTrips ri0 (fun ri0 => forceTrips ri1 (fun ri1 => decide (0 ≤ p) && decide (0 ≤ q) &&
      forceZ (sts.map (fun s => (s.1, s.2.1, s.2.2.1, maxOptL (s.2.2.2.1.map (linQ (p, q, β))),
          maxOptL (s.2.2.2.2.map (linQ (p, q, β)))))) (fun zr =>
      forceZ (zr.filter (fun z => decide (z.2.1 ≠ 0))) (fun zf =>
      forceZ (zr.filter (fun z => z.2.2.1 && (z.2.2.2.1.isSome || z.2.2.2.2.isSome))) (fun zo =>
      forceOpt (maxOptL (ri0.map (linQ (p, q, β)))) (fun zi0 =>
      forceOpt (maxOptL (ri1.map (linQ (p, q, β)))) (fun zi1 =>
        decide (boundF zf zo zi0 zi1 p q i ((thetasF zf zo).getD τ 0) R < 0)))))))))))

/-- The rooted cut rejects every completion of the node `nd` (`R` open vertices) with a vertex of degree `i`, with
the witness `w`: `0` for a fixed vertex without any allowed state, `1 + 64 π + τ` for a negative bound at the
parameter set `pars[π]` and the `τ`-th value of `thetasF`. -/
def rootRej (pars : List (ℤ × ℤ × ℤ)) (nd : List Row) (R i : ℤ) (w : ℕ) : Bool :=
  forceRw (nd.filter relRow) (fun ndr =>
  forceSt (ndr.map (fun r => (r.1, r.2.1, r.2.2, (stFE ndr R i r.1 0).map (tripQ i r.1 0),
      (stFE ndr R i r.1 1).map (tripQ i r.1 1)))) (fun sts =>
    match w with
    | 0 => sts.any (fun s => decide (1 ≤ s.2.1 - (if s.1 = i then 1 else 0)) && s.2.2.2.1.isEmpty && s.2.2.2.2.isEmpty)
    | w + 1 => rootRejP (pars.getD (w / 64) (0, 0, 0)) (w % 64) R i sts
        ((stFE ndr R i i 0).map (tripQ i i 0)) ((stFE ndr R i i 1).map (tripQ i i 1))))

omit [Cell] in
theorem fit_fst : ∀ (nd : List Row) (cls : List (ℤ × ℤ)), List.Forall₂ RowFit nd cls →
    nd.map Prod.fst = cls.map Prod.fst
  | [], [], _ => rfl
  | r :: nd, p :: cls, h => by
    rcases List.forall₂_cons.mp h with ⟨h1, h2⟩
    simp [h1.1, fit_fst nd cls h2]
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

omit [Cell] in
theorem exists_fit {α β : Type*} {Rl : α → β → Prop} : ∀ {l1 : List α} {l2 : List β}, List.Forall₂ Rl l1 l2 →
    ∀ a ∈ l1, ∃ b ∈ l2, Rl a b
  | [], [], _, a, ha => by simp at ha
  | x :: l1, y :: l2, h, a, ha => by
    rcases List.forall₂_cons.mp h with ⟨h1, h2⟩
    rcases List.mem_cons.mp ha with e | ha
    · exact ⟨y, by simp, e ▸ h1⟩
    · obtain ⟨b, hb, hab⟩ := exists_fit h2 a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩
  | [], _ :: _, h, _, _ => absurd h (by simp)
  | _ :: _, [], h, _, _ => absurd h (by simp)

section Root
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
  (nd : List Row) (hfit : List.Forall₂ RowFit nd cls)

/-- A second vertex of degree `d`. -/
theorem other_vertex (o : Fin Cell.N) (d : ℤ)
    (h : 1 + (if degR G o = d then 1 else 0) ≤ ∑ u, (if degR G u = d then (1 : ℤ) else 0)) :
    ∃ v, v ≠ o ∧ degR G v = d := by
  by_contra hc
  push Not at hc
  have e : ∑ u, (if degR G u = d then (1 : ℤ) else 0) = ∑ u, (if u = o then (if degR G o = d then 1 else 0) else 0) := by
    apply sum_congr rfl; intro u _
    by_cases e : u = o
    · subst e; simp
    · simp [e, hc u e]
  rw [e, sum_ite_eq'] at h
  simp at h

include hcnt in
/-- A row whose lower bound exceeds the root's own count gives a second vertex of its degree. -/
theorem other_of_row (o : Fin Cell.N) (r : Row) (p : ℤ × ℤ) (hp : p ∈ cls) (hrp : RowFit r p)
    (h : 1 + (if degR G o = r.1 then 1 else 0) ≤ p.2) : ∃ v, v ≠ o ∧ degR G v = r.1 := by
  apply other_vertex G o r.1
  rw [hrp.1, hcnt p hp]; rw [hrp.1] at h; exact h

include red blue in
/-- A real pair has a state in its own colour. -/
theorem zQ8_some (ok : StFilt) (p q β : ℤ) {o v : Fin Cell.N} (ne : o ≠ v)
    (hok : ok (degR G o) (degR G v) (ar G o v) (cRR G o v) = true) :
    (zQ8 ok p q β (degR G o) (degR G v) 0).isSome || (zQ8 ok p q β (degR G o) (degR G v) 1).isSome := by
  have hm : valQ8 p q β (degR G o) (degR G v) (ar G o v) (cRR G o v) ∈
      ((rngQ8 (degR G o) (degR G v) (ar G o v)).filter (fun c => ok (degR G o) (degR G v) (ar G o v) c)).map
        (valQ8 p q β (degR G o) (degR G v) (ar G o v)) :=
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_rngQ8 G red blue ne, hok⟩, rfl⟩
  obtain ⟨z, hz, -⟩ := maxOptL_ge _ _ hm
  have hz0 : zQ8 ok p q β (degR G o) (degR G v) (ar G o v) = some z := hz
  rcases ar_zero_or_one G o v with a | a <;> rw [a] at hz0 <;> simp [hz0]

include red blue in
theorem stF_ne (ok : StFilt) {o v : Fin Cell.N} (ne : o ≠ v)
    (hok : ok (degR G o) (degR G v) (ar G o v) (cRR G o v) = true) :
    ¬ ((stF ok (degR G o) (degR G v) 0).isEmpty = true ∧ (stF ok (degR G o) (degR G v) 1).isEmpty = true) := by
  have hm : cRR G o v ∈ stF ok (degR G o) (degR G v) (ar G o v) :=
    List.mem_filter.mpr ⟨mem_rngQ8 G red blue ne, hok⟩
  rintro ⟨h0, h1⟩
  rcases ar_zero_or_one G o v with a | a <;> rw [a] at hm
  · rw [List.isEmpty_iff] at h0; rw [h0] at hm; simp at hm
  · rw [List.isEmpty_iff] at h1; rw [h1] at hm; simp at hm

include hnd hmem hcnt red blue hfit in
/-- The rooted cut inequality with open vertices. -/
theorem boundZ_nonneg (ok : StFilt)
    (hok : ∀ o v : Fin Cell.N, o ≠ v → ok (degR G o) (degR G v) (ar G o v) (cRR G o v) = true)
    (p q β θ : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (o : Fin Cell.N)
    (hroot : ∀ r ∈ nd, r.1 = degR G o → 1 ≤ r.2.1) :
    0 ≤ boundZ (nd.map (zrow ok p q β (degR G o))) (zQ8 ok p q β (degR G o) (degR G o) 0)
      (zQ8 ok p q β (degR G o) (degR G o) 1) p q (degR G o) θ (openR nd) := by
  set i := degR G o
  have root := q8_root G red blue p q β hp hq o
  have pt : ∀ v, (if v = o then 0 else valQ8 p q β i (degR G v) (ar G o v) (cRR G o v)) ≤
      ub0Q8 ok p q β i θ (degR G v) + θ * ar G o v - (if v = o then ub0Q8 ok p q β i θ i else 0) := by
    intro v
    by_cases e : v = o
    · subst e; simp [ar_self, i]
    · simp only [e, ↓reduceIte, sub_zero]
      exact val_le_ub G red blue ok _ _ _ θ (Ne.symm e) (hok o v (Ne.symm e))
  have s := sum_le_sum (fun v (_ : v ∈ univ) => pt v)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq'] at s
  simp only [mem_univ, ↓reduceIte] at s
  have w := wfiber1 G cls hnd hmem hcnt (fun d => ub0Q8 ok p q β i θ d)
  have da : ∑ v, ar G o v = degR G o := rfl
  rw [w, da] at s
  have fs := fit_sum (fun d => ub0Q8 ok p q β i θ d) (fmZ θ (nd.map (zrow ok p q β i))) nd cls hfit (by
    intro r hr pc hpc hrp lt
    have al : r.2.2 = true := by
      by_contra h
      have := hrp.2.2.2 (by simpa using h)
      omega
    have h1 : 1 + (if degR G o = r.1 then 1 else 0) ≤ pc.2 := by
      by_cases e : degR G o = r.1
      · have := hroot r hr e.symm; simp only [e, ↓reduceIte]; omega
      · simp only [e, ↓reduceIte]; have := hrp.2.1; omega
    obtain ⟨v, hv, dv⟩ := other_of_row G cls hcnt o r pc hpc hrp h1
    have sm := zQ8_some G red blue ok p q β (Ne.symm hv) (hok o v (Ne.symm hv))
    rw [dv] at sm
    have hin : ub0Q8 ok p q β i θ r.1 ∈ ((nd.map (zrow ok p q β i)).filter
        (fun z => z.2.2.1 && (z.2.2.2.1.isSome || z.2.2.2.2.isSome))).map (fun z => ubZ θ z.2.2.2.1 z.2.2.2.2) := by
      rw [ubZ_eq]
      refine List.mem_map.mpr ⟨zrow ok p q β i r, List.mem_filter.mpr ⟨List.mem_map_of_mem hr, ?_⟩, rfl⟩
      simp only [zrow, al, Bool.true_and]
      exact sm
    obtain ⟨z, hz, hle⟩ := maxOptL_ge _ _ hin
    simp only [fmZ, hz, Option.getD_some]
    exact hle)
  rw [sum_cnt G cls hnd hmem hcnt] at fs
  have e1 : ((nd.map (zrow ok p q β i)).map (fun z => z.2.1 * ubZ θ z.2.2.2.1 z.2.2.2.2)).sum =
      (nd.map (fun r => r.2.1 * ub0Q8 ok p q β i θ r.1)).sum := by
    simp only [List.map_map]
    congr 1
  simp only [boundZ, e1, openR, ← ubZ_eq]
  simp only [constQ8] at root ⊢
  linarith

include hnd hmem hcnt red blue hfit in
/-- `rootRej` is sound at a degree `i` with a row of positive lower bound. -/
theorem rootRej_sound (pars : List (ℤ × ℤ × ℤ)) (R i : ℤ) (w : ℕ) (hR : R = openR nd) (r0 : Row) (h0 : r0 ∈ nd)
    (e0 : r0.1 = i) (l0 : 1 ≤ r0.2.1) (h : rootRej pars nd R i w = true) : False := by
  -- the root
  obtain ⟨p0, hp0, hf0⟩ := exists_fit hfit r0 h0
  obtain ⟨o, ho⟩ := exists_of_pos G cls hcnt p0 hp0 (by have := hf0.2.2.1; omega)
  rw [← hf0.1, e0] at ho
  have hfst := fit_fst nd cls hfit
  have hroot : ∀ r ∈ nd, r.1 = degR G o → 1 ≤ r.2.1 := by
    intro r hr er
    have : r = r0 := List.inj_on_of_nodup_map (hfst ▸ hnd) hr h0 (by rw [er, ho, e0])
    rw [this]; exact l0
  have hok : ∀ o v : Fin Cell.N, o ≠ v → envFilt nd R (degR G o) (degR G v) (ar G o v) (cRR G o v) = true :=
    fun o v ne => envFilt_real G cls hnd hmem hcnt red blue nd hfit R hR ne
  subst ho
  unfold rootRej at h
  have hS : ∀ j a, stFE (nd.filter relRow) R (degR G o) j a = stFE nd R (degR G o) j a := by
    intro j a; rw [stFE_eq, stFE_eq, envFilt_rel]
  rw [forceRw_eq, forceSt_eq] at h
  simp only [hS] at h
  cases w with
  | zero =>
    -- a fixed vertex without states
    simp only [List.any_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨s, ⟨r, hr, rfl⟩, ⟨hl, h0⟩, h1⟩ := h
    have hr' := (List.mem_filter.mp hr).1
    obtain ⟨pc, hpc, hrp⟩ := exists_fit hfit r hr'
    have h1' : 1 + (if degR G o = r.1 then 1 else 0) ≤ pc.2 := by
      have := hrp.2.2.1
      by_cases e : r.1 = degR G o
      · simp only [e, ↓reduceIte] at hl ⊢; omega
      · simp only [e, ↓reduceIte, Ne.symm e] at hl ⊢; omega
    obtain ⟨v, hv, dv⟩ := other_of_row G cls hcnt o r pc hpc hrp h1'
    have := stF_ne G red blue (envFilt nd R) (Ne.symm hv) (hok o v (Ne.symm hv))
    rw [dv, ← stFE_eq, ← stFE_eq] at this
    simp only [List.isEmpty_map] at h0 h1
    exact this ⟨h0, h1⟩
  | succ w =>
    dsimp only at h
    generalize pars.getD (w / 64) (0, 0, 0) = par at h
    obtain ⟨p, q, β⟩ := par
    simp only [rootRejP, forceInt_eq, forceTrips_eq, forceZ_eq, forceOpt_eq, Bool.and_eq_true,
      decide_eq_true_eq] at h
    set par : ℤ × ℤ × ℤ := (p, q, β) with hpar
    obtain ⟨⟨hp, hq⟩, hneg⟩ := h
    have hz : ((nd.filter relRow).map (fun r => (r.1, r.2.1, r.2.2,
        (stFE nd R (degR G o) r.1 0).map (tripQ (degR G o) r.1 0),
        (stFE nd R (degR G o) r.1 1).map (tripQ (degR G o) r.1 1)))).map (fun (s : StRow) => (s.1, s.2.1, s.2.2.1,
        maxOptL (s.2.2.2.1.map (linQ par)), maxOptL (s.2.2.2.2.map (linQ par)))) =
        (nd.filter relRow).map (zrow (envFilt nd R) par.1 par.2.1 par.2.2 (degR G o)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro r _
      simp only [Function.comp, zrow, zQ8_E]
    rw [hz, filter_rel _ _ (fun r h => by
        simp only [relRow, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inl (of_decide_eq_true h)),
      filter_rel _ _ (fun r h => by simp only [zrow, Bool.and_eq_true] at h; simp [relRow, h.1]),
      zQ8_E, zQ8_E, boundF_eq] at hneg
    have key := fun θ => boundZ_nonneg G cls hnd hmem hcnt red blue nd hfit (envFilt nd R) hok par.1 par.2.1 par.2.2
      θ hp hq o hroot
    simp only [← hR] at key
    exact absurd hneg (not_lt.mpr (key _))

end Root

/-! ## Steps at a node: eliminations and rejections -/

/-- Mark the rows of degree `d` closed. -/
def closeD (nd : List Row) (d : ℤ) : List Row := nd.map (fun r => if r.1 = d then (r.1, r.2.1, false) else r)

/-- One more vertex of degree `d`. -/
def bumpD (nd : List Row) (d : ℤ) : List Row := nd.map (fun r => if r.1 = d then (r.1, r.2.1 + 1, r.2.2) else r)

/-- Fix the count of degree `d` to `k`. -/
def setD (nd : List Row) (d k : ℤ) : List Row := nd.map (fun r => if r.1 = d then (r.1, k, false) else r)

/-- Run the hinted steps `1000 w + 100 · kind + d` at a node (`w` the witness of `rootRej`): kind 1 eliminates the
open degree `d` (a vertex more of degree `d` is rejected), kind 0 rejects the node at a root of degree `d`, kind 2
rejects a node with open vertices and no open degree, kind 3 rejects the node by the polynomial `qAt w` (`qRej`).
The result is `(true, _)` if the node is rejected, else the rows after the eliminations. -/
def runStepsH [QSet] (pars : List (ℤ × ℤ × ℤ)) : List Row → List ℕ → Bool × List Row
  | nd, [] => (false, nd)
  | nd, s :: ss =>
    forceRw nd (fun nd => forceInt ((s % 100 : ℕ) : ℤ) (fun d =>
      match s % 1000 / 100 with
      | 0 => (nd.any (fun r => decide (r.1 = d) && decide (1 ≤ r.2.1)) && rootRej pars nd (openR nd) d (s / 1000), nd)
      | 1 => if rootRej pars (bumpD nd d) (openR (bumpD nd d)) d (s / 1000)
          then runStepsH pars (closeD nd d) ss else runStepsH pars nd ss
      | 3 => (qRej (s / 1000) nd, nd)
      | _ => (decide (openR nd ≠ 0) && nd.all (fun r => !r.2.2), nd)))

/-- A node step: the degree budget rejection (`gRej` with `G₂`, when `N ≥ 6λ`) first, then the hinted steps. The rows
are evaluated once first. -/
def runSteps [QSet] (pars : List (ℤ × ℤ × ℤ)) (nd : List Row) (ss : List ℕ) : Bool × List Row :=
  forceRw nd (fun nd => if decide (0 ≤ muG) && gRej G2 nd then (true, nd) else runStepsH pars nd ss)

omit [Cell] in
theorem fit_map (f : Row → Row) : ∀ (nd : List Row) (cls : List (ℤ × ℤ)), List.Forall₂ RowFit nd cls →
    (∀ r ∈ nd, ∀ p ∈ cls, RowFit r p → RowFit (f r) p) → List.Forall₂ RowFit (nd.map f) cls
  | [], [], _, _ => List.Forall₂.nil
  | r :: nd, p :: cls, h, hf => by
    rcases List.forall₂_cons.mp h with ⟨h1, h2⟩
    exact List.Forall₂.cons (hf r (by simp) p (by simp) h1)
      (fit_map f nd cls h2 (fun r' hr p' hp => hf r' (List.mem_cons_of_mem _ hr) p' (List.mem_cons_of_mem _ hp)))
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)

omit [Cell] in
theorem fit_closed_sum : ∀ (nd : List Row) (cls : List (ℤ × ℤ)), List.Forall₂ RowFit nd cls →
    nd.all (fun r => !r.2.2) = true → (cls.map Prod.snd).sum = (nd.map (fun r => r.2.1)).sum
  | [], [], _, _ => rfl
  | r :: nd, p :: cls, h, ha => by
    rcases List.forall₂_cons.mp h with ⟨h1, h2⟩
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at ha
    simp only [List.map_cons, List.sum_cons, h1.2.2.2 ha.1, fit_closed_sum nd cls h2 (by simpa using ha.2)]
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)

section Steps
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include hnd hmem hcnt red blue in
/-- Eliminating an open degree whose extra vertex is rejected keeps the fit. -/
theorem elim_sound (pars : List (ℤ × ℤ × ℤ)) (nd : List Row) (hfit : List.Forall₂ RowFit nd cls) (d : ℤ)
    (w : ℕ) (h : rootRej pars (bumpD nd d) (openR (bumpD nd d)) d w = true) :
    List.Forall₂ RowFit (closeD nd d) cls := by
  have hfst := fit_fst nd cls hfit
  have hndn : (nd.map Prod.fst).Nodup := hfst ▸ hnd
  by_cases hc : ∀ r ∈ nd, ∀ p ∈ cls, RowFit r p → r.1 = d → p.2 = r.2.1
  · apply fit_map _ nd cls hfit
    intro r hr p hp hrp
    by_cases e : r.1 = d
    · simp only [e, ↓reduceIte]
      exact ⟨e ▸ hrp.1, hrp.2.1, hrp.2.2.1, fun _ => hc r hr p hp hrp e⟩
    · simp only [e, ↓reduceIte]; exact hrp
  · exfalso
    push Not at hc
    obtain ⟨r1, hr1, p1, hp1, hf1, e1, ne1⟩ := hc
    have lt1 : r1.2.1 < p1.2 := lt_of_le_of_ne hf1.2.2.1 (Ne.symm ne1)
    have hb : List.Forall₂ RowFit (bumpD nd d) cls := by
      apply fit_map _ nd cls hfit
      intro r hr p hp hrp
      by_cases e : r.1 = d
      · simp only [e, ↓reduceIte]
        have er : r = r1 := List.inj_on_of_nodup_map hndn hr hr1 (by rw [e, e1])
        have ep : p = p1 := List.inj_on_of_nodup_map hnd hp hp1 (by rw [← hrp.1, ← hf1.1, e, e1])
        subst er ep
        exact ⟨e ▸ hrp.1, by have := hrp.2.1; dsimp only; omega, by dsimp only; omega,
          fun h => absurd (hrp.2.2.2 h) ne1⟩
      · simp only [e, ↓reduceIte]; exact hrp
    have hm : (r1.1, r1.2.1 + 1, r1.2.2) ∈ bumpD nd d :=
      List.mem_map.mpr ⟨r1, hr1, by simp [e1]⟩
    exact rootRej_sound G cls hnd hmem hcnt red blue _ hb pars _ d w rfl _ hm e1 (by have := hf1.2.1; simp; omega) h

include hnd hmem hcnt red blue in
/-- The hinted steps are sound: a rejected node has no real graph, and the eliminations keep the fit. -/
theorem runStepsH_sound [QSet] (pars : List (ℤ × ℤ × ℤ)) : ∀ (nd : List Row) (ss : List ℕ),
    List.Forall₂ RowFit nd cls → (runStepsH pars nd ss).1 = false ∧
      List.Forall₂ RowFit (runStepsH pars nd ss).2 cls
  | nd, [], hfit => ⟨rfl, hfit⟩
  | nd, s :: ss, hfit => by
    simp only [runStepsH, forceRw_eq, forceInt_eq]
    split
    · -- a rejection at a root
      refine ⟨?_, hfit⟩
      simp only [Bool.and_eq_false_iff]
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      simp only [Bool.not_eq_false] at h1 h2
      obtain ⟨r0, hr0, e0⟩ := List.any_eq_true.mp h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e0
      exact rootRej_sound G cls hnd hmem hcnt red blue nd hfit pars _ _ _ rfl r0 hr0 e0.1 e0.2 h2
    · split
      · rename_i hh
        exact runStepsH_sound pars _ ss (elim_sound G cls hnd hmem hcnt red blue pars nd hfit _ _ hh)
      · exact runStepsH_sound pars nd ss hfit
    · exact ⟨qRej_sound G cls hnd hmem hcnt red blue _ nd hfit, hfit⟩
    · refine ⟨?_, hfit⟩
      simp only [Bool.and_eq_false_iff]
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      simp only [Bool.not_eq_false, decide_eq_true_eq] at h1 h2
      have := fit_closed_sum nd cls hfit h2
      rw [sum_cnt G cls hnd hmem hcnt] at this
      exact h1 (by simp [openR, ← this])

include hnd hmem hcnt red blue in
/-- The node steps are sound: the budget rejection never rejects a real class list, then `runStepsH_sound`. -/
theorem runSteps_sound [QSet] (pars : List (ℤ × ℤ × ℤ)) (nd : List Row) (ss : List ℕ)
    (hfit : List.Forall₂ RowFit nd cls) : (runSteps pars nd ss).1 = false ∧
      List.Forall₂ RowFit (runSteps pars nd ss).2 cls := by
  unfold runSteps
  rw [forceRw_eq]
  by_cases hg : (decide (0 ≤ muG) && gRej G2 nd) = true
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    have hb : (cls.map fun p => p.2 * G2 p.1).sum ≤ 0 := by
      rw [← wfiber1 G cls hnd hmem hcnt G2]
      exact G2_budget G red blue hg.1
    have := gRej_sound G2 nd cls hfit (sum_cnt G cls hnd hmem hcnt) hb
    rw [hg.2] at this
    exact Bool.false_ne_true this.symm
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    exact runStepsH_sound G cls hnd hmem hcnt red blue pars nd ss hfit

end Steps

end LeapsInBounds.Proofs.BookRamseyGen
