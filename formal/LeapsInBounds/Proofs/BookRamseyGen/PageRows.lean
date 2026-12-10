module

public import LeapsInBounds.Proofs.BookRamseyGen.SumRows

/-!
# R(B_m, B_n) <= N, generic cell: pruning pair states by two common neighbours

Work in one colour (a view: the red graph, or the blue graph with degrees `N - 1 - d`). Let `uv` be an edge of the view
and `x ≠ y` two common neighbours of `u, v`; put `Z = V \ (N(u) ∪ N(v))`, `|Z| = N - d_u - d_v + c_uv`. Then
`c_xy ≥ 2 + d_x + d_y - c_xu - c_xv - c_yu - c_yv + 2 A_xy - |Z|` (`two_page`): `u, v` are common neighbours of
`x, y` outside `Z` (for any two common neighbours `x, y`), and `|N(x) ∩ Z| ≥ d_x - c_xu - c_xv + A_xy` since `y ∈ N(x) ∩ N(u) ∩ N(v)` when `x ~ y`.
Each of `c_xu, c_xv, c_yu, c_yv` is at least `1 + A_xy` and at most the largest such codegree among the allowed states
of its degree pair, and `c_xy ≥ 2`. A state `(1, c_uv ≥ 2)` of the view is removed when no classes `p, q` for `x, y`
(available after removing `u, v`), no `A_xy` and no allowed state of `(p, q)` satisfy this (`pageOK`).

A certificate is a list of removals, each justified by a failing Hall inequality (`FirstRows`) or by `pageOK` against
the removals before it (`chainR`); every real pair state survives all of them (`chain_real`), so the summed rooted
inequality (`SumRows`) and the rooted cut inequality (`CutRows`) may use the remaining states (`pageCheck`,
`noHist_of_page`).

The two-common-neighbour lemma is due to ChatGPT (GPT-6.2); formalised and checked here.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

section Generic
variable {V : Type*} [Fintype V] [DecidableEq V] (X : V → V → ℤ)

omit [DecidableEq V] in
theorem cX_comm (a b : V) : cX X a b = cX X b a := by
  simp only [cX]; apply sum_congr rfl; intro w _; ring

/-- Two terms of a codegree. -/
theorem cX_ge2 (h01 : ∀ x y, X x y = 0 ∨ X x y = 1) {a b w1 w2 : V} (hw : w1 ≠ w2) :
    X a w1 * X b w1 + X a w2 * X b w2 ≤ cX X a b := by
  have nn : ∀ w, 0 ≤ X a w * X b w := by
    intro w; rcases h01 a w with h | h <;> rcases h01 b w with k | k <;> rw [h, k] <;> norm_num
  have s := sum_le_sum_of_subset_of_nonneg (subset_univ ({w1, w2} : Finset V)) (fun w _ _ => nn w)
  rw [sum_pair hw] at s
  exact s

omit [DecidableEq V] in
/-- A codegree at least two gives two distinct common neighbours. -/
theorem two_common (h01 : ∀ x y, X x y = 0 ∨ X x y = 1) {u v : V} (hc : 2 ≤ cX X u v) :
    ∃ x y, x ≠ y ∧ X u x = 1 ∧ X v x = 1 ∧ X u y = 1 ∧ X v y = 1 := by
  set S := univ.filter (fun w => X u w = 1 ∧ X v w = 1)
  have e : cX X u v = (S.card : ℤ) := by
    simp only [cX, S, card_filter, Nat.cast_sum]
    apply sum_congr rfl; intro w _
    rcases h01 u w with h | h <;> rcases h01 v w with k | k <;> simp [h, k]
  rw [e] at hc
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (by exact_mod_cast hc)
  simp only [S, mem_filter, mem_univ, true_and] at hx hy
  exact ⟨x, y, ne, hx.1, hx.2, hy.1, hy.2⟩

/-- The two-common-neighbour inequality. -/
theorem two_page (hsym : ∀ x y, X x y = X y x) (h01 : ∀ x y, X x y = 0 ∨ X x y = 1) (hdiag : ∀ x, X x x = 0)
    {u v x y : V} (huv : X u v = 1) (hux : X u x = 1) (hvx : X v x = 1) (huy : X u y = 1) (hvy : X v y = 1) :
    2 + dX X x + dX X y - cX X x u - cX X x v - cX X y u - cX X y v + 2 * X x y -
      ((Fintype.card V : ℤ) - dX X u - dX X v + cX X u v) ≤ cX X x y := by
  have ne : u ≠ v := by rintro rfl; rw [hdiag] at huv; omega
  have hvu : X v u = 1 := by rw [hsym]; exact huv
  -- the indicator of `Z`
  have pt : ∀ w, X x w * (1 - X u w) * (1 - X v w) + X y w * (1 - X u w) * (1 - X v w) -
      (1 - X u w) * (1 - X v w) + ((if w = u then 1 else 0) + (if w = v then 1 else 0)) ≤ X x w * X y w := by
    intro w
    by_cases e1 : w = u
    · subst e1
      have h1 : X x w = 1 := by rw [hsym]; exact hux
      have h2 : X y w = 1 := by rw [hsym]; exact huy
      simp only [hvu, hdiag, h1, h2, ne, ↓reduceIte]; norm_num
    by_cases e2 : w = v
    · subst e2
      have h1 : X x w = 1 := by rw [hsym]; exact hvx
      have h2 : X y w = 1 := by rw [hsym]; exact hvy
      simp only [huv, hdiag, h1, h2, e1, ↓reduceIte]; norm_num
    simp only [e1, e2, ↓reduceIte, add_zero]
    rcases h01 x w with a | a <;> rcases h01 y w with b | b <;> rcases h01 u w with c | c <;>
      rcases h01 v w with d | d <;> rw [a, b, c, d] <;> norm_num
  have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at s
  -- the sums
  have hZ : ∑ w, (1 - X u w) * (1 - X v w) = (Fintype.card V : ℤ) - dX X u - dX X v + cX X u v := by
    have e : ∀ w, (1 - X u w) * (1 - X v w) = 1 - X u w - X v w + X u w * X v w := fun w => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, dX, cX]
  have tri : ∀ a b, X a y = 1 → X b y = 1 →
      X x y ≤ ∑ w, X x w * X a w * X b w := by
    intro a b ha hb
    have nn : ∀ w, 0 ≤ X x w * X a w * X b w := by
      intro w; rcases h01 x w with h | h <;> rcases h01 a w with k | k <;> rcases h01 b w with l | l <;>
        rw [h, k, l] <;> norm_num
    have := single_le_sum (fun w _ => nn w) (mem_univ y)
    rw [ha, hb, mul_one, mul_one] at this
    exact this
  have hX : ∀ z, ∑ w, X z w * (1 - X u w) * (1 - X v w) =
      dX X z - cX X z u - cX X z v + ∑ w, X z w * X u w * X v w := by
    intro z
    have e : ∀ w, X z w * (1 - X u w) * (1 - X v w) =
        X z w - X z w * X u w - X z w * X v w + X z w * X u w * X v w := fun w => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, dX, cX]
  have tx := tri u v huy hvy
  have ty : X x y ≤ ∑ w, X y w * X u w * X v w := by
    have nn : ∀ w, 0 ≤ X y w * X u w * X v w := by
      intro w; rcases h01 y w with h | h <;> rcases h01 u w with k | k <;> rcases h01 v w with l | l <;>
        rw [h, k, l] <;> norm_num
    have hs := single_le_sum (fun w _ => nn w) (mem_univ x)
    rw [hux, hvx, mul_one, mul_one, hsym y x] at hs
    exact hs
  rw [hX x, hX y, hZ] at s
  have hc : cX X x y = ∑ w, X x w * X y w := rfl
  rw [hc]
  linarith

end Generic

variable [Cell]
set_option linter.concreteInstances false

/-! ## Views -/

/-- The colour bit, codegree and degree of a state in the red (`true`) or blue (`false`) view. -/
def vA (red : Bool) (_i _j a _c : ℤ) : ℤ := bif red then a else 1 - a
def vC (red : Bool) (i j a c : ℤ) : ℤ := bif red then c else NV - 2 - i - j + 2 * a + c
def vD (red : Bool) (d : ℤ) : ℤ := bif red then d else NV - 1 - d

/-- The largest view codegree over the allowed view edges of `(k, r)` with codegree at least `need`. -/
def MvS (ok : StFilt) (red : Bool) (k r need : ℤ) : Option ℤ :=
  maxOptL (((statesS ok k r).filter (fun s => decide (vA red k r s.1 s.2 = 1) &&
    decide (need ≤ vC red k r s.1 s.2))).map (fun s => vC red k r s.1 s.2))

/-- Some allowed state of `(p, q)` meets the bound for `A_xy`. -/
def witS (ok : StFilt) (red : Bool) (i j Z p q Axy : ℤ) : Bool :=
  match MvS ok red i p (1 + Axy), MvS ok red j p (1 + Axy), MvS ok red i q (1 + Axy), MvS ok red j q (1 + Axy) with
  | some m1, some m2, some m3, some m4 =>
    (statesS ok p q).any (fun s => decide (vA red p q s.1 s.2 = Axy) &&
      decide (2 + vD red p + vD red q - m1 - m2 - m3 - m4 + 2 * Axy - Z ≤ vC red p q s.1 s.2) &&
      decide (2 ≤ vC red p q s.1 s.2))
  | _, _, _, _ => false

/-- The state `(a, c)` of `(i, j)` passes the two-page test in a view. -/
def pageOK (ok : StFilt) (red : Bool) (cls : List (ℤ × ℤ)) (i j a c : ℤ) : Bool :=
  !(decide (vA red i j a c = 1) && decide (2 ≤ vC red i j a c)) ||
  cls.any (fun pr => cls.any (fun qr =>
    decide (1 ≤ pr.2 - (if i = pr.1 then 1 else 0) - (if j = pr.1 then 1 else 0)) &&
    decide (1 ≤ qr.2 - (if i = qr.1 then 1 else 0) - (if j = qr.1 then 1 else 0)) &&
    (decide (pr.1 ≠ qr.1) || decide (2 ≤ pr.2 - (if i = pr.1 then 1 else 0) - (if j = pr.1 then 1 else 0))) &&
    ([0, 1] : List ℤ).any (fun Axy =>
      witS ok red i j (NV - vD red i - vD red j + vC red i j a c) pr.1 qr.1 Axy)))

/-- The reason of a removal. -/
inductive Why where
  | hall (s : ℕ)
  | page (red : Bool)

/-- A removed state `(a, c)` of the ordered degree pair `(i, j)` (and of `(j, i)`). -/
structure Rem where
  i : ℤ
  j : ℤ
  a : ℤ
  c : ℤ
  why : Why

/-- The states not removed. -/
def allowR (rs : List Rem) : StFilt := fun i j a c =>
  rs.all (fun r => !(decide (r.i = i ∧ r.j = j ∧ r.a = a ∧ r.c = c) || decide (r.i = j ∧ r.j = i ∧ r.a = a ∧ r.c = c)))

/-- One removal, justified against the removals before it. -/
def stepR (cls : List (ℤ × ℤ)) (pre : List Rem) (r : Rem) : Bool :=
  match r.why with
  | .hall s => hallFail cls r.i r.j r.a r.c s
  | .page red => !pageOK (allowR pre) red cls r.i r.j r.a r.c

/-- A list of removals, each justified against the ones before it. -/
def chainR (cls : List (ℤ × ℤ)) : List Rem → List Rem → Bool
  | _, [] => true
  | pre, r :: t => stepR cls pre r && chainR cls (pre ++ [r]) t

/-- The check: verified removals, then the summed rooted inequality (for a nonempty list of multipliers) or the
rooted cut inequality on the remaining states. -/
def pageCheck (cls : List (ℤ × ℤ)) (ms : List (ℤ × Mul7)) (pars : List (ℤ × ℤ × ℤ)) (rs : List Rem) : Bool :=
  chainR cls [] rs && ((!ms.isEmpty && sumCheckF (allowR rs) cls ms) || cutCheck (allowR rs) pars cls)

/-! ## Removals computed by the checker -/

/-- The first failing Hall inequality of a state, if any. -/
def hallWit (cls : List (ℤ × ℤ)) (i j a c : ℤ) : Option ℕ :=
  (List.range 16).find? (fun s => hallFail cls i j a c s)

/-- All states of all ordered class pairs, colour by colour. -/
def allStates (cls : List (ℤ × ℤ)) : List (ℤ × ℤ × ℤ × ℤ) :=
  cls.flatMap (fun pi => cls.flatMap (fun pj => ([0, 1] : List ℤ).flatMap (fun a =>
    (rngQ8 pi.1 pj.1 a).map (fun c => (pi.1, pj.1, a, c)))))

/-- The Hall removals. -/
def hallRems (cls : List (ℤ × ℤ)) : List Rem :=
  (allStates cls).filterMap (fun st => (hallWit cls st.1 st.2.1 st.2.2.1 st.2.2.2).map
    (fun s => ⟨st.1, st.2.1, st.2.2.1, st.2.2.2, .hall s⟩))

/-- One round of two-page removals against the removals so far. -/
def pageRound (cls : List (ℤ × ℤ)) (pre : List Rem) : List Rem :=
  (allStates cls).flatMap (fun st =>
    if allowR pre st.1 st.2.1 st.2.2.1 st.2.2.2 then
      if !pageOK (allowR pre) true cls st.1 st.2.1 st.2.2.1 st.2.2.2 then [⟨st.1, st.2.1, st.2.2.1, st.2.2.2, .page true⟩]
      else if !pageOK (allowR pre) false cls st.1 st.2.1 st.2.2.1 st.2.2.2 then
        [⟨st.1, st.2.1, st.2.2.1, st.2.2.2, .page false⟩]
      else []
    else [])

/-- Evaluates a list of removals once. -/
def forceRems {α : Type} : List Rem → (List Rem → α) → α
  | [], k => k []
  | r :: t, k => forceInt r.i (fun i => forceInt r.j (fun j => forceInt r.a (fun a => forceInt r.c (fun c =>
      match r.why with
      | .hall s => forceNat s (fun s' => forceRems t (fun t' => k (⟨i, j, a, c, .hall s'⟩ :: t')))
      | .page b => forceRems t (fun t' => k (⟨i, j, a, c, .page b⟩ :: t'))))))

omit [Cell] in
theorem forceRems_eq {α : Type} : ∀ (l : List Rem) (k : List Rem → α), forceRems l k = k l
  | [], _ => rfl
  | ⟨i, j, a, c, w⟩ :: t, k => by
    cases w <;> simp only [forceRems, forceInt_eq, forceNat_eq, forceRems_eq t]

/-- Rounds of two-page removals until none is new (at most `fuel` rounds). -/
def pageRounds (cls : List (ℤ × ℤ)) : ℕ → List Rem → List Rem
  | 0, rs => rs
  | f + 1, rs => forceRems (pageRound cls rs) (fun nw => match nw with
    | [] => rs
    | _ => forceRems (rs ++ nw) (pageRounds cls f))

/-- The removals computed by the checker: optionally the Hall removals, then two-page rounds. -/
def autoRems (cls : List (ℤ × ℤ)) (hall : Bool) (fuel : ℕ) : List Rem :=
  forceRems (if hall then hallRems cls else []) (pageRounds cls fuel)

/-- The data-free check: the computed removals are verified, then the rooted cut inequality on the remaining states. -/
def autoCut (cls : List (ℤ × ℤ)) (pars : List (ℤ × ℤ × ℤ)) (hall : Bool) (fuel : ℕ) : Bool :=
  forceRems (autoRems cls hall fuel) (fun rs => chainR cls [] rs && cutCheck (allowR rs) pars cls)

/-! ## Soundness -/

section Sound7
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

/-- The adjacency of a view. -/
def viewX (red : Bool) : Fin Cell.N → Fin Cell.N → ℤ := bif red then ar G else ab G

theorem view01 (red : Bool) : ∀ x y, viewX G red x y = 0 ∨ viewX G red x y = 1 := by
  cases red
  · exact ab01 G
  · exact ar_zero_or_one G

theorem viewSym (red : Bool) : ∀ x y, viewX G red x y = viewX G red y x := by
  cases red
  · exact fun x y => ab_symm G x y
  · exact fun x y => ar_symm G x y

theorem viewDiag (red : Bool) : ∀ x, viewX G red x x = 0 := by
  cases red
  · exact ab_self G
  · exact ar_self G

theorem view_d (red : Bool) (o : Fin Cell.N) : dX (viewX G red) o = vD red (degR G o) := by
  cases red
  · show ∑ w, ab G o w = _
    rw [sum_ab, cardNVc]; rfl
  · rfl

theorem view_ac (red : Bool) {o w : Fin Cell.N} (ne : o ≠ w) :
    viewX G red o w = vA red (degR G o) (degR G w) (ar G o w) (cRR G o w) ∧
    cX (viewX G red) o w = vC red (degR G o) (degR G w) (ar G o w) (cRR G o w) := by
  cases red
  · refine ⟨ab_of_ne G ne, ?_⟩
    show cBB G o w = NV - 2 - degR G o - degR G w + 2 * ar G o w + cRR G o w
    by_cases adj : G.Adj o w
    · have a1 : ar G o w = 1 := by simp [ar, adj]
      have := (counts_red G ne adj).2.1
      rw [cardNVc] at this; rw [a1]; linarith
    · have a0 : ar G o w = 0 := by simp [ar, adj]
      have := (counts_blue G ne adj).2.1
      rw [cardNVc] at this; rw [a0]; linarith
  · exact ⟨rfl, rfl⟩

variable (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include hcnt in
/-- Three distinct vertices bound the class count from below. -/
theorem cnt3 (pr : ℤ × ℤ) (hp : pr ∈ cls) {u v x : Fin Cell.N} (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x) :
    (if degR G u = pr.1 then 1 else 0) + (if degR G v = pr.1 then 1 else 0) + (if degR G x = pr.1 then 1 else 0) ≤
      pr.2 := by
  rw [← hcnt pr hp]
  have s := sum_le_sum_of_subset_of_nonneg (subset_univ ({u, v, x} : Finset (Fin Cell.N)))
    (f := fun w => if degR G w = pr.1 then (1 : ℤ) else 0) (fun w _ _ => by split_ifs <;> norm_num)
  rw [sum_insert (by simp [huv, hux]), sum_insert (by simp [hvx]), sum_singleton] at s
  linarith

include hcnt in
theorem cnt4 (pr : ℤ × ℤ) (hp : pr ∈ cls) {u v x y : Fin Cell.N} (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    (if degR G u = pr.1 then 1 else 0) + (if degR G v = pr.1 then 1 else 0) + (if degR G x = pr.1 then 1 else 0) +
      (if degR G y = pr.1 then 1 else 0) ≤ pr.2 := by
  rw [← hcnt pr hp]
  have s := sum_le_sum_of_subset_of_nonneg (subset_univ ({u, v, x, y} : Finset (Fin Cell.N)))
    (f := fun w => if degR G w = pr.1 then (1 : ℤ) else 0) (fun w _ _ => by split_ifs <;> norm_num)
  rw [sum_insert (by simp [huv, hux, huy]), sum_insert (by simp [hvx, hvy]), sum_insert (by simp [hxy]),
    sum_singleton] at s
  linarith

include hmem hcnt red blue in
/-- Every real pair state passes the two-page test against a filter that every real state passes. -/
theorem page_real (ok : StFilt)
    (hok : ∀ o v : Fin Cell.N, o ≠ v → ok (degR G o) (degR G v) (ar G o v) (cRR G o v) = true)
    (rd : Bool) {u v : Fin Cell.N} (ne : u ≠ v) :
    pageOK ok rd cls (degR G u) (degR G v) (ar G u v) (cRR G u v) = true := by
  have h01 := view01 G rd
  have hsym := viewSym G rd
  have hdiag := viewDiag G rd
  have hd := view_d G rd
  have hac := @view_ac _ G _ rd
  generalize viewX G rd = X at h01 hsym hdiag hd hac
  unfold pageOK
  by_cases hE : vA rd (degR G u) (degR G v) (ar G u v) (cRR G u v) = 1 ∧
      2 ≤ vC rd (degR G u) (degR G v) (ar G u v) (cRR G u v)
  swap
  · have hf : ∀ (A B : Prop) [Decidable A] [Decidable B], ¬ (A ∧ B) →
        (!(decide A && decide B) || cls.any (fun _ => false)) = true := by
      intro A B _ _ h
      by_cases hA : A
      · have hB : ¬ B := fun hB => h ⟨hA, hB⟩
        simp [hA, hB]
      · simp [hA]
    simp only [Bool.or_eq_true]
    left
    have := hf _ _ hE
    simpa using this
  obtain ⟨hA, hC⟩ := hE
  rw [← (hac ne).1] at hA
  rw [← (hac ne).2] at hC
  obtain ⟨x, y, hxy, hux, hvx, huy, hvy⟩ := two_common X h01 hC
  have nd : ∀ {a b : Fin Cell.N}, X a b = 1 → a ≠ b := by
    intro a b h e; subst e; rw [hdiag] at h; omega
  have ux := nd hux; have vx := nd hvx; have uy := nd huy; have vy := nd hvy
  have hxu : X x u = 1 := by rw [hsym]; exact hux
  have hxv : X x v = 1 := by rw [hsym]; exact hvx
  have hyu : X y u = 1 := by rw [hsym]; exact huy
  have hyv : X y v = 1 := by rw [hsym]; exact hvy
  have hvu : X v u = 1 := by rw [hsym]; exact hA
  -- the classes of `x` and `y`
  obtain ⟨px, hpx, epx⟩ := List.mem_map.mp (hmem x)
  obtain ⟨py, hpy, epy⟩ := List.mem_map.mp (hmem y)
  -- the four codegrees
  have g1 : 1 + X x y ≤ cX X u x := by
    have := cX_ge2 X h01 (a := u) (b := x) vy; rw [hA, hxv, huy] at this; linarith
  have g2 : 1 + X x y ≤ cX X v x := by
    have := cX_ge2 X h01 (a := v) (b := x) uy; rw [hvu, hxu, hvy] at this; linarith
  have g3 : 1 + X x y ≤ cX X u y := by
    have := cX_ge2 X h01 (a := u) (b := y) vx
    rw [hA, hyv, hux, hsym y x] at this; linarith
  have g4 : 1 + X x y ≤ cX X v y := by
    have := cX_ge2 X h01 (a := v) (b := y) ux
    rw [hvu, hyu, hvx, hsym y x] at this; linarith
  have mv : ∀ {o w : Fin Cell.N}, o ≠ w → X o w = 1 → 1 + X x y ≤ cX X o w →
      ∃ m, MvS ok rd (degR G o) (degR G w) (1 + X x y) = some m ∧ cX X o w ≤ m := by
    intro o w e h1 h2
    have hm := mem_statesS G red blue ok hok e
    have hf : (ar G o w, cRR G o w) ∈ (statesS ok (degR G o) (degR G w)).filter
        (fun s => decide (vA rd (degR G o) (degR G w) s.1 s.2 = 1) &&
          decide (1 + X x y ≤ vC rd (degR G o) (degR G w) s.1 s.2)) := by
      rw [List.mem_filter]
      refine ⟨hm, ?_⟩
      dsimp only
      rw [← (hac e).1, ← (hac e).2]
      simp [h1, h2]
    obtain ⟨m, hm1, hm2⟩ := maxOptL_ge _ _
      (List.mem_map_of_mem (f := fun s => vC rd (degR G o) (degR G w) s.1 s.2) hf)
    refine ⟨m, hm1, ?_⟩
    rw [(hac e).2]; exact hm2
  obtain ⟨m1, hm1, l1⟩ := mv ux hux g1
  obtain ⟨m2, hm2, l2⟩ := mv vx hvx g2
  obtain ⟨m3, hm3, l3⟩ := mv uy huy g3
  obtain ⟨m4, hm4, l4⟩ := mv vy hvy g4
  have tp := two_page X hsym h01 hdiag hA hux hvx huy hvy
  rw [cardNVc, hd u, hd v, hd x, hd y, (hac ne).2, cX_comm X x u, cX_comm X x v,
    cX_comm X y u, cX_comm X y v] at tp
  have two : 2 ≤ cX X x y := by
    have := cX_ge2 X h01 (a := x) (b := y) ne; rw [hxu, hyu, hxv, hyv] at this; linarith
  -- the witness
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  right
  refine ⟨px, hpx, py, hpy, ⟨⟨⟨?_, ?_⟩, ?_⟩, X x y, ?_, ?_⟩⟩
  · have := cnt3 G cls hcnt px hpx ne ux vx
    rw [← epx] at this
    split_ifs at this ⊢ <;> omega
  · have := cnt3 G cls hcnt py hpy ne uy vy
    rw [← epy] at this
    split_ifs at this ⊢ <;> omega
  · by_cases e : px.1 = py.1
    · right
      have := cnt4 G cls hcnt px hpx ne ux uy vx vy hxy
      have ey : degR G y = px.1 := by rw [e, epy]
      rw [← epx, ey] at this
      split_ifs at this ⊢ <;> omega
    · left; exact e
  · rcases h01 x y with h | h <;> simp [h]
  · simp only [witS]
    rw [epx, epy, hm1, hm2, hm3, hm4]
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨(ar G x y, cRR G x y), mem_statesS G red blue ok hok hxy, ⟨?_, ?_⟩, ?_⟩
    · dsimp only; rw [← (hac hxy).1]
    · dsimp only; rw [← (hac hxy).2]; linarith
    · dsimp only; rw [← (hac hxy).2]; exact two

omit [Cell] in
theorem allowR_snoc (pre : List Rem) (r : Rem) (i j a c : ℤ) :
    allowR (pre ++ [r]) i j a c = (allowR pre i j a c &&
      !(decide (r.i = i ∧ r.j = j ∧ r.a = a ∧ r.c = c) || decide (r.i = j ∧ r.j = i ∧ r.a = a ∧ r.c = c))) := by
  simp only [allowR, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

include hnd hmem hcnt red blue in
/-- A justified removal never removes a real state. -/
theorem step_noreal (pre : List Rem) (r : Rem) (hs : stepR cls pre r = true)
    (hpre : ∀ o v : Fin Cell.N, o ≠ v → allowR pre (degR G o) (degR G v) (ar G o v) (cRR G o v) = true)
    {u v : Fin Cell.N} (ne : u ≠ v) :
    ¬ (r.i = degR G u ∧ r.j = degR G v ∧ r.a = ar G u v ∧ r.c = cRR G u v) := by
  rintro ⟨e1, e2, e3, e4⟩
  unfold stepR at hs
  cases hw : r.why with
  | hall s =>
    rw [hw] at hs
    simp only at hs
    rw [e1, e2, e3, e4, hallFail_real G cls hnd hmem hcnt red blue ne] at hs
    exact Bool.false_ne_true hs
  | page rd =>
    rw [hw] at hs
    simp only [Bool.not_eq_true'] at hs
    rw [e1, e2, e3, e4, page_real G cls hmem hcnt red blue (allowR pre) hpre rd ne] at hs
    exact absurd hs (by decide)

include hnd hmem hcnt red blue in
/-- Every real pair state survives a justified list of removals. -/
theorem chain_real : ∀ (pre rs : List Rem), chainR cls pre rs = true →
    (∀ o v : Fin Cell.N, o ≠ v → allowR pre (degR G o) (degR G v) (ar G o v) (cRR G o v) = true) →
    ∀ o v : Fin Cell.N, o ≠ v → allowR (pre ++ rs) (degR G o) (degR G v) (ar G o v) (cRR G o v) = true
  | pre, [], _, hpre => by simpa using hpre
  | pre, r :: t, h, hpre => by
    simp only [chainR, Bool.and_eq_true] at h
    have h2 : ∀ o v : Fin Cell.N, o ≠ v →
        allowR (pre ++ [r]) (degR G o) (degR G v) (ar G o v) (cRR G o v) = true := by
      intro o v ne
      rw [allowR_snoc, hpre o v ne]
      have n1 := step_noreal G cls hnd hmem hcnt red blue pre r h.1 hpre ne
      have n2 := step_noreal G cls hnd hmem hcnt red blue pre r h.1 hpre (Ne.symm ne)
      rw [ar_symm G v o, cRR_comm G v o] at n2
      simp only [Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
        decide_eq_false_iff_not]
      exact ⟨n1, n2⟩
    have := chain_real (pre ++ [r]) t h.2 h2
    simpa using this

end Sound7

/-- A histogram over `vals` whose classes pass `pageCheck` does not occur. -/
theorem noHist_of_page (vals hv : List ℕ) (ms : List (ℤ × Mul7)) (pars : List (ℤ × ℤ × ℤ)) (rs : List Rem)
    (hnd : ((clsOf vals hv).map Prod.fst).Nodup) (h : pageCheck (clsOf vals hv) ms pars rs = true) :
    NoHist vals hv := by
  simp only [pageCheck, Bool.and_eq_true, Bool.or_eq_true] at h
  intro G _ red blue hdeg hcount
  obtain ⟨hmem, hcnt⟩ := clsOf_mem vals hv G hdeg hcount
  have hok := chain_real G (clsOf vals hv) hnd hmem hcnt red blue [] rs h.1 (fun _ _ _ => by simp [allowR])
  simp only [List.nil_append] at hok
  rcases h.2 with h2 | h2
  · exact sumCheckF_sound G (clsOf vals hv) hnd hmem hcnt red blue (allowR rs) hok ms h2.2
  · exact cutCheck_sound G (clsOf vals hv) hnd hmem hcnt red blue (allowR rs) hok pars h2

/-- A histogram over `vals` whose classes pass `autoCut` does not occur. -/
theorem noHist_of_autoCut (vals hv : List ℕ) (pars : List (ℤ × ℤ × ℤ)) (hall : Bool) (fuel : ℕ)
    (hnd : ((clsOf vals hv).map Prod.fst).Nodup) (h : autoCut (clsOf vals hv) pars hall fuel = true) :
    NoHist vals hv := by
  simp only [autoCut, forceRems_eq, Bool.and_eq_true] at h
  intro G _ red blue hdeg hcount
  obtain ⟨hmem, hcnt⟩ := clsOf_mem vals hv G hdeg hcount
  have hok := chain_real G (clsOf vals hv) hnd hmem hcnt red blue [] _ h.1 (fun _ _ _ => by simp [allowR])
  simp only [List.nil_append] at hok
  exact cutCheck_sound G (clsOf vals hv) hnd hmem hcnt red blue _ hok pars h.2

end LeapsInBounds.Proofs.BookRamseyGen
