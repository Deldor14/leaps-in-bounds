module

public import LeapsInBounds.Proofs.BookRamseyGen.CutRows

/-!
# R(B_m, B_n) <= N, generic cell: pruning the pair states by a third vertex

For a pair `u ≠ v` with degrees `i, j`, red bit `a` and red codegree `c`, the other `N - 2` vertices fall into four
cells by their red adjacency `(x, y)` to `(u, v)`, cell `q = x + 2y`, of sizes
`C = (N - 2 - i - j + 2a + c, i - a - c, j - a - c, c)` (`cell_sum`). A third vertex `w` of degree `g` in cell `q` has
`z_r` red neighbours in cell `r` (`0 ≤ z_r ≤ C_r - [r = q]`) with `c_uw = a y + z_1 + z_3`, `c_vw = a x + z_2 + z_3` and
`g = x + y + ∑ z_r`; eliminating the `z_r` gives (E) (`elimOK`), and the codegrees `c_uw`, `c_vw` lie in their plain
ranges. So `w` can only lie in the cells `cellOK` allows for its degree. For every set `s` of cells the vertices whose
allowed cells all lie in `s` fit into the cells of `s` (Hall). `stateOK` checks the 16 inequalities; every real pair
state passes it (`stateOK_real`).

The pair-state pruning (L1-L3) is due to ChatGPT (GPT-6.2); formalised and checked here.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-- The size of cell `q` (`x = q % 2`, `y = q / 2`). -/
def capAt (i j a c : ℤ) (q : ℕ) : ℤ :=
  if q = 0 then NV - 2 - i - j + 2 * a + c else if q = 1 then i - a - c else if q = 2 then j - a - c else c

/-- The elimination (E) of `z_0, z_1, z_2` with `z_3` the free variable. -/
def elimOK (C0 C1 C2 C3 U V t : ℤ) : Bool :=
  decide (max (max 0 (U - C1)) (max (V - C2) (U + V - t)) ≤ min (min C3 U) (min V (C0 + U + V - t)))

/-- A vertex of degree `g` can lie in cell `q`. -/
def cellOK (i j a c g : ℤ) (q : ℕ) : Bool :=
  decide (1 ≤ capAt i j a c q) &&
    (rngQ8 i g ((q % 2 : ℕ) : ℤ)).any (fun cu => (rngQ8 j g ((q / 2 : ℕ) : ℤ)).any (fun cv =>
      elimOK (capAt i j a c 0 - (if q = 0 then 1 else 0)) (capAt i j a c 1 - (if q = 1 then 1 else 0))
        (capAt i j a c 2 - (if q = 2 then 1 else 0)) (capAt i j a c 3 - (if q = 3 then 1 else 0))
        (cu - a * ((q / 2 : ℕ) : ℤ)) (cv - a * ((q % 2 : ℕ) : ℤ)) (g - ((q % 2 : ℕ) : ℤ) - ((q / 2 : ℕ) : ℤ))))

/-- Bit `q` of the cell set `s`. -/
def bitS (s q : ℕ) : Bool := (s / 2 ^ q) % 2 == 1

/-- The Hall inequalities for the pair state `(a, c)` of degrees `(i, j)` (specification). -/
def stateOKs (cls : List (ℤ × ℤ)) (i j a c : ℤ) : Bool :=
  (List.range 16).all (fun s => decide (
    (cls.map (fun pr => if (List.range 4).all (fun q => !cellOK i j a c pr.1 q || bitS s q)
      then pr.2 - (if i = pr.1 then 1 else 0) - (if j = pr.1 then 1 else 0) else 0)).sum ≤
    ((List.range 4).map (fun q => if bitS s q then capAt i j a c q else 0)).sum))

omit [Cell] in
theorem lsum_sub3 {β : Type*} (l : List β) (f g h : β → ℤ) :
    (l.map (fun x => f x - g x - h x)).sum = (l.map f).sum - (l.map g).sum - (l.map h).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

section Sound
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

/-- The cell indicator of `t` for the pair `(u, v)`. -/
def cellI (u v : Fin Cell.N) (q : ℕ) (t : Fin Cell.N) : ℤ :=
  (if q % 2 = 1 then ar G u t else ab G u t) * (if q / 2 = 1 then ar G v t else ab G v t)

theorem abar (u t : Fin Cell.N) (h : t ≠ u) : ar G u t + ab G u t = 1 := by
  rw [ab_of_ne G (Ne.symm h)]; ring

/-- The cells partition the vertices other than `u, v`. -/
theorem cell_part {u v : Fin Cell.N} (t : Fin Cell.N) :
    cellI G u v 0 t + cellI G u v 1 t + cellI G u v 2 t + cellI G u v 3 t =
      (ar G u t + ab G u t) * (ar G v t + ab G v t) := by
  simp only [cellI]; norm_num; ring

/-- The cell sizes. -/
theorem cell_sum {u v : Fin Cell.N} (ne : u ≠ v) (q : ℕ) (hq : q < 4) :
    ∑ t, cellI G u v q t = capAt (degR G u) (degR G v) (ar G u v) (cRR G u v) q := by
  have h4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  by_cases adj : G.Adj u v
  · have a1 : ar G u v = 1 := by simp [ar, adj]
    obtain ⟨-, h2, h3, h4'⟩ := counts_red G ne adj
    rw [cardNVc] at h2
    rcases h4 with rfl | rfl | rfl | rfl <;> simp only [cellI, capAt, a1] <;> norm_num
    · exact h2.trans (by ring)
    · exact h3.trans (by ring)
    · exact h4'.trans (by ring)
    · rfl
  · have a0 : ar G u v = 0 := by simp [ar, adj]
    obtain ⟨-, h2, h3, h4'⟩ := counts_blue G ne adj
    rw [cardNVc] at h2
    rcases h4 with rfl | rfl | rfl | rfl <;> simp only [cellI, capAt, a0] <;> norm_num
    · show cBB G u v = _; linarith
    · exact h3.trans (by ring)
    · exact h4'.trans (by ring)
    · rfl

/-- The cell of `w`. -/
def qOf (u v w : Fin Cell.N) : ℕ := (if G.Adj u w then 1 else 0) + 2 * (if G.Adj v w then 1 else 0)

theorem qOf_lt (u v w : Fin Cell.N) : qOf G u v w < 4 := by
  unfold qOf; split_ifs <;> norm_num

theorem qOf_x (u v w : Fin Cell.N) : (((qOf G u v w % 2 : ℕ)) : ℤ) = ar G u w := by
  unfold qOf ar; by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp [h1, h2]

theorem qOf_y (u v w : Fin Cell.N) : (((qOf G u v w / 2 : ℕ)) : ℤ) = ar G v w := by
  unfold qOf ar; by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp [h1, h2]

theorem cellI_nonneg (u v : Fin Cell.N) (q : ℕ) (t : Fin Cell.N) : 0 ≤ cellI G u v q t := by
  have abn : ∀ x y, 0 ≤ ab G x y := fun x y => by rcases ab01 G x y with h | h <;> omega
  unfold cellI
  apply mul_nonneg <;> split_ifs <;> first | exact ar_nonneg' G _ _ | exact abn _ _

/-- The cell indicators at `w ∉ {u, v}`: `1` at its own cell. -/
theorem cellI_at {u v w : Fin Cell.N} (hu : w ≠ u) (hv : w ≠ v) (r : ℕ) (hr : r < 4) :
    cellI G u v r w = if qOf G u v w = r then 1 else 0 := by
  have bu : ab G u w = 1 - ar G u w := ab_of_ne G (Ne.symm hu)
  have bv : ab G v w = 1 - ar G v w := ab_of_ne G (Ne.symm hv)
  unfold cellI qOf
  rw [bu, bv]
  by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp only [ar, h1, h2, ↓reduceIte] <;>
    interval_cases r <;> norm_num

/-- The red neighbours of `w` in cell `r`. -/
def zC (u v w : Fin Cell.N) (r : ℕ) : ℤ := ∑ t, cellI G u v r t * ar G w t

theorem zC_bounds (u v w : Fin Cell.N) (r : ℕ) :
    0 ≤ zC G u v w r ∧ zC G u v w r ≤ ∑ t, cellI G u v r t - cellI G u v r w := by
  constructor
  · exact sum_nonneg (fun t _ => mul_nonneg (cellI_nonneg G u v r t) (ar_nonneg' G w t))
  · have h : cellI G u v r w ≤ ∑ t, cellI G u v r t * (1 - ar G w t) := by
      have := single_le_sum (f := fun t => cellI G u v r t * (1 - ar G w t))
        (fun t _ => mul_nonneg (cellI_nonneg G u v r t) (by linarith [ar_le_one G w t])) (mem_univ w)
      simpa [ar_self] using this
    simp only [zC]
    have e : ∑ t, cellI G u v r t * (1 - ar G w t) = ∑ t, cellI G u v r t - ∑ t, cellI G u v r t * ar G w t := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro t _; ring
    linarith

theorem z_deg {u v : Fin Cell.N} (ne : u ≠ v) (w : Fin Cell.N) :
    degR G w = ar G u w + ar G v w + zC G u v w 0 + zC G u v w 1 + zC G u v w 2 + zC G u v w 3 := by
  have pt : ∀ t, cellI G u v 0 t * ar G w t + cellI G u v 1 t * ar G w t + cellI G u v 2 t * ar G w t +
      cellI G u v 3 t * ar G w t = ar G w t - (if t = u then ar G w u else 0) - (if t = v then ar G w v else 0) := by
    intro t
    have cp := cell_part G (u := u) (v := v) t
    have e : cellI G u v 0 t * ar G w t + cellI G u v 1 t * ar G w t + cellI G u v 2 t * ar G w t +
        cellI G u v 3 t * ar G w t = (ar G u t + ab G u t) * (ar G v t + ab G v t) * ar G w t := by
      rw [← cp]; ring
    rw [e]
    by_cases tu : t = u
    · subst tu; simp [ar_self, ab_self, ne]
    · by_cases tv : t = v
      · subst tv; simp [ar_self, ab_self, tu]
      · rw [abar G u t tu, abar G v t tv]; simp [tu, tv]
  have s := sum_congr rfl (fun t (_ : t ∈ univ) => pt t)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at s
  simp only [zC, degR]
  rw [ar_symm G w u, ar_symm G w v] at s
  linarith

theorem z_cu {u v : Fin Cell.N} (w : Fin Cell.N) :
    cRR G u w = ar G u v * ar G v w + zC G u v w 1 + zC G u v w 3 := by
  have pt : ∀ t, cellI G u v 1 t * ar G w t + cellI G u v 3 t * ar G w t =
      ar G u t * ar G w t - (if t = v then ar G u v * ar G w v else 0) := by
    intro t
    simp only [cellI]; norm_num
    by_cases tv : t = v
    · subst tv; simp [ar_self, ab_self]
    · have := abar G v t tv
      simp only [tv, ↓reduceIte, sub_zero]
      linear_combination ar G u t * ar G w t * this
  have s := sum_congr rfl (fun t (_ : t ∈ univ) => pt t)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at s
  simp only [zC, cRR]
  rw [ar_symm G w v] at s
  linarith

theorem z_cv {u v : Fin Cell.N} (w : Fin Cell.N) :
    cRR G v w = ar G u v * ar G u w + zC G u v w 2 + zC G u v w 3 := by
  have pt : ∀ t, cellI G u v 2 t * ar G w t + cellI G u v 3 t * ar G w t =
      ar G v t * ar G w t - (if t = u then ar G v u * ar G w u else 0) := by
    intro t
    simp only [cellI]; norm_num
    by_cases tu : t = u
    · subst tu; simp [ar_self, ab_self]
    · have := abar G u t tu
      simp only [tu, ↓reduceIte, sub_zero]
      linear_combination ar G v t * ar G w t * this
  have s := sum_congr rfl (fun t (_ : t ∈ univ) => pt t)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at s
  simp only [zC, cRR]
  rw [ar_symm G w u, ar_symm G v u] at s
  linarith

include red blue in
/-- A vertex `w ∉ {u, v}` passes `cellOK` at its own cell. -/
theorem cellOK_real {u v w : Fin Cell.N} (ne : u ≠ v) (hu : w ≠ u) (hv : w ≠ v) :
    cellOK (degR G u) (degR G v) (ar G u v) (cRR G u v) (degR G w) (qOf G u v w) = true := by
  have hq := qOf_lt G u v w
  have hx := qOf_x G u v w
  have hy := qOf_y G u v w
  have cs : ∀ r, r < 4 → ∑ t, cellI G u v r t = capAt (degR G u) (degR G v) (ar G u v) (cRR G u v) r :=
    fun r hr => cell_sum G ne r hr
  have ci : ∀ r, r < 4 → cellI G u v r w = if qOf G u v w = r then 1 else 0 := fun r hr => cellI_at G hu hv r hr
  have zb := fun r => zC_bounds G u v w r
  have zd := z_deg G ne w
  have zu := z_cu G (u := u) (v := v) w
  have zv := z_cv G (u := u) (v := v) w
  have b0 := zb 0; have b1 := zb 1; have b2 := zb 2; have b3 := zb 3
  rw [cs 0 (by norm_num), ci 0 (by norm_num)] at b0
  rw [cs 1 (by norm_num), ci 1 (by norm_num)] at b1
  rw [cs 2 (by norm_num), ci 2 (by norm_num)] at b2
  rw [cs 3 (by norm_num), ci 3 (by norm_num)] at b3
  have cap1 : 1 ≤ capAt (degR G u) (degR G v) (ar G u v) (cRR G u v) (qOf G u v w) := by
    have := single_le_sum (fun t _ => cellI_nonneg G u v (qOf G u v w) t) (mem_univ w)
    rw [cs _ hq, ci _ hq] at this
    simpa using this
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine ⟨cap1, cRR G u w, ?_, cRR G v w, ?_, ?_⟩
  · rw [hx]; exact mem_rngQ8 G red blue (Ne.symm hu)
  · rw [hy]; exact mem_rngQ8 G red blue (Ne.symm hv)
  · rw [hx, hy]
    obtain ⟨b0l, b0u⟩ := b0; obtain ⟨b1l, b1u⟩ := b1; obtain ⟨b2l, b2u⟩ := b2; obtain ⟨b3l, b3u⟩ := b3
    simp only [elimOK, decide_eq_true_eq]
    apply le_trans (b := zC G u v w 3)
    · simp only [max_le_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · simp only [le_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

include hnd hmem hcnt red blue in
/-- Every real pair state passes `stateOK`. -/
theorem stateOKs_real {u v : Fin Cell.N} (ne : u ≠ v) :
    stateOKs cls (degR G u) (degR G v) (ar G u v) (cRR G u v) = true := by
  unfold stateOKs
  rw [List.all_eq_true]
  intro s _
  rw [decide_eq_true_eq]
  set i := degR G u
  set j := degR G v
  set a := ar G u v
  set c := cRR G u v
  set f : ℤ → ℤ := fun g => if (List.range 4).all (fun q => !cellOK i j a c g q || bitS s q) then 1 else 0 with hf
  have r4 : List.range 4 = [0, 1, 2, 3] := rfl
  -- the left side over the vertices
  have lhs : (cls.map (fun pr => if (List.range 4).all (fun q => !cellOK i j a c pr.1 q || bitS s q)
      then pr.2 - (if i = pr.1 then 1 else 0) - (if j = pr.1 then 1 else 0) else 0)).sum =
      ∑ w, f (degR G w) - f i - f j := by
    have e : ∀ pr : ℤ × ℤ, (if (List.range 4).all (fun q => !cellOK i j a c pr.1 q || bitS s q)
        then pr.2 - (if i = pr.1 then 1 else 0) - (if j = pr.1 then 1 else 0) else 0) =
        pr.2 * f pr.1 - f pr.1 * (if i = pr.1 then 1 else 0) - f pr.1 * (if j = pr.1 then 1 else 0) := by
      intro pr
      simp only [hf]
      by_cases hp : (List.range 4).all (fun q => !cellOK i j a c pr.1 q || bitS s q) = true
      · simp only [hp, ↓reduceIte]; ring
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]; ring
    rw [List.map_congr_left (fun pr _ => e pr), lsum_sub3,
      sum_ind_one f i cls hnd (hmem u), sum_ind_one f j cls hnd (hmem v), wfiber1 G cls hnd hmem hcnt f]
  -- per vertex
  have pt : ∀ w, f (degR G w) - (if w = u then f i else 0) - (if w = v then f j else 0) ≤
      (if bitS s 0 then cellI G u v 0 w else 0) + (if bitS s 1 then cellI G u v 1 w else 0) +
      (if bitS s 2 then cellI G u v 2 w else 0) + (if bitS s 3 then cellI G u v 3 w else 0) := by
    intro w
    have nn : ∀ q, 0 ≤ (if bitS s q then cellI G u v q w else 0) := fun q => by
      split_ifs; exact cellI_nonneg G u v q w; exact le_rfl
    by_cases wu : w = u
    · rw [wu] at nn ⊢
      simp only [ne, ↓reduceIte, sub_zero]
      have : f (degR G u) = f i := rfl
      linarith [nn 0, nn 1, nn 2, nn 3]
    by_cases wv : w = v
    · rw [wv] at nn ⊢
      simp only [ne.symm, ↓reduceIte, sub_zero]
      have : f (degR G v) = f j := rfl
      linarith [nn 0, nn 1, nn 2, nn 3]
    simp only [wu, wv, ↓reduceIte, sub_zero]
    by_cases hfw : f (degR G w) = 0
    · rw [hfw]; linarith [nn 0, nn 1, nn 2, nn 3]
    · have hall : (List.range 4).all (fun q => !cellOK i j a c (degR G w) q || bitS s q) = true := by
        by_contra hn; simp only [hf, hn] at hfw; simp at hfw
      have hq := qOf_lt G u v w
      have co : cellOK i j a c (degR G w) (qOf G u v w) = true := cellOK_real G red blue ne wu wv
      have hb : bitS s (qOf G u v w) = true := by
        rw [List.all_eq_true] at hall
        have := hall (qOf G u v w) (List.mem_range.mpr hq)
        simp only [co, Bool.not_true, Bool.false_or] at this
        exact this
      have f1 : f (degR G w) = 1 := by simp only [hf, hall, ↓reduceIte]
      rw [f1]
      have ci := fun r (hr : r < 4) => cellI_at G wu wv r hr
      have q4 : qOf G u v w = 0 ∨ qOf G u v w = 1 ∨ qOf G u v w = 2 ∨ qOf G u v w = 3 := by omega
      rcases q4 with h | h | h | h <;> rw [h] at hb ci <;>
        simp only [hb, ↓reduceIte, ci 0 (by norm_num), ci 1 (by norm_num), ci 2 (by norm_num),
          ci 3 (by norm_num)] <;> norm_num
  have sm := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    sum_ite_eq', sum_ite_eq'] at sm
  simp only [mem_univ, ↓reduceIte] at sm
  have cq : ∀ q, q < 4 → ∑ w, (if bitS s q then cellI G u v q w else 0) =
      if bitS s q then capAt i j a c q else 0 := by
    intro q hq
    split_ifs
    · exact cell_sum G ne q hq
    · simp
  rw [cq 0 (by norm_num), cq 1 (by norm_num), cq 2 (by norm_num), cq 3 (by norm_num)] at sm
  rw [lhs, r4]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith

end Sound

/-! ## The fast form and the state table -/

/-- The cells a vertex of degree `g` may occupy, as a 4-bit mask. -/
def maskOf (i j a c g : ℤ) : ℕ :=
  (if cellOK i j a c g 0 then 1 else 0) + (if cellOK i j a c g 1 then 2 else 0) +
    (if cellOK i j a c g 2 then 4 else 0) + (if cellOK i j a c g 3 then 8 else 0)

theorem bitS_maskOf (i j a c g : ℤ) (q : ℕ) (hq : q < 4) : bitS (maskOf i j a c g) q = cellOK i j a c g q := by
  unfold maskOf
  cases h0 : cellOK i j a c g 0 <;> cases h1 : cellOK i j a c g 1 <;> cases h2 : cellOK i j a c g 2 <;>
    cases h3 : cellOK i j a c g 3 <;> interval_cases q <;> simp_all <;> decide

/-- Evaluates a list of pairs once. -/
def forceMs {α : Type} : List (ℤ × ℕ) → (List (ℤ × ℕ) → α) → α
  | [], k => k []
  | (x, y) :: l, k => forceInt x (fun x' => forceNat y (fun y' => forceMs l (fun l' => k ((x', y') :: l'))))

omit [Cell] in
theorem forceMs_eq {α : Type} : ∀ (l : List (ℤ × ℕ)) (k : List (ℤ × ℕ) → α), forceMs l k = k l
  | [], _ => rfl
  | (x, y) :: l, k => by simp only [forceMs, forceInt_eq, forceNat_eq, forceMs_eq l]

/-- The Hall inequalities on precomputed masks. -/
def hallOK (i j a c : ℤ) (ms : List (ℤ × ℕ)) : Bool :=
  (List.range 16).all (fun s => decide (
    (ms.map (fun e => if (List.range 4).all (fun q => !bitS e.2 q || bitS s q) then e.1 else 0)).sum ≤
    ((List.range 4).map (fun q => if bitS s q then capAt i j a c q else 0)).sum))

/-- The Hall inequalities for the pair state `(a, c)` of degrees `(i, j)`, masks computed once. -/
def stateOK (cls : List (ℤ × ℤ)) (i j a c : ℤ) : Bool :=
  forceMs (cls.map (fun pr => (pr.2 - (if i = pr.1 then 1 else 0) - (if j = pr.1 then 1 else 0),
    maskOf i j a c pr.1))) (hallOK i j a c)

theorem stateOK_eq (cls : List (ℤ × ℤ)) (i j a c : ℤ) : stateOK cls i j a c = stateOKs cls i j a c := by
  unfold stateOK stateOKs hallOK
  rw [forceMs_eq]
  have hc : ∀ (g : ℤ) (s : ℕ), (List.range 4).all (fun q => !bitS (maskOf i j a c g) q || bitS s q) =
      (List.range 4).all (fun q => !cellOK i j a c g q || bitS s q) := by
    intro g s
    have r4 : List.range 4 = [0, 1, 2, 3] := rfl
    rw [r4]
    simp only [List.all_cons, List.all_nil, bitS_maskOf i j a c g 0 (by norm_num),
      bitS_maskOf i j a c g 1 (by norm_num), bitS_maskOf i j a c g 2 (by norm_num),
      bitS_maskOf i j a c g 3 (by norm_num)]
  congr 1
  funext s
  rw [List.map_map]
  congr 3
  apply List.map_congr_left
  intro pr _
  simp only [Function.comp, hc]

/-- A table of allowed codegrees for some `(i, j, a)`; the others are unrestricted. -/
def tabFind : List ((ℤ × ℤ × ℤ) × List ℤ) → ℤ → ℤ → ℤ → Option (List ℤ)
  | [], _, _, _ => none
  | e :: t, i, j, a => if e.1 = (i, j, a) then some e.2 else tabFind t i j a

omit [Cell] in
theorem tabFind_mem : ∀ (tab : List ((ℤ × ℤ × ℤ) × List ℤ)) (i j a : ℤ) (l : List ℤ),
    tabFind tab i j a = some l → ((i, j, a), l) ∈ tab
  | [], _, _, _, _, h => by simp [tabFind] at h
  | e :: t, i, j, a, l, h => by
    simp only [tabFind] at h
    split_ifs at h with he
    · simp only [Option.some.injEq] at h
      subst h
      rw [← he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (tabFind_mem t i j a l h)

/-- The filter of a table. -/
def okTab (tab : List ((ℤ × ℤ × ℤ) × List ℤ)) : StFilt := fun i j a c =>
  match tabFind tab i j a with
  | some l => l.contains c
  | none => true

/-- Every codegree of the plain range left out of the table fails `stateOK`. -/
def tabOK (cls : List (ℤ × ℤ)) (tab : List ((ℤ × ℤ × ℤ) × List ℤ)) : Bool :=
  tab.all (fun e => (rngQ8 e.1.1 e.1.2.1 e.1.2.2).all (fun c => e.2.contains c || !stateOK cls e.1.1 e.1.2.1 e.1.2.2 c))

section Sound3
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include hnd hmem hcnt red blue in
/-- Every real pair state passes the table filter. -/
theorem okTab_real (tab : List ((ℤ × ℤ × ℤ) × List ℤ)) (htab : tabOK cls tab = true) {o v : Fin Cell.N}
    (ne : o ≠ v) : okTab tab (degR G o) (degR G v) (ar G o v) (cRR G o v) = true := by
  unfold okTab
  cases hl : tabFind tab (degR G o) (degR G v) (ar G o v) with
  | none => rfl
  | some l =>
    simp only
    have hm := tabFind_mem tab _ _ _ l hl
    simp only [tabOK, List.all_eq_true] at htab
    have := htab _ hm (cRR G o v) (mem_rngQ8 G red blue ne)
    have hs : stateOK cls (degR G o) (degR G v) (ar G o v) (cRR G o v) = true := by
      rw [stateOK_eq]; exact stateOKs_real G cls hnd hmem hcnt red blue ne
    simp only [hs, Bool.not_true, Bool.or_false] at this
    exact this

end Sound3

/-- The cut check with pruned pair states: a verified table and the cut check with its filter. -/
def cutCheckT (pars : List (ℤ × ℤ × ℤ)) (tab : List ((ℤ × ℤ × ℤ) × List ℤ)) (cls : List (ℤ × ℤ)) : Bool :=
  tabOK cls tab && cutCheck (okTab tab) pars cls

/-- A histogram over `vals` whose classes pass `cutCheckT` does not occur. -/
theorem noHist_of_cutT (vals hv : List ℕ) (pars : List (ℤ × ℤ × ℤ)) (tab : List ((ℤ × ℤ × ℤ) × List ℤ))
    (hnd : ((clsOf vals hv).map Prod.fst).Nodup) (h : cutCheckT pars tab (clsOf vals hv) = true) :
    NoHist vals hv := by
  simp only [cutCheckT, Bool.and_eq_true] at h
  intro G _ red blue hdeg hcount
  obtain ⟨hmem, hcnt⟩ := clsOf_mem vals hv G hdeg hcount
  exact cutCheck_sound G (clsOf vals hv) hnd hmem hcnt red blue (okTab tab)
    (fun o v ne => okTab_real G (clsOf vals hv) hnd hmem hcnt red blue tab h.1 ne) pars h.2

/-! ## Certificates -/

/-- The Hall inequality of the cell set `s` fails for the state `(a, c)` of degrees `(i, j)`. -/
def hallFail (cls : List (ℤ × ℤ)) (i j a c : ℤ) (s : ℕ) : Bool :=
  decide (s < 16) && decide (((List.range 4).map (fun q => if bitS s q then capAt i j a c q else 0)).sum <
    (cls.map (fun pr => if (List.range 4).all (fun q => !cellOK i j a c pr.1 q || bitS s q)
      then pr.2 - (if i = pr.1 then 1 else 0) - (if j = pr.1 then 1 else 0) else 0)).sum)

/-- A table of pair states: for `(i, j, a)` the kept codegrees and, for each left-out codegree, a failing cell set. -/
abbrev CTab := List ((ℤ × ℤ × ℤ) × List ℤ × List (ℤ × ℕ))

def tabKeep (tab : CTab) : List ((ℤ × ℤ × ℤ) × List ℤ) := tab.map (fun e => (e.1, e.2.1))

/-- Every left-out codegree of the plain range has a failing cell set. -/
def tabOKW (cls : List (ℤ × ℤ)) (tab : CTab) : Bool :=
  tab.all (fun e => (rngQ8 e.1.1 e.1.2.1 e.1.2.2).all (fun c => e.2.1.contains c ||
    e.2.2.any (fun w => decide (w.1 = c) && hallFail cls e.1.1 e.1.2.1 e.1.2.2 c w.2)))

/-- The certificate check: a root degree `i`, a parameter set, `θ` and a table. -/
def cutCert (cls : List (ℤ × ℤ)) (i p q β θ : ℤ) (tab : CTab) : Bool :=
  tabOKW cls tab && cls.any (fun r => decide (r.1 = i) && decide (0 < r.2)) && decide (0 ≤ p) && decide (0 ≤ q) &&
    decide (boundQ8 (okTab (tabKeep tab)) p q β i θ cls < 0)

section Sound4
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include hnd hmem hcnt red blue in
theorem hallFail_real {u v : Fin Cell.N} (ne : u ≠ v) (s : ℕ) :
    hallFail cls (degR G u) (degR G v) (ar G u v) (cRR G u v) s = false := by
  have h := stateOKs_real G cls hnd hmem hcnt red blue ne
  unfold stateOKs at h
  rw [List.all_eq_true] at h
  unfold hallFail
  by_cases hs : s < 16
  · have hh := h s (List.mem_range.mpr hs)
    rw [decide_eq_true_eq] at hh
    simp only [hs, decide_true, Bool.true_and, decide_eq_false_iff_not, not_lt]
    exact hh
  · simp [hs]

include hnd hmem hcnt red blue in
theorem okTabW_real (tab : CTab) (htab : tabOKW cls tab = true) {o v : Fin Cell.N} (ne : o ≠ v) :
    okTab (tabKeep tab) (degR G o) (degR G v) (ar G o v) (cRR G o v) = true := by
  unfold okTab
  cases hl : tabFind (tabKeep tab) (degR G o) (degR G v) (ar G o v) with
  | none => rfl
  | some l =>
    simp only
    have hm := tabFind_mem (tabKeep tab) _ _ _ l hl
    simp only [tabKeep, List.mem_map] at hm
    obtain ⟨e, he, hee⟩ := hm
    simp only [Prod.mk.injEq] at hee
    obtain ⟨h1, h2⟩ := hee
    simp only [tabOKW, List.all_eq_true] at htab
    have := htab e he (cRR G o v) (by rw [h1]; exact mem_rngQ8 G red blue ne)
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with hc | ⟨w, -, hw1, hw2⟩
    · rw [← h2]; exact hc
    · rw [h1] at hw2
      simp only at hw2
      rw [hallFail_real G cls hnd hmem hcnt red blue ne] at hw2
      exact absurd hw2 (by simp)

end Sound4

/-- A histogram over `vals` whose classes pass `cutCert` does not occur. -/
theorem noHist_of_cutCert (vals hv : List ℕ) (i p q β θ : ℤ) (tab : CTab)
    (hnd : ((clsOf vals hv).map Prod.fst).Nodup) (h : cutCert (clsOf vals hv) i p q β θ tab = true) :
    NoHist vals hv := by
  simp only [cutCert, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨htab, r, hr, hri, hpos⟩, hp⟩, hq⟩, hneg⟩ := h
  intro G _ red blue hdeg hcount
  obtain ⟨hmem, hcnt⟩ := clsOf_mem vals hv G hdeg hcount
  obtain ⟨o, ho⟩ := exists_of_pos G (clsOf vals hv) hcnt r hr hpos
  have := cut_core G (clsOf vals hv) hnd hmem hcnt red blue (okTab (tabKeep tab))
    (fun o v ne => okTabW_real G (clsOf vals hv) hnd hmem hcnt red blue tab htab ne) p q β θ hp hq o
  rw [ho, hri] at this
  omega

end LeapsInBounds.Proofs.BookRamseyGen
