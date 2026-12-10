module

public import LeapsInBounds.Proofs.BookRamseyGen.HistFast
public import LeapsInBounds.Proofs.BookRamseyGen.TightBridge

/-!
# R(B_m, B_n) <= N, generic cell: triangle penalties and forbidden red edges in the row sums

Write `λ = m - 1` (`CR`), `d_u` for red degrees and `t(uv)` for the pair deficits (`tdef`), so that the row deficit is
`ρ_u = ∑_v t(uv)` (`rhoAct`).

* Triangle lemma (`red_triangle`): a red triangle `xyz` has `d_x + d_y + d_z ≤ N + 3 λ`. Hence the common red
  neighbours of a red edge `uv` have degree at most `N + 3 λ - d_u - d_v` (`cRR_le_count`), and
  `t(uv) = λ - codeg(u, v)` is at least `λ` minus their number.
* Codegree lemma (`cRR_ge`): a red edge `uv` has `codeg(u, v) ≥ d_v - m - n`: two red neighbours `x, u` of `v` that
  are not adjacent have at most `n - 1` common blue neighbours, so `h_u + h_x ≥ d_v - n - 1` with
  `h_x = codeg(x, v) ≤ λ`. With the triangle lemma a red edge between two degrees is forbidden when the count of
  admissible common neighbours is below `max(d_u, d_v) - m - n`.
* Row identity in degrees (`rho_deg`): `ρ_u = F(d_u) + ∑_w d_w - 2 ∑_{w ~ u} d_w`,
  `F(d) = λ d + (N - 1 - d)(d + n + 1 - N)`.

For a degree histogram (`vals`, `hv`) the red neighbours of a vertex `u` of class `i` give a vector `j_c` with
`0 ≤ j_c ≤ cap_c` (class sizes, the class of `u` itself excluded, and `0` for forbidden classes), `∑ j_c = d_u`,
`ρ_u = B_i - 2 ∑ j_c d_c` and `ρ_u ≥ ∑ j_c pen_c`. Any multiplier `0 ≤ y ≤ K` and shift `s` give
`K ρ_u ≥ (K - y) B_i + s d_u + ∑ cap_c min(y pen_c - 2 (K - y) d_c - s, 0)` (`rho_lower`), and the same box bound
with `y = 0` gives an upper bound (`rho_upper`). `triCheck` rejects a histogram if some class that occurs has an
empty range, or if the lower bounds exceed the total `∑ ρ_u` (`triCheck_sound`). `tight_lower` counts tight vertices
of a reference class whose lower bound is `0`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

/-! ## The two lemmas on a graph -/

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include red blue in
theorem cRR_le_CR {u v : V} (adj : G.Adj u v) : cRR G u v ≤ CR := by
  have ne : u ≠ v := G.ne_of_adj adj
  have h := (counts_red G ne adj).1
  have := tdef_nonneg G red blue u v
  linarith

include red blue in
theorem cBB_le_CB {u v : V} (ne : u ≠ v) (nadj : ¬ G.Adj u v) : cBB G u v ≤ CB := by
  have h := (counts_blue G ne nadj).1
  have := tdef_nonneg G red blue u v
  linarith

omit [Cell] [DecidableEq V] in
theorem cRR_comm (u v : V) : cRR G u v = cRR G v u := by
  simp only [cRR]; exact sum_congr rfl (fun w _ => mul_comm _ _)

include red blue in
/-- (a) A red triangle `xyz` has `d_x + d_y + d_z ≤ N + 3 λ`. -/
theorem red_triangle {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    degR G x + degR G y + degR G z ≤ Fintype.card V + 3 * CR := by
  have pt : ∀ w, ar G x w + ar G y w + ar G z w - ar G x w * ar G y w - ar G y w * ar G z w -
      ar G x w * ar G z w ≤ 1 := by
    intro w
    rcases ar_zero_or_one G x w with a | a <;> rcases ar_zero_or_one G y w with b | b <;>
      rcases ar_zero_or_one G z w with c | c <;> rw [a, b, c] <;> norm_num
  have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at s
  have e1 := cRR_le_CR G red blue hxy
  have e2 := cRR_le_CR G red blue hyz
  have e3 := cRR_le_CR G red blue hxz
  simp only [cRR] at e1 e2 e3
  simp only [degR]
  linarith

include red blue in
/-- The common red neighbours of a red edge `uv` are vertices other than `u, v` of degree at most
`N + 3 λ - d_u - d_v`. -/
theorem cRR_le_count {u v : V} (adj : G.Adj u v) :
    cRR G u v ≤ ∑ w, (if w ≠ u ∧ w ≠ v ∧ degR G w ≤ Fintype.card V + 3 * CR - degR G u - degR G v then 1 else 0) := by
  apply sum_le_sum
  intro w _
  rcases ar_zero_or_one G u w with a | a
  · rw [a, zero_mul]; split_ifs <;> norm_num
  rcases ar_zero_or_one G v w with b | b
  · rw [b, mul_zero]; split_ifs <;> norm_num
  have hu : G.Adj u w := by by_contra h; simp [ar, h] at a
  have hv : G.Adj v w := by by_contra h; simp [ar, h] at b
  have t := red_triangle G red blue adj hv hu
  have c : w ≠ u ∧ w ≠ v ∧ degR G w ≤ Fintype.card V + 3 * CR - degR G u - degR G v :=
    ⟨(G.ne_of_adj hu).symm, (G.ne_of_adj hv).symm, by linarith⟩
  simp only [a, b, c, ne_eq, not_false_eq_true, and_self, ite_true]
  norm_num

include red blue in
/-- (b) A red edge `uv` has `codeg(u, v) ≥ d_v - m - n`. -/
theorem cRR_ge {u v : V} (adj : G.Adj u v) : degR G v - Cell.m - Cell.n ≤ cRR G u v := by
  have hm := Cell.m_pos
  have hn := Cell.n_pos
  have eCR : (CR : ℤ) = Cell.m - 1 := by simp [CR]; omega
  have eCB : (CB : ℤ) = Cell.n - 1 := by simp [CB]; omega
  have vu : ar G v u = 1 := by simp [ar, adj.symm]
  by_cases hx : ∃ x, G.Adj v x ∧ x ≠ u ∧ ¬ G.Adj u x
  · obtain ⟨x, hvx, xu, nux⟩ := hx
    have bx := cBB_le_CB G red blue xu (fun h => nux h.symm)
    have rx := cRR_le_CR G red blue (hvx.symm)
    have pt : ∀ w, ar G v w ≤ ar G u w * ar G v w + ar G x w * ar G v w + ab G x w * ab G u w +
        (if w = x then 1 else 0) + (if w = u then 1 else 0) := by
      intro w
      by_cases wx : w = x
      · subst wx; rcases ar_zero_or_one G v w with a | a <;> rw [a] <;>
          simp [ab, ar_self] <;> split_ifs <;> simp [ar] <;> split_ifs <;> norm_num
      by_cases wu : w = u
      · subst wu
        have : ab G x w * ab G w w = 0 := by simp [ab_self]
        simp only [this, wx, ite_true, ite_false, ar_self]
        rcases ar_zero_or_one G v w with a | a <;> rcases ar_zero_or_one G x w with c | c <;> rw [a, c] <;> norm_num
      simp only [ab, wx, wu, ite_false]
      have := Ne.symm wx
      rcases ar_zero_or_one G v w with a | a <;> rcases ar_zero_or_one G x w with c | c <;>
        rcases ar_zero_or_one G u w with b | b <;> rw [a, b, c] <;> norm_num
    have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at s
    have e1 : ∑ w, ar G x w * ar G v w = cRR G x v := rfl
    have e2 : ∑ w, ab G x w * ab G u w = cBB G x u := rfl
    have e3 : ∑ w, ar G u w * ar G v w = cRR G u v := rfl
    rw [e1, e2, e3] at s
    simp only [degR]
    linarith
  · push Not at hx
    have pt : ∀ w, ar G v w ≤ ar G u w * ar G v w + (if w = u then 1 else 0) := by
      intro w
      by_cases wu : w = u
      · subst wu; simp only [ar_self, ite_true]; rcases ar_zero_or_one G v w with a | a <;> rw [a] <;> norm_num
      simp only [wu, ite_false, add_zero]
      rcases ar_zero_or_one G v w with a | a
      · rw [a]; rcases ar_zero_or_one G u w with b | b <;> rw [b] <;> norm_num
      · have hvw : G.Adj v w := by by_contra h; simp [ar, h] at a
        have := hx w hvw wu
        simp [ar, this]
    have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at s
    simp only [degR, cRR]
    have : (0 : ℤ) ≤ Cell.m + Cell.n - 1 := by omega
    linarith

/-- `F(d) = λ d + (N - 1 - d)(d + n + 1 - N)`. -/
def Fd (d : ℤ) : ℤ := (CR : ℤ) * d + (NV - 1 - d) * (d + CB + 2 - NV)

omit [Cell] [DecidableEq V] in
theorem sum_ab_mul (u : V) (X : V → ℤ) [DecidableEq V] :
    ∑ v, ab G u v * X v = (∑ v, X v) - X u - ∑ v, ar G u v * X v := by
  simp only [ab, sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul]
  rw [sum_ite, sum_const_zero, zero_add]
  have : univ.filter (fun v => ¬ v = u) = univ.erase u := by ext v; simp
  rw [this, sum_erase_eq_sub (mem_univ u)]

/-- The row identity in degrees: `ρ_u = F(d_u) + ∑_w d_w - 2 ∑_{w ~ u} d_w`. -/
theorem rho_deg (hN : (Fintype.card V : ℤ) = NV) (u : V) :
    rhoAct G u = Fd (degR G u) + (∑ w, degR G w) - 2 * ∑ w, ar G u w * degR G w := by
  rw [rhoAct_formula, Fd, hN]
  rw [sum_ab_mul G u (fun v => degR G u + degR G v + CB + 2 - NV)]
  have e2 : ∑ v, ar G u v * (degR G u + degR G v + CB + 2 - NV) =
      degR G u * (degR G u + CB + 2 - NV) + ∑ v, ar G u v * degR G v := by
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, degR]
    ring
  have e3 : ∑ v, (degR G u + degR G v + CB + 2 - NV) = NV * (degR G u + CB + 2 - NV) + ∑ v, degR G v := by
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [hN]; ring
  have e4 : ∑ w, ar G u w * (degR G w - 1) = ∑ w, ar G u w * degR G w - degR G u := by
    simp only [mul_sub, mul_one, sum_sub_distrib, degR]
  rw [e2, e3, e4]
  ring

include red blue in
/-- The triangle penalty of a red edge, as a lower bound for its deficit. -/
theorem tdef_ge_pen {u v : V} (adj : G.Adj u v) :
    (CR : ℤ) - ∑ w, (if w ≠ u ∧ w ≠ v ∧ degR G w ≤ Fintype.card V + 3 * CR - degR G u - degR G v then 1 else 0)
      ≤ tdef G u v := by
  have h := (counts_red G (G.ne_of_adj adj) adj).1
  have c := cRR_le_count G red blue adj
  linarith

end Graph

/-! ## The check on a list of degree classes -/

section Check

/-- Degree bound for a common red neighbour of a red edge between degrees `a` and `b`. -/
def thr (a b : ℤ) : ℤ := NV + 3 * CR - a - b

/-- For classes `cls` (degree, size): the number of vertices other than the two ends of degree at most
`thr a b`. -/
def cntT (cls : List (ℤ × ℤ)) (a b : ℤ) : ℤ :=
  (cls.map (fun p => if p.1 ≤ thr a b then p.2 else 0)).sum
    - (if a ≤ thr a b then 1 else 0) - (if b ≤ thr a b then 1 else 0)

/-- The codegree a red edge between degrees `a` and `b` needs. -/
def needQ (a b : ℤ) : ℤ := max 0 (max (a - Cell.m - Cell.n) (b - Cell.m - Cell.n))

/-- The entry of class `p` in the row of degree `a`: (most red neighbours in `p`, penalty, degree of `p`). -/
def entT (cls : List (ℤ × ℤ)) (a : ℤ) (p : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  forceInt (cntT cls a p.1) (fun ct =>
    (if ct < needQ a p.1 then 0 else p.2 - (if p.1 = a then 1 else 0), max 0 ((CR : ℤ) - ct), p.1))

def rowT (cls : List (ℤ × ℤ)) (a : ℤ) : List (ℤ × ℤ × ℤ) := cls.map (entT cls a)

/-- Evaluates a list of triples once. -/
def forceTrips {α : Type} : List (ℤ × ℤ × ℤ) → (List (ℤ × ℤ × ℤ) → α) → α
  | [], k => k []
  | (x, y, z) :: l, k => forceInt x (fun x' => forceInt y (fun y' => forceInt z (fun z' =>
      forceTrips l (fun l' => k ((x', y', z') :: l')))))

omit [Cell] in
theorem forceTrips_eq {α : Type} : ∀ (l : List (ℤ × ℤ × ℤ)) (k : List (ℤ × ℤ × ℤ) → α), forceTrips l k = k l
  | [], _ => rfl
  | (x, y, z) :: l, k => by simp only [forceTrips, forceInt_eq, forceTrips_eq l]

/-- `∑ cap · min(w - s, 0)` over a row. -/
def boxR (row : List (ℤ × ℤ × ℤ)) (w : ℤ × ℤ × ℤ → ℤ) (s : ℤ) : ℤ := (row.map (fun x => x.1 * min (w x - s) 0)).sum

/-- The weight of an entry for the multiplier `y` out of `K`. -/
def wY (K y : ℤ) (x : ℤ × ℤ × ℤ) : ℤ := y * x.2.1 - 2 * (K - y) * x.2.2

/-- The lower bound for the row deficit of a vertex of degree `a` (`B = F(a) + ∑ d`): the best of
`⌈((K - y) B + s a + boxR) / K⌉` over `y = 0, …, K` and `s` among the weights, made nonnegative and of the
parity of `B`. -/
def loT (K : ℕ) (B a : ℤ) (row : List (ℤ × ℤ × ℤ)) : ℤ :=
  let x := max 0 (maxL ((List.range (K + 1)).flatMap (fun (y : ℕ) => row.map (fun e =>
    (((K : ℤ) - y) * B + wY K y e * a + boxR row (wY K y) (wY K y e) + K - 1) / K))))
  if (x - B) % 2 = 0 then x else x + 1

/-- Some upper bound `B - 2 (s a + boxR)` (shifts `s` among the degrees) is below `lo`. -/
def badT (B a lo : ℤ) (row : List (ℤ × ℤ × ℤ)) : Bool :=
  row.any (fun e => decide (B - 2 * (e.2.2 * a + boxR row (fun x => x.2.2) e.2.2) < lo))

def Stot (cls : List (ℤ × ℤ)) : ℤ := (cls.map (fun p => p.2 * p.1)).sum
def totT (cls : List (ℤ × ℤ)) : ℤ := (cls.map (fun p => p.2 * (Fd p.1 + Stot cls) - 2 * p.2 * p.1 ^ 2)).sum

/-- The lower bound of the class of degree `a`. -/
def loOf (K : ℕ) (cls : List (ℤ × ℤ)) (a : ℤ) : ℤ := loT K (Fd a + Stot cls) a (rowT cls a)

/-- One pass over the classes: some class has an empty range (rule B), or the lower bounds exceed the total
(rule C). -/
def triGo (K : ℕ) (cls : List (ℤ × ℤ)) (S tot : ℤ) : List (ℤ × ℤ) → ℤ → Bool
  | [], need => decide (tot < need)
  | p :: ps, need => forceTrips (rowT cls p.1) (fun row => forceInt (loT K (Fd p.1 + S) p.1 row) (fun lo =>
      badT (Fd p.1 + S) p.1 lo row || triGo K cls S tot ps (need + p.2 * lo)))

def triCheck (K : ℕ) (cls : List (ℤ × ℤ)) : Bool :=
  decide (0 < K) && decide (cls.map Prod.fst).Nodup && cls.all (fun p => decide (0 < p.2)) &&
    forceInt (Stot cls) (fun S => forceInt (totT cls) (fun tot => triGo K cls S tot cls 0))

/-- The classes of a histogram over `vals` that occur. -/
def clsOf (vals hv : List ℕ) : List (ℤ × ℤ) :=
  ((List.range vals.length).map (fun i => ((vals.getD i 0 : ℤ), (hv.getD i 0 : ℤ)))).filter (fun p => decide (0 < p.2))

omit [Cell] in
/-- The box bound over a list. -/
theorem box_le {β : Type*} (l : List β) (j cap w : β → ℤ) (s : ℤ) (h : ∀ q ∈ l, 0 ≤ j q ∧ j q ≤ cap q) :
    s * (l.map j).sum + (l.map (fun q => cap q * min (w q - s) 0)).sum ≤ (l.map (fun q => j q * w q)).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ih' := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    obtain ⟨h0, h1⟩ := h q (by simp)
    have : j q * (w q - s) ≥ cap q * min (w q - s) 0 := by
      rcases le_total (w q - s) 0 with e | e
      · rw [min_eq_left e]; nlinarith
      · rw [min_eq_right e]; nlinarith
    nlinarith

omit [Cell] in
theorem maxL_le' : ∀ (l : List ℤ) (r : ℤ), (∀ x ∈ l, x ≤ r) → 0 ≤ r → maxL l ≤ r
  | [], _, _, h0 => by simp [maxL, h0]
  | [f], r, h, _ => by simp only [maxL]; exact h f (by simp)
  | f :: g :: l, r, h, h0 => by
    simp only [maxL]
    exact max_le (h f (by simp)) (maxL_le' (g :: l) r (fun x hx => h x (List.mem_cons_of_mem _ hx)) h0)

end Check

/-! ## Soundness -/

section Sound
variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj] (cls : List (ℤ × ℤ))
  (hnd : (cls.map Prod.fst).Nodup) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
  (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2)

omit [Cell] in
theorem sum_ind_zero (g : ℤ → ℤ) (x : ℤ) :
    ∀ l : List (ℤ × ℤ), x ∉ l.map Prod.fst → (l.map (fun p => g p.1 * (if x = p.1 then 1 else 0))).sum = 0
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.map_cons, List.sum_cons, h.1, ↓reduceIte, mul_zero, zero_add]
    exact sum_ind_zero g x l h.2

omit [Cell] in
theorem sum_ind_one (g : ℤ → ℤ) (x : ℤ) :
    ∀ l : List (ℤ × ℤ), (l.map Prod.fst).Nodup → x ∈ l.map Prod.fst →
      (l.map (fun p => g p.1 * (if x = p.1 then 1 else 0))).sum = g x
  | [], _, h => by simp at h
  | p :: l, nd, h => by
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.map_cons, List.sum_cons]
    by_cases e : x = p.1
    · simp only [e, ↓reduceIte, mul_one]; rw [sum_ind_zero g p.1 l nd.1, add_zero]
    · simp only [e, ↓reduceIte, mul_zero, zero_add]
      simp only [List.map_cons, List.mem_cons, e, false_or] at h
      exact sum_ind_one g x l nd.2 h

omit [Cell] in
theorem sum_list_comm {ι : Type*} [Fintype ι] (l : List (ℤ × ℤ)) (h : ι → ℤ × ℤ → ℤ) :
    ∑ w, (l.map (h w)).sum = (l.map (fun p => ∑ w, h w p)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

include hnd hmem in
/-- Sums over the vertices by degree class. -/
theorem wfiber (a : Fin Cell.N → ℤ) (f : ℤ → ℤ) :
    ∑ w, a w * f (degR G w) = (cls.map (fun p => f p.1 * ∑ w, a w * (if degR G w = p.1 then 1 else 0))).sum := by
  have pt : ∀ w, a w * f (degR G w) =
      (cls.map (fun p => a w * (f p.1 * (if degR G w = p.1 then 1 else 0)))).sum := by
    intro w
    rw [← sum_ind_one f (degR G w) cls hnd (hmem w), List.sum_map_mul_left]
  rw [sum_congr rfl (fun w _ => pt w), sum_list_comm]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [mul_sum]
  exact sum_congr rfl (fun w _ => by ring)

include hnd hmem hcnt in
theorem wfiber1 (f : ℤ → ℤ) : ∑ w, f (degR G w) = (cls.map (fun p => p.2 * f p.1)).sum := by
  have := wfiber G cls hnd hmem (fun _ => 1) f
  simp only [one_mul] at this
  rw [this]
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [hcnt p hp, mul_comm]

include hnd hmem hcnt in
theorem Stot_eq : ∑ w, degR G w = Stot cls := by
  rw [Stot, ← wfiber1 G cls hnd hmem hcnt (fun d => d)]

/-- The red neighbours of `u` of degree `e`. -/
def jv (u : Fin Cell.N) (e : ℤ) : ℤ := ∑ w, ar G u w * (if degR G w = e then 1 else 0)

theorem jv_nonneg (u : Fin Cell.N) (e : ℤ) : 0 ≤ jv G u e :=
  sum_nonneg (fun w _ => mul_nonneg (ar_nonneg' G u w) (by split_ifs <;> norm_num))

include hnd hmem hcnt in
/-- The count of vertices other than the ends of a pair, by class. -/
theorem count_eq {u v : Fin Cell.N} (ne : u ≠ v) :
    ∑ w, (if w ≠ u ∧ w ≠ v ∧ degR G w ≤ Fintype.card (Fin Cell.N) + 3 * CR - degR G u - degR G v then (1 : ℤ) else 0)
      = cntT cls (degR G u) (degR G v) := by
  have hN : (Fintype.card (Fin Cell.N) : ℤ) = NV := by simp [NV]
  rw [hN]
  set P : ℤ → Prop := fun d => d ≤ thr (degR G u) (degR G v) with hP
  have e1 : ∑ w, (if w ≠ u ∧ w ≠ v ∧ degR G w ≤ NV + 3 * CR - degR G u - degR G v then (1 : ℤ) else 0) =
      ∑ w, (if P (degR G w) then (1 : ℤ) else 0) - (if P (degR G u) then 1 else 0) - (if P (degR G v) then 1 else 0) := by
    have pt : ∀ w, (if P (degR G w) then (1 : ℤ) else 0) =
        (if w ≠ u ∧ w ≠ v ∧ degR G w ≤ NV + 3 * CR - degR G u - degR G v then (1 : ℤ) else 0) +
        (if w = u then (if P (degR G u) then 1 else 0) else 0) + (if w = v then (if P (degR G v) then 1 else 0) else 0) := by
      intro w
      simp only [hP, thr]
      by_cases wu : w = u
      · subst wu; simp [ne]
      by_cases wv : w = v
      · subst wv; simp [wu]
      simp [wu, wv]
    rw [sum_congr rfl (fun w _ => pt w), sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_univ, ite_true]
    ring
  rw [e1, wfiber1 G cls hnd hmem hcnt (fun d => if P d then 1 else 0), cntT]
  congr 3
  apply List.map_congr_left
  intro p _
  simp only [hP]
  split_ifs <;> simp

variable (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)

include hnd hmem hcnt red blue in
/-- A red edge between degrees `a` and `b` has `needQ a b ≤ cntT a b`. -/
theorem need_le_cnt {u v : Fin Cell.N} (adj : G.Adj u v) : needQ (degR G u) (degR G v) ≤ cntT cls (degR G u) (degR G v) := by
  have c1 := cRR_le_count G red blue adj
  rw [count_eq G cls hnd hmem hcnt (G.ne_of_adj adj)] at c1
  have q1 := cRR_ge G red blue adj
  have q2 := cRR_ge G red blue adj.symm
  rw [cRR_comm] at q2
  have q0 : 0 ≤ cRR G u v := sum_nonneg (fun w _ => mul_nonneg (ar_nonneg' G u w) (ar_nonneg' G v w))
  simp only [needQ]
  omega

include hnd hmem hcnt red blue in
/-- The red neighbours of `u` in class `p` are at most the entry of the row. -/
theorem jv_le_cap (u : Fin Cell.N) (p : ℤ × ℤ) (hp : p ∈ cls) : jv G u p.1 ≤ (entT cls (degR G u) p).1 := by
  simp only [entT, forceInt_eq]
  by_cases hf : cntT cls (degR G u) p.1 < needQ (degR G u) p.1
  · -- forbidden: no red neighbour in the class
    simp only [hf, ↓reduceIte]
    apply le_of_eq
    apply sum_eq_zero
    intro w _
    by_cases adj : G.Adj u w
    · by_cases d : degR G w = p.1
      · exfalso
        have := need_le_cnt G cls hnd hmem hcnt red blue adj
        rw [d] at this
        omega
      · simp [d]
    · simp [ar, adj]
  · simp only [hf, ↓reduceIte]
    have pt : ∀ w, ar G u w * (if degR G w = p.1 then 1 else 0) ≤
        (if degR G w = p.1 then (1 : ℤ) else 0) - (if w = u then (if p.1 = degR G u then 1 else 0) else 0) := by
      intro w
      by_cases wu : w = u
      · subst wu
        rw [ar_self, zero_mul]
        rcases eq_or_ne (degR G w) p.1 with d | d
        · simp [d]
        · simp [d, Ne.symm d]
      simp only [wu, ↓reduceIte, sub_zero]
      rcases ar_zero_or_one G u w with a | a <;> rw [a] <;> split_ifs <;> norm_num
    have s := sum_le_sum (fun w (_ : w ∈ univ) => pt w)
    rw [sum_sub_distrib, sum_ite_eq', hcnt p hp] at s
    simp only [mem_univ, ↓reduceIte] at s
    exact s

include hnd hmem in
theorem jv_sum (u : Fin Cell.N) (f : ℤ → ℤ) : ∑ w, ar G u w * f (degR G w) = (cls.map (fun p => f p.1 * jv G u p.1)).sum :=
  wfiber G cls hnd hmem (ar G u) f

include hnd hmem hcnt red blue in
/-- The penalties of the red neighbours are at most the row deficit. -/
theorem pen_le_rho (u : Fin Cell.N) :
    (cls.map (fun p => (entT cls (degR G u) p).2.1 * jv G u p.1)).sum ≤ rhoAct G u := by
  have e := jv_sum G cls hnd hmem u (fun e => max 0 ((CR : ℤ) - cntT cls (degR G u) e))
  have e' : (cls.map (fun p => (entT cls (degR G u) p).2.1 * jv G u p.1)).sum =
      (cls.map (fun p => max 0 ((CR : ℤ) - cntT cls (degR G u) p.1) * jv G u p.1)).sum := by
    congr 1; apply List.map_congr_left; intro p _; simp [entT, forceInt_eq]
  rw [e', ← e, rhoAct]
  apply sum_le_sum
  intro w _
  by_cases adj : G.Adj u w
  · have a : ar G u w = 1 := by simp [ar, adj]
    have t := tdef_ge_pen G red blue adj
    rw [count_eq G cls hnd hmem hcnt (G.ne_of_adj adj)] at t
    have t0 := tdef_nonneg G red blue u w
    rw [a, one_mul]
    exact max_le t0 t
  · have a : ar G u w = 0 := by simp [ar, adj]
    rw [a, zero_mul]
    exact tdef_nonneg G red blue u w


omit [Cell] in
theorem lsum_lin {β : Type*} (l : List β) (c d : ℤ) (f g : β → ℤ) :
    (l.map (fun p => c * f p - d * g p)).sum = c * (l.map f).sum - d * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem entT_fst (a : ℤ) (p : ℤ × ℤ) :
    (entT cls a p).2.1 = max 0 ((CR : ℤ) - cntT cls a p.1) ∧ (entT cls a p).2.2 = p.1 := by
  simp [entT, forceInt_eq]

include hnd hmem hcnt in
/-- `ρ_u = B - 2 ∑ j_p d_p`. -/
theorem rho_cls (u : Fin Cell.N) :
    rhoAct G u = Fd (degR G u) + Stot cls - 2 * (cls.map (fun p => p.1 * jv G u p.1)).sum := by
  have hN : (Fintype.card (Fin Cell.N) : ℤ) = NV := by simp [NV]
  rw [rho_deg G hN, Stot_eq G cls hnd hmem hcnt, jv_sum G cls hnd hmem u (fun d => d)]

include hnd hmem in
theorem jv_total (u : Fin Cell.N) : (cls.map (fun p => jv G u p.1)).sum = degR G u := by
  have := jv_sum G cls hnd hmem u (fun _ => 1)
  simp only [mul_one, one_mul] at this
  rw [← this]; rfl

include hnd hmem hcnt red blue in
/-- The lower bound. -/
theorem lo_le_rho (K : ℕ) (hK : 0 < K) (u : Fin Cell.N) :
    loT K (Fd (degR G u) + Stot cls) (degR G u) (rowT cls (degR G u)) ≤ rhoAct G u := by
  set a := degR G u
  set B := Fd a + Stot cls
  set T := (cls.map (fun p => p.1 * jv G u p.1)).sum
  set r := rhoAct G u
  have hr : r = B - 2 * T := rho_cls G cls hnd hmem hcnt u
  have r0 : 0 ≤ r := rhoAct_nonneg G red blue u
  have hP := pen_le_rho G cls hnd hmem hcnt red blue u
  have hJ := jv_total G cls hnd hmem u
  have caps : ∀ p ∈ cls, 0 ≤ jv G u p.1 ∧ jv G u p.1 ≤ (entT cls a p).1 :=
    fun p hp => ⟨jv_nonneg G u p.1, jv_le_cap G cls hnd hmem hcnt red blue u p hp⟩
  have Kz : (0 : ℤ) < K := by exact_mod_cast hK
  have cand : ∀ y ∈ List.range (K + 1), ∀ e ∈ rowT cls a,
      (((K : ℤ) - y) * B + wY K y e * a + boxR (rowT cls a) (wY K y) (wY K y e) + K - 1) / K ≤ r := by
    intro y hy e _
    have hy' : (y : ℤ) ≤ K := by have := List.mem_range.mp hy; omega
    set sv := wY K y e
    have bx := box_le cls (fun p => jv G u p.1) (fun p => (entT cls a p).1) (fun p => wY K y (entT cls a p)) sv caps
    have e1 : boxR (rowT cls a) (wY K y) sv = (cls.map (fun p => (entT cls a p).1 * min (wY K y (entT cls a p) - sv) 0)).sum := by
      simp [boxR, rowT, List.map_map, Function.comp_def]
    have e2 : (cls.map (fun p => jv G u p.1 * wY K y (entT cls a p))).sum =
        (y : ℤ) * (cls.map (fun p => (entT cls a p).2.1 * jv G u p.1)).sum - 2 * ((K : ℤ) - y) * T := by
      have : ∀ p ∈ cls, jv G u p.1 * wY K y (entT cls a p) =
          (y : ℤ) * ((entT cls a p).2.1 * jv G u p.1) - 2 * ((K : ℤ) - y) * (p.1 * jv G u p.1) := by
        intro p _; rw [wY, (entT_fst cls a p).2]; ring
      rw [List.map_congr_left this, lsum_lin]
    rw [hJ] at bx
    rw [e1]
    have yP : (y : ℤ) * (cls.map (fun p => (entT cls a p).2.1 * jv G u p.1)).sum ≤ (y : ℤ) * r :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    have key : ((K : ℤ) - y) * B + sv * a + (cls.map (fun p => (entT cls a p).1 * min (wY K y (entT cls a p) - sv) 0)).sum
        ≤ (K : ℤ) * r := by
      have : (K : ℤ) * r = y * r + (K - y) * (B - 2 * T) := by rw [hr]; ring
      rw [this]; nlinarith
    have := (Int.ediv_lt_iff_lt_mul Kz).mpr (show ((K : ℤ) - y) * B + sv * a +
      (cls.map (fun p => (entT cls a p).1 * min (wY K y (entT cls a p) - sv) 0)).sum + K - 1 < (r + 1) * K by nlinarith)
    omega
  have mx : maxL ((List.range (K + 1)).flatMap (fun (y : ℕ) => (rowT cls a).map (fun e =>
      (((K : ℤ) - y) * B + wY K y e * a + boxR (rowT cls a) (wY K y) (wY K y e) + K - 1) / K))) ≤ r := by
    apply maxL_le' _ _ _ r0
    intro x hx
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact cand y hy e he
  simp only [loT]
  have m0 := max_le r0 mx
  split_ifs with hpar
  · exact m0
  · rw [hr] at m0 ⊢; omega

include hnd hmem hcnt in
/-- The upper bounds. -/
theorem rho_le_hi (u : Fin Cell.N) (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (e : ℤ × ℤ × ℤ) :
    rhoAct G u ≤ Fd (degR G u) + Stot cls - 2 * (e.2.2 * degR G u + boxR (rowT cls (degR G u)) (fun x => x.2.2) e.2.2) := by
  set a := degR G u
  have hr := rho_cls G cls hnd hmem hcnt u
  have hJ := jv_total G cls hnd hmem u
  have caps : ∀ p ∈ cls, 0 ≤ jv G u p.1 ∧ jv G u p.1 ≤ (entT cls a p).1 :=
    fun p hp => ⟨jv_nonneg G u p.1, jv_le_cap G cls hnd hmem hcnt red blue u p hp⟩
  have bx := box_le cls (fun p => jv G u p.1) (fun p => (entT cls a p).1) (fun p => p.1) e.2.2 caps
  have e1 : boxR (rowT cls a) (fun x => x.2.2) e.2.2 = (cls.map (fun p => (entT cls a p).1 * min (p.1 - e.2.2) 0)).sum := by
    simp only [boxR, rowT, List.map_map, Function.comp_def]
    congr 1; apply List.map_congr_left; intro p _; rw [(entT_fst cls a p).2]
  have e2 : (cls.map (fun p => jv G u p.1 * p.1)).sum = (cls.map (fun p => p.1 * jv G u p.1)).sum := by
    congr 1; apply List.map_congr_left; intro p _; ring
  rw [hJ, e2] at bx
  rw [e1, hr]
  linarith

include hnd hmem hcnt in
theorem tot_eq : ∑ u, rhoAct G u = totT cls := by
  have hN : (Fintype.card (Fin Cell.N) : ℤ) = NV := by simp [NV]
  simp only [rho_deg G hN, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have sw : ∑ u, ∑ w, ar G u w * degR G w = ∑ w, degR G w * degR G w := by
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [← sum_mul, mul_comm]
    congr 1
    simp only [degR]
    exact sum_congr rfl (fun u _ => ar_symm G u w)
  rw [sw, Stot_eq G cls hnd hmem hcnt]
  have := wfiber1 G cls hnd hmem hcnt (fun d => Fd d + Stot cls - 2 * d ^ 2)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at this
  rw [totT]
  have e : (cls.map (fun p => p.2 * (Fd p.1 + Stot cls) - 2 * p.2 * p.1 ^ 2)).sum =
      (cls.map (fun p => p.2 * (Fd p.1 + Stot cls - 2 * p.1 ^ 2))).sum := by
    congr 1; apply List.map_congr_left; intro p _; ring
  rw [e, ← this, ← Stot_eq G cls hnd hmem hcnt]
  simp only [sum_const, card_univ, nsmul_eq_mul, sq]

theorem triGo_sound (K : ℕ) (S tot : ℤ) : ∀ (ps : List (ℤ × ℤ)) (need : ℤ), triGo K cls S tot ps need = true →
    (∃ p ∈ ps, badT (Fd p.1 + S) p.1 (loT K (Fd p.1 + S) p.1 (rowT cls p.1)) (rowT cls p.1) = true) ∨
      tot < need + (ps.map (fun p => p.2 * loT K (Fd p.1 + S) p.1 (rowT cls p.1))).sum
  | [], need, h => by simp only [triGo, decide_eq_true_eq] at h; right; simpa using h
  | p :: ps, need, h => by
    simp only [triGo, forceTrips_eq, forceInt_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl ⟨p, by simp, h⟩
    · rcases triGo_sound K S tot ps _ h with ⟨q, hq, hb⟩ | hlt
      · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hb⟩
      · right; simp only [List.map_cons, List.sum_cons]; linarith

include red blue in
/-- No graph has the degree classes `cls` if `triCheck` accepts them. -/
theorem triCheck_sound (K : ℕ) (h : triCheck K cls = true) (hmem : ∀ u, degR G u ∈ cls.map Prod.fst)
    (hcnt : ∀ p ∈ cls, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2) : False := by
  simp only [triCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, forceInt_eq] at h
  obtain ⟨⟨⟨hK, hnd⟩, hpos⟩, hgo⟩ := h
  rcases triGo_sound cls K _ _ cls 0 hgo with ⟨p, hp, hb⟩ | hlt
  · obtain ⟨u, hu⟩ : ∃ u, degR G u = p.1 := by
      by_contra hne
      push Not at hne
      have := hcnt p hp
      simp only [hne, ↓reduceIte, sum_const_zero] at this
      have := hpos p hp
      omega
    simp only [badT, List.any_eq_true, decide_eq_true_eq] at hb
    obtain ⟨e, _, he⟩ := hb
    have lo := lo_le_rho G cls hnd hmem hcnt red blue K hK u
    have hi := rho_le_hi G cls hnd hmem hcnt u red blue e
    rw [hu] at lo hi
    linarith
  · have s := sum_le_sum (fun u (_ : u ∈ univ) => lo_le_rho G cls hnd hmem hcnt red blue K hK u)
    rw [tot_eq G cls hnd hmem hcnt, wfiber1 G cls hnd hmem hcnt (fun d => loT K (Fd d + Stot cls) d (rowT cls d))] at s
    linarith

omit [Cell] in
theorem loT_zero {K : ℕ} {B a : ℤ} {row : List (ℤ × ℤ × ℤ)} (h : loT K B a row = 0) : B % 2 = 0 := by
  simp only [loT] at h
  split_ifs at h with hp <;> omega

include hnd hmem hcnt red blue in
/-- With lower bound `0` for the class `d0`, the vertices of degree `d0` that are not tight are at most half the
slack `∑ ρ - ∑ lo`. -/
theorem tight_lower (K : ℕ) (hK : 0 < K) (d0 : ℤ) (h0 : loOf K cls d0 = 0) :
    2 * ((∑ u, (if degR G u = d0 then (1 : ℤ) else 0)) - ∑ u, (if Tight G d0 u then (1 : ℤ) else 0)) ≤
      totT cls - (cls.map (fun p => p.2 * loOf K cls p.1)).sum := by
  have pt : ∀ u, loOf K cls (degR G u) + 2 * ((if degR G u = d0 then (1 : ℤ) else 0) - (if Tight G d0 u then 1 else 0))
      ≤ rhoAct G u := by
    intro u
    have lo := lo_le_rho G cls hnd hmem hcnt red blue K hK u
    by_cases tu : Tight G d0 u
    · have d : degR G u = d0 := tu.1
      simp only [d, tu, ↓reduceIte, sub_self, mul_zero, add_zero]
      rw [← d]; exact lo
    by_cases d : degR G u = d0
    · simp only [d, tu, ↓reduceIte, sub_zero, mul_one]
      have hB := loT_zero h0
      have hr := rho_cls G cls hnd hmem hcnt u
      rw [d] at hr
      have r0 := rhoAct_nonneg G red blue u
      have rne : rhoAct G u ≠ 0 := fun e => tu ⟨d, e⟩
      rw [h0]
      omega
    · simp only [d, tu, ↓reduceIte, sub_self, mul_zero, add_zero]
      exact lo
  have s := sum_le_sum (fun u (_ : u ∈ univ) => pt u)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, tot_eq G cls hnd hmem hcnt] at s
  have e := wfiber1 G cls hnd hmem hcnt (fun d => loOf K cls d)
  simp only [loOf] at e s ⊢
  linarith

end Sound

/-! ## Degree histograms -/

/-- The classes of a histogram satisfy the hypotheses of `triCheck_sound`. -/
theorem clsOf_mem (vals hv : List ℕ) (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ∈ vals)
    (hcount : ∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = hv.getD i 0) :
    (∀ u, degR G u ∈ (clsOf vals hv).map Prod.fst) ∧
      ∀ p ∈ clsOf vals hv, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2 := by
  have cnt : ∀ i < vals.length, ∑ u, (if degR G u = (vals.getD i 0 : ℤ) then (1 : ℤ) else 0) = (hv.getD i 0 : ℤ) := by
    intro i hi
    rw [← hcount i hi, card_filter]
    push_cast
    apply sum_congr rfl
    intro u _
    rw [degree_card]
    simp only [Nat.cast_inj]
  refine ⟨fun u => ?_, fun p hp => ?_⟩
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (hdeg u)
    have gd : vals.getD i 0 = G.degree u := by simp [List.getD, List.getElem?_eq_getElem hi, e]
    have pos : 0 < hv.getD i 0 := by
      rw [← hcount i hi]
      exact card_pos.mpr ⟨u, by simp [List.getElem?_eq_getElem hi, e]⟩
    simp only [clsOf, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨((vals.getD i 0 : ℤ), (hv.getD i 0 : ℤ)), ⟨⟨i, hi, rfl⟩, ?_⟩, ?_⟩
    · show (0 : ℤ) < (hv.getD i 0 : ℤ); exact_mod_cast pos
    · show ((vals.getD i 0 : ℕ) : ℤ) = degR G u; rw [gd, degree_card]
  · simp only [clsOf, List.mem_filter, List.mem_map, List.mem_range] at hp
    obtain ⟨⟨i, hi, rfl⟩, _⟩ := hp
    exact cnt i hi

/-- A histogram whose classes `triCheck` accepts does not occur. -/
theorem noHist_of_tri (vals hv : List ℕ) (K : ℕ) (h : triCheck K (clsOf vals hv) = true) : NoHist vals hv := by
  intro G _ red blue hdeg hcount
  obtain ⟨hmem, hcnt⟩ := clsOf_mem vals hv G hdeg hcount
  exact triCheck_sound G (clsOf vals hv) red blue K h hmem hcnt

end LeapsInBounds.Proofs.BookRamseyGen
