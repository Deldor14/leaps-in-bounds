module

public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push

/-!
# The degree window with divisibility (ChatGPT (GPT-6.2))

Let `G` have no red `B_m` (`¬ HasBook G m`) and no blue `B_n` (`¬ HasBook Gᶜ n`), with `m, n ≥ 1`, and fix a
vertex `v` with `S = N(v)`, `d = |S|`. For `x ∈ S` let `h_x = |N(x) ∩ S|` (local degree in `H = G[S]`).

* `hL_lt`: `h_x ≤ m - 1` (red book at the edge `x v`).
* `pair_ineq`: for nonadjacent `x ≠ y` in `S`, the vertices of `S \ {x, y}` adjacent to neither are common blue
  neighbours, so `d + c_H(x,y) ≤ 2 + (n - 1) + h_x + h_y`.
* `deg_le`: `d ≤ 2m + n - 1`.
* At `d = 2m + n - 1` (`local_eq`): every `h_x = m - 1` and nonadjacent pairs of `S` have no common neighbour in
  `S`. Then "equal or adjacent" is an equivalence relation on `S` whose classes (`cls`) are cliques of size `m`
  (`cls_clique`, `cls_card`), so `m ∣ d` (`deg_dvd`).
* Complement: `compl_deg_lt`: the blue degree is `< 2n + m - 1` when `n ∤ 2n + m - 1`.
* Cells: `window_3_11` (`4 ≤ d ≤ 15` at `(3,11,28)`), `window_3_10` (`4 ≤ d ≤ 15` at `(3,10,26)`), and
  `deg15_3_10`: at `(3,10,26)` a vertex of degree 15 has `H` a disjoint union of five triangles (`3 ∣ 15`, so
  divisibility does not exclude it).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.DegreeWindowDiv

open Finset LeapsInBounds.BookRamsey

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The local degree of `x` in `H = G[N(v)]`. -/
def hL (v x : V) : ℕ := #{w ∈ G.neighborFinset v | G.Adj x w}

/-- The number of common neighbours of `x, y` inside `N(v)`. -/
def cL (v x y : V) : ℕ := #{w ∈ G.neighborFinset v | G.Adj x w ∧ G.Adj y w}

/-- The class of `x` in `N(v)`: `x` and its local neighbours. -/
def cls (v x : V) : Finset V := {w ∈ G.neighborFinset v | w = x ∨ G.Adj x w}

omit [DecidableEq V] in
theorem hL_lt {m : ℕ} (red : ¬ HasBook G m) {v x : V} (hx : x ∈ G.neighborFinset v) : hL G v x < m := by
  by_contra h
  push Not at h
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq h
  apply red
  refine ⟨x, v, ((G.mem_neighborFinset v x).1 hx).symm, t, hc, fun w hw => ?_⟩
  have := ht hw
  simp only [mem_filter, SimpleGraph.mem_neighborFinset] at this
  exact ⟨this.2, this.1⟩

theorem blue_lt {n : ℕ} (blue : ¬ HasBook Gᶜ n) {v x y : V} (hxy : x ≠ y) (nxy : ¬ G.Adj x y) :
    #{w ∈ G.neighborFinset v | w ≠ x ∧ w ≠ y ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w} < n := by
  by_contra h
  push Not at h
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq h
  apply blue
  refine ⟨x, y, (SimpleGraph.compl_adj G x y).2 ⟨hxy, nxy⟩, t, hc, fun w hw => ?_⟩
  have := ht hw
  simp only [mem_filter] at this
  obtain ⟨_, wx, wy, ax, ay⟩ := this
  exact ⟨(SimpleGraph.compl_adj G x w).2 ⟨Ne.symm wx, ax⟩, (SimpleGraph.compl_adj G y w).2 ⟨Ne.symm wy, ay⟩⟩

omit [DecidableEq V] in
theorem card_S (v : V) : ((G.neighborFinset v).card : ℤ) = ∑ _w ∈ G.neighborFinset v, (1 : ℤ) := by simp

/-- `S` splits into `{x, y}`, the common blue neighbours, and the local neighbours of `x` or `y`. -/
theorem pair_count {v x y : V} (hx : x ∈ G.neighborFinset v) (hy : y ∈ G.neighborFinset v) (hxy : x ≠ y)
    (nxy : ¬ G.Adj x y) :
    ((G.neighborFinset v).card : ℤ) =
      2 + #{w ∈ G.neighborFinset v | w ≠ x ∧ w ≠ y ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w} + hL G v x + hL G v y -
        cL G v x y := by
  have nyx : ¬ G.Adj y x := fun h => nxy h.symm
  have pt : ∀ w ∈ G.neighborFinset v, (1 : ℤ) = (if w = x then 1 else 0) + (if w = y then 1 else 0) +
      (if w ≠ x ∧ w ≠ y ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w then 1 else 0) + (if G.Adj x w then 1 else 0) +
      (if G.Adj y w then 1 else 0) - (if G.Adj x w ∧ G.Adj y w then 1 else 0) := by
    intro w _
    by_cases h1 : w = x
    · rw [h1]; simp [hxy, nyx]
    by_cases h2 : w = y
    · rw [h2]; simp [Ne.symm hxy, nxy]
    by_cases h3 : G.Adj x w <;> by_cases h4 : G.Adj y w <;> simp [h1, h2, h3, h4]
  rw [card_S, sum_congr rfl pt]
  simp only [hL, cL, natCast_card_filter, sum_add_distrib, sum_sub_distrib, sum_ite_eq', hx, hy, ↓reduceIte]
  ring

theorem self_count {v x : V} (hx : x ∈ G.neighborFinset v) :
    ((G.neighborFinset v).card : ℤ) = 1 + hL G v x + #{w ∈ G.neighborFinset v | w ≠ x ∧ ¬ G.Adj x w} := by
  have pt : ∀ w ∈ G.neighborFinset v, (1 : ℤ) = (if w = x then 1 else 0) + (if G.Adj x w then 1 else 0) +
      (if w ≠ x ∧ ¬ G.Adj x w then 1 else 0) := by
    intro w _
    by_cases h1 : w = x
    · rw [h1]; simp
    by_cases h3 : G.Adj x w <;> simp [h1, h3]
  rw [card_S, sum_congr rfl pt]
  simp only [hL, natCast_card_filter, sum_add_distrib, sum_ite_eq', hx, ↓reduceIte]

theorem cls_count {v x : V} (hx : x ∈ G.neighborFinset v) : #(cls G v x) = hL G v x + 1 := by
  have pt : ∀ w ∈ G.neighborFinset v, (if w = x ∨ G.Adj x w then (1 : ℤ) else 0) =
      (if w = x then 1 else 0) + (if G.Adj x w then 1 else 0) := by
    intro w _
    by_cases h1 : w = x
    · rw [h1]; simp
    by_cases h3 : G.Adj x w <;> simp [h1, h3]
  have e : (#(cls G v x) : ℤ) = hL G v x + 1 := by
    simp only [cls, hL, natCast_card_filter]
    rw [sum_congr rfl pt, sum_add_distrib]
    simp only [sum_ite_eq', hx, ↓reduceIte]
    ring
  exact_mod_cast e

variable {G}

/-- The pair inequality: `d + c_H(x,y) ≤ 2 + (n - 1) + h_x + h_y` for nonadjacent `x ≠ y` in `N(v)`. -/
theorem pair_ineq {n : ℕ} (blue : ¬ HasBook Gᶜ n) {v x y : V} (hx : x ∈ G.neighborFinset v)
    (hy : y ∈ G.neighborFinset v) (hxy : x ≠ y) (nxy : ¬ G.Adj x y) :
    ((G.neighborFinset v).card : ℤ) + cL G v x y ≤ 1 + n + hL G v x + hL G v y := by
  have e := pair_count G hx hy hxy nxy
  have b := blue_lt G blue (v := v) hxy nxy
  omega

/-- The degree window: `d ≤ 2m + n - 1`. -/
theorem deg_le {m n : ℕ} (hm : 1 ≤ m) (red : ¬ HasBook G m) (blue : ¬ HasBook Gᶜ n) (v : V) :
    (G.neighborFinset v).card + 1 ≤ 2 * m + n := by
  by_cases hp : ∃ x ∈ G.neighborFinset v, ∃ y ∈ G.neighborFinset v, x ≠ y ∧ ¬ G.Adj x y
  · obtain ⟨x, hx, y, hy, hxy, nxy⟩ := hp
    have := pair_ineq blue hx hy hxy nxy
    have := hL_lt G red hx
    have := hL_lt G red hy
    omega
  · push Not at hp
    rcases (G.neighborFinset v).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, card_empty]; omega
    · have sub : (G.neighborFinset v).erase x ⊆ {w ∈ G.neighborFinset v | G.Adj x w} := by
        intro w hw
        obtain ⟨wx, hw⟩ := mem_erase.1 hw
        exact mem_filter.2 ⟨hw, hp x hx w hw (Ne.symm wx)⟩
      have := card_le_card sub
      rw [card_erase_of_mem hx] at this
      have := hL_lt G red hx
      simp only [hL] at this
      omega

/-- At `d = 2m + n - 1`: every local degree is `m - 1`, and nonadjacent pairs have no common local neighbour. -/
theorem local_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (red : ¬ HasBook G m) (blue : ¬ HasBook Gᶜ n) {v : V}
    (hd : (G.neighborFinset v).card + 1 = 2 * m + n) :
    (∀ x ∈ G.neighborFinset v, hL G v x + 1 = m) ∧
      (∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, x ≠ y → ¬ G.Adj x y → cL G v x y = 0) := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy nxy => ?_⟩
  · have sc := self_count G hx
    have hlt := hL_lt G red hx
    have pos : 0 < #{w ∈ G.neighborFinset v | w ≠ x ∧ ¬ G.Adj x w} := by omega
    obtain ⟨y, hy⟩ := card_pos.1 pos
    obtain ⟨hy, yx, nxy⟩ := mem_filter.1 hy
    have := pair_ineq blue hx hy (Ne.symm yx) nxy
    have := hL_lt G red hy
    omega
  · have := pair_ineq blue hx hy hxy nxy
    have := hL_lt G red hx
    have := hL_lt G red hy
    omega

/-- At `d = 2m + n - 1`, "equal or adjacent" is transitive on `N(v)`. -/
theorem trans_rel {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (red : ¬ HasBook G m) (blue : ¬ HasBook Gᶜ n) {v : V}
    (hd : (G.neighborFinset v).card + 1 = 2 * m + n) {a b c : V} (ha : a ∈ G.neighborFinset v)
    (hb : b ∈ G.neighborFinset v) (hc : c ∈ G.neighborFinset v) (hab : b = a ∨ G.Adj a b)
    (hbc : c = b ∨ G.Adj b c) : c = a ∨ G.Adj a c := by
  rcases hab with rfl | hab
  · exact hbc
  rcases hbc with rfl | hbc
  · exact Or.inr hab
  by_cases e : c = a
  · exact Or.inl e
  by_cases f : G.Adj a c
  · exact Or.inr f
  exfalso
  have z := (local_eq hm hn red blue hd).2 a ha c hc (Ne.symm e) f
  have : b ∈ ({w ∈ G.neighborFinset v | G.Adj a w ∧ G.Adj c w} : Finset V) :=
    mem_filter.2 ⟨hb, hab, hbc.symm⟩
  rw [cL, card_eq_zero] at z
  rw [z] at this
  simp at this

theorem cls_eq_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (red : ¬ HasBook G m) (blue : ¬ HasBook Gᶜ n) {v : V}
    (hd : (G.neighborFinset v).card + 1 = 2 * m + n) {x y : V} (hx : x ∈ G.neighborFinset v)
    (hy : y ∈ G.neighborFinset v) : cls G v y = cls G v x ↔ y ∈ cls G v x := by
  constructor
  · intro h; rw [← h]; exact mem_filter.2 ⟨hy, Or.inl rfl⟩
  · intro h
    have hyx : y = x ∨ G.Adj x y := (mem_filter.1 h).2
    have hxy : x = y ∨ G.Adj y x := by
      rcases hyx with e | e
      · exact Or.inl e.symm
      · exact Or.inr e.symm
    ext z
    simp only [cls, mem_filter]
    constructor
    · rintro ⟨hz, h⟩; exact ⟨hz, trans_rel hm hn red blue hd hx hy hz hyx h⟩
    · rintro ⟨hz, h⟩; exact ⟨hz, trans_rel hm hn red blue hd hy hx hz hxy h⟩

/-- At `d = 2m + n - 1` every class is a clique `K_m`. -/
theorem cls_clique {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (red : ¬ HasBook G m) (blue : ¬ HasBook Gᶜ n) {v : V}
    (hd : (G.neighborFinset v).card + 1 = 2 * m + n) {x : V} (hx : x ∈ G.neighborFinset v) :
    #(cls G v x) = m ∧ ∀ y ∈ cls G v x, ∀ z ∈ cls G v x, y ≠ z → G.Adj y z := by
  refine ⟨by rw [cls_count G hx]; exact (local_eq hm hn red blue hd).1 x hx, fun y hy z hz yz => ?_⟩
  have hy' := (mem_filter.1 hy).1
  have hz' := (mem_filter.1 hz).1
  have e := (cls_eq_iff hm hn red blue hd hx hy').2 hy
  rw [← e] at hz
  rcases (mem_filter.1 hz).2 with h | h
  · exact absurd h.symm yz
  · exact h

/-- At `d = 2m + n - 1`, `m ∣ d`. -/
theorem deg_dvd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (red : ¬ HasBook G m) (blue : ¬ HasBook Gᶜ n) {v : V}
    (hd : (G.neighborFinset v).card + 1 = 2 * m + n) : m ∣ (G.neighborFinset v).card := by
  have key := card_eq_sum_card_image (cls G v) (G.neighborFinset v)
  have fib : ∀ b ∈ (G.neighborFinset v).image (cls G v),
      #{a ∈ G.neighborFinset v | cls G v a = b} = m := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    have e : ({a ∈ G.neighborFinset v | cls G v a = cls G v x} : Finset V) = cls G v x := by
      ext a
      simp only [mem_filter]
      constructor
      · rintro ⟨ha, h⟩; exact (cls_eq_iff hm hn red blue hd hx ha).1 h
      · intro h
        have ha : a ∈ G.neighborFinset v := (mem_filter.1 h).1
        exact ⟨ha, (cls_eq_iff hm hn red blue hd hx ha).2 h⟩
    rw [e]
    exact (cls_clique hm hn red blue hd hx).1
  rw [sum_congr rfl fib, sum_const, smul_eq_mul] at key
  exact ⟨_, by rw [key, mul_comm]⟩

/-- The degree is below `2m + n - 1` when `m ∤ 2m + n - 1`. -/
theorem deg_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (red : ¬ HasBook G m) (blue : ¬ HasBook Gᶜ n) (v : V)
    (hnd : ¬ m ∣ 2 * m + n - 1) : G.degree v + 2 ≤ 2 * m + n := by
  rw [← G.card_neighborFinset_eq_degree]
  have le := deg_le hm red blue v
  by_contra h
  have hd : (G.neighborFinset v).card + 1 = 2 * m + n := by omega
  have := deg_dvd hm hn red blue hd
  rw [show (G.neighborFinset v).card = 2 * m + n - 1 by omega] at this
  exact hnd this

/-- The complement: the blue degree is below `2n + m - 1` when `n ∤ 2n + m - 1`. -/
theorem compl_deg_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (red : ¬ HasBook G m) (blue : ¬ HasBook Gᶜ n) (v : V)
    (hnd : ¬ n ∣ 2 * n + m - 1) : Gᶜ.degree v + 2 ≤ 2 * n + m := by
  have red' : ¬ HasBook Gᶜᶜ m := by rw [compl_compl]; exact red
  exact deg_lt hn hm blue red' v hnd

/-! ## The cells `(3,11,28)` and `(3,10,26)` -/

/-- `(3,11,28)`: every red degree lies in `4..15` (`16 = 2m + n - 1` with `3 ∤ 16`; blue degree
`24 = 2n + m - 1` with `11 ∤ 24`). -/
theorem window_3_11 (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj] (red : ¬ HasBook G 3)
    (blue : ¬ HasBook Gᶜ 11) (v : Fin 28) : 4 ≤ G.degree v ∧ G.degree v ≤ 15 := by
  have up := deg_lt (by norm_num) (by norm_num) red blue v (by decide)
  have lo := compl_deg_lt (by norm_num) (by norm_num) red blue v (by decide)
  rw [G.degree_compl, Fintype.card_fin] at lo
  have := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at this
  omega

/-- `(3,10,26)`: every red degree lies in `4..15`. The upper end `15 = 2m + n - 1` is not excluded (`3 ∣ 15`);
the lower end comes from the blue side (`22 = 2n + m - 1`, `10 ∤ 22`). -/
theorem window_3_10 (G : SimpleGraph (Fin 26)) [DecidableRel G.Adj] (red : ¬ HasBook G 3)
    (blue : ¬ HasBook Gᶜ 10) (v : Fin 26) : 4 ≤ G.degree v ∧ G.degree v ≤ 15 := by
  have up := deg_le (by norm_num) red blue v
  rw [G.card_neighborFinset_eq_degree] at up
  have lo := compl_deg_lt (by norm_num) (by norm_num) red blue v (by decide)
  rw [G.degree_compl, Fintype.card_fin] at lo
  have := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at this
  omega

/-- `(3,10,26)`, degree 15: `H = G[N(v)]` is five disjoint triangles. Every local degree is 2, the classes
(`cls`) are triangles, and nonadjacent local vertices have no common local neighbour. -/
theorem deg15_3_10 (G : SimpleGraph (Fin 26)) [DecidableRel G.Adj] (red : ¬ HasBook G 3)
    (blue : ¬ HasBook Gᶜ 10) {v : Fin 26} (hv : G.degree v = 15) :
    (∀ x ∈ G.neighborFinset v, hL G v x = 2) ∧
      (∀ x ∈ G.neighborFinset v, #(cls G v x) = 3 ∧ ∀ y ∈ cls G v x, ∀ z ∈ cls G v x, y ≠ z → G.Adj y z) ∧
      (∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, x ≠ y → ¬ G.Adj x y → cL G v x y = 0) ∧
      #((G.neighborFinset v).image (cls G v)) = 5 := by
  have hd : (G.neighborFinset v).card + 1 = 2 * 3 + 10 := by rw [G.card_neighborFinset_eq_degree, hv]
  have le := local_eq (by norm_num) (by norm_num) red blue hd
  refine ⟨fun x hx => by have := le.1 x hx; omega, fun x hx => cls_clique (by norm_num) (by norm_num) red blue hd hx,
    le.2, ?_⟩
  have key := card_eq_sum_card_image (cls G v) (G.neighborFinset v)
  have fib : ∀ b ∈ (G.neighborFinset v).image (cls G v), #{a ∈ G.neighborFinset v | cls G v a = b} = 3 := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    have e : ({a ∈ G.neighborFinset v | cls G v a = cls G v x} : Finset (Fin 26)) = cls G v x := by
      ext a
      simp only [mem_filter]
      constructor
      · rintro ⟨ha, h⟩; exact (cls_eq_iff (by norm_num) (by norm_num) red blue hd hx ha).1 h
      · intro h
        have ha : a ∈ G.neighborFinset v := (mem_filter.1 h).1
        exact ⟨ha, (cls_eq_iff (by norm_num) (by norm_num) red blue hd hx ha).2 h⟩
    rw [e]
    exact (cls_clique (by norm_num) (by norm_num) red blue hd hx).1
  rw [sum_congr rfl fib, sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree, hv] at key
  omega

end LeapsInBounds.Proofs.DegreeWindowDiv
