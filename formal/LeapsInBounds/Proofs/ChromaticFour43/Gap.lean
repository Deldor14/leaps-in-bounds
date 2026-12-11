module

public import LeapsInBounds.Proofs.ChromaticFour43.Geometry

/-! # Separation of the short same-color translates

The congruence and the length bound leave 24 nonzero lattice differences.
For each one a positive combination of Voronoi facet inequalities gives
a separating normal. All coordinates, lengths and comparisons are exact.
-/

@[expose] public noncomputable section

namespace LeapsInBounds.Proofs.ChromaticFour43

open scoped InnerProductSpace

def dot (p q : E) : ℝ := p 0*q 0 + p 1*q 1 + p 2*q 2 + p 3*q 3

theorem dot_inner (p q : E) : dot p q = ⟪p,q⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp [dot,mul_comm]

def Slabs (i : Site) (delta : E) : Prop :=
  ∀ u : Site, dot (center i - delta) (center u) ≤ dot (center u) (center u)

private theorem separate {delta : E} (n : E) (hd : ‖delta‖ = 16340)
    (M : ℝ) (hm : 0 ≤ M) (hn : dot n n ≤ M^2)
    (h : 16340*M < dot delta n) : False := by
  rw [dot_inner, real_inner_self_eq_norm_sq] at hn
  have hn' := (sq_le_sq₀ (norm_nonneg n) hm).mp hn
  rw [dot_inner] at h
  have hc := real_inner_le_norm delta n
  rw [hd] at hc
  linarith

private theorem separate0 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![-3, -3, 1, 1] delta) : False := by
  let n : E := !₂[-5603908, -9084897, 620814, 1075243]
  apply separate n hd 10746195 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, -1, 0, 0]
  have h1 := h ![-1, -1, 1, 1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate1 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![-3, -1, -1, -2] delta) : False := by
  let n : E := !₂[-12467464, -11643401, 2222166, -10983557]
  apply separate n hd 20410365 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, -1, 0, 0]
  have h1 := h ![-1, 0, 0, -1]
  have h2 := h ![-1, 0, -1, -1]
  norm_num [dot,center,basis,n] at h0 h1 h2 ⊢
  linarith only [h0, h1, h2]

private theorem separate2 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![-3, 0, 1, 0] delta) : False := by
  let n : E := !₂[-10670034, 310514, 1241628, 0]
  apply separate n hd 10746520 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 0, 0, 0]
  have h1 := h ![-1, 0, 1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate3 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![-2, -3, 1, -1] delta) : False := by
  let n : E := !₂[3849254, -16618089, 10623462, -3567395]
  apply separate n hd 20409848 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, -1, 0, 0]
  have h1 := h ![-1, -1, 1, 0]
  have h2 := h ![-1, -1, 0, -1]
  norm_num [dot,center,basis,n] at h0 h1 h2 ⊢
  linarith only [h0, h1, h2]

private theorem separate4 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![-2, -2, 3, 1] delta) : False := by
  let n : E := !₂[-688316, -2461679, 6318378, 894361]
  apply separate n hd 6874259 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 1, 1]
  have h1 := h ![-1, -1, 1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate5 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![-2, 0, 1, -2] delta) : False := by
  let n : E := !₂[-2476318, -635222, 3933756, -5024500]
  apply separate n hd 6874278 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 1, 0]
  have h1 := h ![-1, 0, 0, -1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate6 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![-1, -1, -2, 0] delta) : False := by
  let n : E := !₂[-1052600, -1108660, -2320800, 0]
  apply separate n hd 2779066 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, -1, 0, 0]
  have h1 := h ![0, 0, -1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate7 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![-1, 0, 0, 2] delta) : False := by
  let n : E := !₂[-1486400, 357400, -1160400, 2009800]
  apply separate n hd 2779019 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 0, 0, 0]
  have h1 := h ![0, 0, 0, 1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate8 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![-1, 2, -2, -1] delta) : False := by
  let n : E := !₂[-16316718, 4974688, -8401296, -7416162]
  apply separate n hd 20409901 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![-1, 0, 0, 0]
  have h1 := h ![0, 1, -1, -1]
  have h2 := h ![0, 1, -1, 0]
  norm_num [dot,center,basis,n] at h0 h1 h2 ⊢
  linarith only [h0, h1, h2]

private theorem separate9 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![0, -3, 0, 1] delta) : False := by
  let n : E := !₂[5066126, -9395411, -620814, 1075243]
  apply separate n hd 10746206 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, -1, 0, 0]
  have h1 := h ![0, -1, 0, 1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate10 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![0, -2, 2, 3] delta) : False := by
  let n : E := !₂[1788002, -1826457, 2384622, 5918861]
  apply separate n hd 6874027 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 0, 1]
  have h1 := h ![0, -1, 1, 1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate11 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![0, -1, -2, -2] delta) : False := by
  let n : E := !₂[433800, -1466060, -1160400, -2009800]
  apply separate n hd 2779090 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, -1, 0, 0]
  have h1 := h ![0, 0, -1, -1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate12 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![0, 1, 2, 2] delta) : False := by
  let n : E := !₂[-433800, 1466060, 1160400, 2009800]
  apply separate n hd 2779090 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 1, 0, 0]
  have h1 := h ![0, 0, 1, 1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate13 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![0, 2, -2, -3] delta) : False := by
  let n : E := !₂[-1788002, 1826457, -2384622, -5918861]
  apply separate n hd 6874027 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, 0, -1]
  have h1 := h ![0, 1, -1, -1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate14 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![0, 3, 0, -1] delta) : False := by
  let n : E := !₂[-5066126, 9395411, 620814, -1075243]
  apply separate n hd 10746206 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 1, 0, 0]
  have h1 := h ![0, 1, 0, -1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate15 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![1, -2, 2, 1] delta) : False := by
  let n : E := !₂[16316718, -4974688, 8401296, 7416162]
  apply separate n hd 20409901 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 0, 0, 0]
  have h1 := h ![0, -1, 1, 1]
  have h2 := h ![0, -1, 1, 0]
  norm_num [dot,center,basis,n] at h0 h1 h2 ⊢
  linarith only [h0, h1, h2]

private theorem separate16 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![1, 0, 0, -2] delta) : False := by
  let n : E := !₂[1486400, -357400, 1160400, -2009800]
  apply separate n hd 2779019 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 0, 0, 0]
  have h1 := h ![0, 0, 0, -1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate17 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![1, 1, 2, 0] delta) : False := by
  let n : E := !₂[1052600, 1108660, 2320800, 0]
  apply separate n hd 2779066 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 1, 0, 0]
  have h1 := h ![0, 0, 1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate18 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![2, 0, -1, 2] delta) : False := by
  let n : E := !₂[2476318, 635222, -3933756, 5024500]
  apply separate n hd 6874278 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, -1, 0]
  have h1 := h ![1, 0, 0, 1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate19 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![2, 2, -3, -1] delta) : False := by
  let n : E := !₂[688316, 2461679, -6318378, -894361]
  apply separate n hd 6874259 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 0, -1, -1]
  have h1 := h ![1, 1, -1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate20 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![2, 3, -1, 1] delta) : False := by
  let n : E := !₂[-3849254, 16618089, -10623462, 3567395]
  apply separate n hd 20409848 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![0, 1, 0, 0]
  have h1 := h ![1, 1, -1, 0]
  have h2 := h ![1, 1, 0, 1]
  norm_num [dot,center,basis,n] at h0 h1 h2 ⊢
  linarith only [h0, h1, h2]

private theorem separate21 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![3, 0, -1, 0] delta) : False := by
  let n : E := !₂[10670034, -310514, -1241628, 0]
  apply separate n hd 10746520 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 0, 0, 0]
  have h1 := h ![1, 0, -1, 0]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

private theorem separate22 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![3, 1, 1, 2] delta) : False := by
  let n : E := !₂[12467464, 11643401, -2222166, 10983557]
  apply separate n hd 20410365 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 1, 0, 0]
  have h1 := h ![1, 0, 0, 1]
  have h2 := h ![1, 0, 1, 1]
  norm_num [dot,center,basis,n] at h0 h1 h2 ⊢
  linarith only [h0, h1, h2]

private theorem separate23 (delta : E) (hd : ‖delta‖ = 16340)
    (h : Slabs ![3, 3, -1, -1] delta) : False := by
  let n : E := !₂[5603908, 9084897, -620814, -1075243]
  apply separate n hd 10746195 (by norm_num) (by norm_num [dot,n])
  have h0 := h ![1, 1, 0, 0]
  have h1 := h ![1, 1, -1, -1]
  norm_num [dot,center,basis,n] at h0 h1 ⊢
  linarith only [h0, h1]

abbrev Index4 := ℤ × ℤ × ℤ × ℤ

def lengthSq (a b c d : ℤ) : ℤ :=
  (10000*a-5000*b+3738*c-4382*d)^2 + (8660*b+2902*c+1787*d)^2 +
    (11604*c-5802*d)^2 + (10049*d)^2

private def short : List Index4 :=
  [(0, 0, 0, 0),
   (-3, -3, 1, 1),
   (-3, -1, -1, -2),
   (-3, 0, 1, 0),
   (-2, -3, 1, -1),
   (-2, -2, 3, 1),
   (-2, 0, 1, -2),
   (-1, -1, -2, 0),
   (-1, 0, 0, 2),
   (-1, 2, -2, -1),
   (0, -3, 0, 1),
   (0, -2, 2, 3),
   (0, -1, -2, -2),
   (0, 1, 2, 2),
   (0, 2, -2, -3),
   (0, 3, 0, -1),
   (1, -2, 2, 1),
   (1, 0, 0, -2),
   (1, 1, 2, 0),
   (2, 0, -1, 2),
   (2, 2, -3, -1),
   (2, 3, -1, 1),
   (3, 0, -1, 0),
   (3, 1, 1, 2),
   (3, 3, -1, -1)]

private theorem short_box (a : Fin 17) (b : Fin 11) (c : Fin 9) (d : Fin 7) :
    let x := (a.val : ℤ)-8
    let y := (b.val : ℤ)-5
    let z := (c.val : ℤ)-4
    let t := (d.val : ℤ)-3
    (41*x+14*y+37*z-t)%43 = 0 → lengthSq x y z t ≤ 32660^2 → (x,y,z,t) ∈ short := by
  revert a b c d
  decide +kernel

theorem short_separation (a b c d : ℤ) (delta : E) (hd : ‖delta‖ = 16340)
    (ha : -8 ≤ a ∧ a ≤ 8) (hb : -5 ≤ b ∧ b ≤ 5)
    (hc : -4 ≤ c ∧ c ≤ 4) (ht : -3 ≤ d ∧ d ≤ 3)
    (cong : (41*a+14*b+37*c-d)%43 = 0) (hlen : lengthSq a b c d ≤ 32660^2)
    (slab : Slabs ![a,b,c,d] delta) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let ia : Fin 17 := ⟨(a+8).toNat,by omega⟩
  let ib : Fin 11 := ⟨(b+5).toNat,by omega⟩
  let ic : Fin 9 := ⟨(c+4).toNat,by omega⟩
  let id : Fin 7 := ⟨(d+3).toNat,by omega⟩
  have hs := short_box ia ib ic id
  dsimp only at hs
  have ea : (ia.val : ℤ)-8 = a := by dsimp [ia]; omega
  have eb : (ib.val : ℤ)-5 = b := by dsimp [ib]; omega
  have ec : (ic.val : ℤ)-4 = c := by dsimp [ic]; omega
  have ed : (id.val : ℤ)-3 = d := by dsimp [id]; omega
  rw [ea,eb,ec,ed] at hs
  have mem := hs cong hlen
  simp only [short,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simpa only [Prod.mk.injEq] using h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate0 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate1 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate2 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate3 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate4 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate5 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate6 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate7 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate8 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate9 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate10 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate11 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate12 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate13 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate14 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate15 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate16 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate17 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate18 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate19 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate20 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate21 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate22 delta hd slab).elim
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact (separate23 delta hd slab).elim
end LeapsInBounds.Proofs.ChromaticFour43
