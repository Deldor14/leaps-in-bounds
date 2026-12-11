module

public import LeapsInBounds.Statements.LineArrangement
import Mathlib.Tactic
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.Data.Fin.Tuple.Sort

/-!
# A finite encoding of an affine sweep

After shearing the plane, every line is a graph. Label the graphs in their
vertical order to the left of every crossing. A pair receives the rank of
its crossing abscissa, or a distinguished value when parallel. Equal ranks
retain simultaneous crossings, including multiple lines through a vertex.
-/

namespace LeapsInBounds.Proofs.AffineLineSweep

open LineArrangement Finset

private abbrev Pair (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

public structure Graphs (n : ℕ) where
  m : Fin n → ℝ
  b : Fin n → ℝ
  sorted : ∀ i j, i < j → m j < m i ∨ (m i = m j ∧ b i < b j)

@[expose] public def Graphs.y {n} (g : Graphs n) (i : Fin n) (x : ℝ) := g.m i*x + g.b i

private noncomputable def Graphs.root {n} (g : Graphs n) (p : Pair n) : ℝ :=
  (g.b p.1.2 - g.b p.1.1) / (g.m p.1.1 - g.m p.1.2)

private def Graphs.finite {n} (g : Graphs n) (p : Pair n) := g.m p.1.1 ≠ g.m p.1.2

private noncomputable def rank {I : Type*} [Fintype I] (v : I → ℝ) (i : I) : ℕ :=
  (univ.filter (fun j => v j < v i)).card

private theorem rank_lt {I : Type*} [Fintype I] (v : I → ℝ) (i j : I) :
    rank v i < rank v j ↔ v i < v j := by
  classical
  have mono {k l} (h : v k ≤ v l) : rank v k ≤ rank v l :=
    card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans_le h⟩)
  constructor
  · exact fun h => lt_of_not_ge (fun h' => (mono h').not_gt h)
  · intro h
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨(fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans h⟩),?_⟩
    intro he
    have mem : i ∈ univ.filter (fun k => v k < v j) := by simp [h]
    rw [← he] at mem
    simp at mem

private noncomputable def Graphs.code {n} (g : Graphs n) (p : Pair n) :
    Fin (Fintype.card (Pair n)+1) := by
  classical
  exact if g.finite p then ⟨rank g.root p, Nat.lt_succ_of_le (card_filter_le ..)⟩
    else Fin.last _

private theorem rank_small {I : Type*} [Fintype I] (v : I → ℝ) (i : I) :
    rank v i < Fintype.card I := by
  classical
  apply card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,fun h => by
    have hh : i ∈ univ.filter (fun j => v j < v i) := by rw [h]; exact mem_univ i
    simp at hh⟩

/-- A cut, including equality, can be transferred between two finite lists
of heights having the same weak order. -/
private theorem match_cut {I : Type*} [Fintype I] (f g : I → ℝ)
    (ord : ∀ i j, f i < f j ↔ g i < g j) (x : ℝ) :
    ∃ y : ℝ, (∀ i, f i < x ↔ g i < y) ∧ (∀ i, x < f i ↔ y < g i) := by
  classical
  by_cases eq : ∃ i, f i = x
  · obtain ⟨i,rfl⟩ := eq
    exact ⟨g i, fun j => ord j i, ord i⟩
  let L := (univ.filter (fun i => f i < x)).image g
  let U := (univ.filter (fun i => x < f i)).image g
  obtain ⟨y,ly,yu⟩ := L.exists_between' U (by
    rintro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact (ord i j).mp ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2))
  have below (i) (h : f i < x) : g i < y := ly _ (mem_image.mpr ⟨i,by simp [h],rfl⟩)
  have above (i) (h : x < f i) : y < g i := yu _ (mem_image.mpr ⟨i,by simp [h],rfl⟩)
  have hi (i) : f i < x ∨ x < f i := lt_or_gt_of_ne (fun h => eq ⟨i,h⟩)
  exact ⟨y,fun i => ⟨below i,fun h => (hi i).resolve_right (fun k => (above i k).not_gt h)⟩,
    fun i => ⟨above i,fun h => (hi i).resolve_left (fun k => (below i k).not_gt h)⟩⟩

@[expose] public noncomputable def Graphs.patterns {n} (g : Graphs n) : Set (Fin n → SignType) :=
  Set.range fun p : ℝ × ℝ => fun i => SignType.sign (p.2 - g.y i p.1)

private theorem eq_sign {a b : ℝ} (hl : a < 0 ↔ b < 0) (hr : 0 < a ↔ 0 < b) :
    SignType.sign a = SignType.sign b := by
  rcases lt_trichotomy a 0 with h|h|h
  · rw [sign_neg h, sign_neg (hl.mp h)]
  · have hb : b = 0 := by
      apply le_antisymm <;> apply le_of_not_gt
      · exact fun k => (hr.mpr k).ne' h
      · exact fun k => (hl.mpr k).ne h
    simp [h,hb]
  · rw [sign_pos h, sign_pos (hr.mp h)]

private theorem Graphs.cross_left {n} (g : Graphs n) (p : Pair n) (x : ℝ)
    (h : g.finite p) : g.y p.1.1 x < g.y p.1.2 x ↔ x < g.root p := by
  have hpos : 0 < g.m p.1.1 - g.m p.1.2 := sub_pos.mpr
    ((g.sorted _ _ p.2).resolve_right (fun hh => h hh.1))
  rw [Graphs.root, lt_div_iff₀ hpos]
  unfold Graphs.y
  constructor <;> intro H <;> linarith only [H]

private theorem Graphs.cross_right {n} (g : Graphs n) (p : Pair n) (x : ℝ)
    (h : g.finite p) : g.y p.1.2 x < g.y p.1.1 x ↔ g.root p < x := by
  have hpos : 0 < g.m p.1.1 - g.m p.1.2 := sub_pos.mpr
    ((g.sorted _ _ p.2).resolve_right (fun hh => h hh.1))
  rw [Graphs.root,div_lt_iff₀ hpos]
  unfold Graphs.y
  constructor <;> intro H <;> linarith only [H]

private theorem Graphs.parallel_lt {n} (g : Graphs n) (p : Pair n) (x : ℝ)
    (h : ¬g.finite p) : g.y p.1.1 x < g.y p.1.2 x := by
  have eq : g.m p.1.1 = g.m p.1.2 := not_ne_iff.mp h
  have hh := (g.sorted _ _ p.2).resolve_left (by rw [eq]; exact lt_irrefl _)
  simp [Graphs.y,eq,hh.2]

private theorem same_patterns {n} (g h : Graphs n) (hc : g.code = h.code) :
    g.patterns ⊆ h.patterns := by
  classical
  have finite (p : Pair n) : g.finite p ↔ h.finite p := by
    have H := congrArg Fin.val (congrFun hc p)
    by_cases gf : g.finite p <;> by_cases hf : h.finite p <;> simp [gf,hf,Graphs.code] at H ⊢
    · exact (rank_small g.root p).ne H
    · exact (rank_small h.root p).ne H.symm
  let I := {p : Pair n // g.finite p}
  have ranks (p : I) : rank g.root p = rank h.root p := by
    have H := congrArg Fin.val (congrFun hc p.val)
    simpa [Graphs.code,p.property,(finite p).mp p.property] using H
  rintro _ ⟨⟨x,y⟩,rfl⟩
  obtain ⟨x',below,above⟩ := match_cut (fun p : I => g.root p) (fun p : I => h.root p)
    (fun p q => by rw [← rank_lt,← rank_lt,ranks p,ranks q]) x
  have forward (p : Pair n) : (g.y p.1.1 x < g.y p.1.2 x ↔ h.y p.1.1 x' < h.y p.1.2 x') ∧
      (g.y p.1.2 x < g.y p.1.1 x ↔ h.y p.1.2 x' < h.y p.1.1 x') := by
    by_cases gf : g.finite p
    · have hf := (finite p).mp gf
      exact ⟨(g.cross_left p x gf).trans ((above ⟨p,gf⟩).trans (h.cross_left p x' hf).symm),
        (g.cross_right p x gf).trans ((below ⟨p,gf⟩).trans (h.cross_right p x' hf).symm)⟩
    · have hf := mt (finite p).mpr gf
      simp only [g.parallel_lt p x gf,h.parallel_lt p x' hf,
        (g.parallel_lt p x gf).not_gt,(h.parallel_lt p x' hf).not_gt]
      simp
  have ord (i j : Fin n) : g.y i x < g.y j x ↔ h.y i x' < h.y j x' := by
    rcases lt_trichotomy i j with ij|rfl|ji
    · exact (forward ⟨(i,j),ij⟩).1
    · simp
    · exact (forward ⟨(j,i),ji⟩).2
  obtain ⟨y',lo,hi⟩ := match_cut _ _ ord y
  refine ⟨(x',y'),funext fun i => ?_⟩
  apply eq_sign
  · simpa only [sub_neg] using (hi i).symm
  · simpa only [sub_pos] using (lo i).symm

@[expose] public def HasModel {n} (A : Arrangement n) (g : Graphs n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (e : Fin n → SignType), (∀ i, e i ≠ 0) ∧
    A.covectors = (fun (v : Fin n → SignType) i => e i * v (σ i)) '' g.patterns

public theorem model {n} (A : Arrangement n) : ∃ g, HasModel A g := by
  classical
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset
    (univ.image (fun i => -(A.line i).b/(A.line i).a))
  let D (i : Fin n) := (A.line i).a*k+(A.line i).b
  have hd (i) : D i ≠ 0 := by
    intro hz
    dsimp [D] at hz
    by_cases ha : (A.line i).a = 0
    · have hb := (A.line i).nondegenerate.resolve_left (not_not.mpr ha)
      apply hb
      simpa [ha] using hz
    · apply hk
      refine mem_image.mpr ⟨i,mem_univ _,?_⟩
      apply (div_eq_iff ha).mpr
      linarith only [hz]
  let m (i : Fin n) := -(A.line i).a / D i
  let b (i : Fin n) := (A.line i).c / D i
  let e (i : Fin n) := SignType.sign (D i)
  have he (i) : e i ≠ 0 := sign_ne_zero.mpr (hd i)
  have eval (i : Fin n) (p : ℝ × ℝ) : (A.line i).side p =
      e i * SignType.sign (p.2 - (m i * (p.1-k*p.2) + b i)) := by
    rw [Line.side, ← sign_mul]
    congr 1
    dsimp [m,b]
    field_simp [hd i]
    dsimp [D]
    ring
  have distinct (i j : Fin n) (hij : i ≠ j) (hm : m i = m j) : b i ≠ b j := by
    intro hb
    obtain ⟨p,hp,hq⟩ := A.distinct i j hij
    rw [eval, hm, hb] at hp
    rw [eval] at hq
    exact hq (mul_eq_zero_of_right _ ((mul_eq_zero.mp hp).resolve_left (he i)))
  let key (i : Fin n) := toLex (-m i,b i)
  let σ := Tuple.sort key
  let g : Graphs n := {
    m := m ∘ σ
    b := b ∘ σ
    sorted := by
      intro i j ij
      have hh := Prod.Lex.toLex_le_toLex.mp ((Tuple.monotone_sort key) ij.le)
      change -m (σ i) < -m (σ j) ∨ -m (σ i) = -m (σ j) ∧ b (σ i) ≤ b (σ j) at hh
      rcases hh with hh | ⟨hm,hb⟩
      · exact Or.inl (neg_lt_neg_iff.mp hh)
      · have hm' := neg_injective hm
        exact Or.inr ⟨hm',lt_of_le_of_ne hb (distinct _ _ (σ.injective.ne ij.ne) hm')⟩ }
  refine ⟨g,σ.symm,e,he,?_⟩
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    let q : ℝ × ℝ := (p.1-k*p.2,p.2)
    refine ⟨_,⟨q,rfl⟩,funext fun i => ?_⟩
    simpa [Graphs.y,g,q] using (eval i p).symm
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    refine ⟨(p.1+k*p.2,p.2),funext fun i => ?_⟩
    simpa [Graphs.y,g] using (eval i (p.1+k*p.2,p.2))

private theorem equivalent {n} {A B : Arrangement n} {g h : Graphs n}
    (a : HasModel A g) (b : HasModel B h) (eq : g.patterns = h.patterns) : Equivalent A B := by
  obtain ⟨σ,e,he,ea⟩ := a
  obtain ⟨τ,f,hf,eb⟩ := b
  let π := τ.trans σ.symm
  refine ⟨π, fun i => f i*e (π i), fun i => mul_ne_zero (hf i) (he _),?_⟩
  rw [ea,eb,eq,Set.image_image]
  congr 1
  funext v i
  have inv (x y z : SignType) (hy : y ≠ 0) : x*z=(x*y)*(y*z) := by
    cases x <;> cases y <;> cases z <;> first | rfl | exact (hy rfl).elim
  simpa [π] using inv (f i) (e (π i)) (v (τ i)) (he _)

/-- With `r` possible pairs there are at most `(r+1)^r` sweep codes. -/
public theorem sweep_upper (n : ℕ) {r : ℕ}
    (hr : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = r) :
    UpperBound n ((r+1)^r) := by
  classical
  intro A _
  choose g hg using fun i => model (A i)
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (g i).code) (by
    simp [Pair,hr])
  exact ⟨i,j,hij,equivalent (hg i) (hg j)
    (Set.Subset.antisymm (same_patterns _ _ eq) (same_patterns _ _ eq.symm))⟩

public theorem upper_ten : UpperBound 10 (46^45) := sweep_upper 10 (by decide)

end LeapsInBounds.Proofs.AffineLineSweep
