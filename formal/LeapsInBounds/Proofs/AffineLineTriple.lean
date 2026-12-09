module

public import LeapsInBounds.Statements.LineArrangement
import LeapsInBounds.Proofs.AffineLineTriangle
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace LeapsInBounds.Proofs.AffineLineTriple

open LineArrangement

private noncomputable def value (l : Line) (p : ℝ × ℝ) : ℝ :=
  l.a * p.1 + l.b * p.2 - l.c

private theorem side_zero (l : Line) (p : ℝ × ℝ) : l.side p = 0 ↔ value l p = 0 :=
  sign_eq_zero_iff

private def det (l m : Line) : ℝ := l.a * m.b - m.a * l.b

private theorem det_ne_of_intersect (l m : Line) {z u : ℝ × ℝ}
    (hlz : value l z = 0) (hmz : value m z = 0)
    (hlu : value l u = 0) (hmu : value m u ≠ 0) : det l m ≠ 0 := by
  intro h
  have ha : l.a * (value m u - value m z) =
      m.a * (value l u - value l z) + det l m * (u.2 - z.2) := by
    unfold value det; ring
  have hb : l.b * (value m u - value m z) =
      m.b * (value l u - value l z) - det l m * (u.1 - z.1) := by
    unfold value det; ring
  simp [hlz, hmz, hlu, h, hmu] at ha hb
  exact l.nondegenerate.elim (fun h => h ha) (fun h => h hb)

private noncomputable def solve (l m : Line) (x y : ℝ) : ℝ × ℝ :=
  ((m.b * (x + l.c) - l.b * (y + m.c)) / det l m,
   (l.a * (y + m.c) - m.a * (x + l.c)) / det l m)

private theorem solve_left (l m : Line) (h : det l m ≠ 0) (x y : ℝ) :
    value l (solve l m x y) = x := by
  simp only [value, solve]
  field_simp
  unfold det
  ring

private theorem solve_right (l m : Line) (h : det l m ≠ 0) (x y : ℝ) :
    value m (solve l m x y) = y := by
  simp only [value, solve]
  field_simp
  unfold det
  ring

private theorem solve_values (l m : Line) (h : det l m ≠ 0) (p : ℝ × ℝ) :
    solve l m (value l p) (value m p) = p := by
  apply Prod.ext <;> simp only [solve, value] <;> field_simp <;> unfold det <;> ring

private theorem affine_third (l m k : Line) :
    ∃ a b c : ℝ, ∀ x y, value k (solve l m x y) = a * x + b * y + c := by
  refine ⟨(k.a * m.b - k.b * m.a) / det l m, (k.b * l.a - k.a * l.b) / det l m,
    value k (solve l m 0 0), ?_⟩
  intro x y
  unfold value solve
  ring

private theorem chart (A : Arrangement 3)
    (hm : ∃ p, (A.line 0).side p = 0 ∧ (A.line 1).side p = 0) :
    ∃ a b c : ℝ, (∀ p, value (A.line 2) p =
      a * value (A.line 0) p + b * value (A.line 1) p + c) ∧
      A.covectors = Set.range (fun p : ℝ × ℝ =>
      ![SignType.sign p.1, SignType.sign p.2, SignType.sign (a * p.1 + b * p.2 + c)]) := by
  obtain ⟨z, hz₀, hz₁⟩ := hm
  obtain ⟨u, hu₀, hu₁⟩ := A.distinct 0 1 (by decide)
  simp only [ne_eq, side_zero] at hz₀ hz₁ hu₀ hu₁
  have hd := det_ne_of_intersect _ _ hz₀ hz₁ hu₀ hu₁
  obtain ⟨a, b, c, H⟩ := affine_third (A.line 0) (A.line 1) (A.line 2)
  refine ⟨a, b, c, fun p => ?_, ?_⟩
  · simpa only [solve_values _ _ hd p] using H (value (A.line 0) p) (value (A.line 1) p)
  have hs (x y : ℝ) :
      (fun i => (A.line i).side (solve (A.line 0) (A.line 1) x y)) =
        ![SignType.sign x, SignType.sign y, SignType.sign (a * x + b * y + c)] := by
    funext i
    fin_cases i
    · exact congrArg SignType.sign (solve_left _ _ hd _ _)
    · exact congrArg SignType.sign (solve_right _ _ hd _ _)
    · exact congrArg SignType.sign (H x y)
  ext w
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨(value (A.line 0) p, value (A.line 1) p), ?_⟩
    simpa only [solve_values _ _ hd p] using
      (hs (value (A.line 0) p) (value (A.line 1) p)).symm
  · rintro ⟨p, rfl⟩
    exact ⟨solve _ _ p.1 p.2, hs p.1 p.2⟩

/-- In coordinates given by two intersecting lines, every third affine equation is affine in
the two coordinates. This parametrizes all covectors, including boundary points. -/
public theorem covectors_chart (A : Arrangement 3)
    (hm : ∃ p, (A.line 0).side p = 0 ∧ (A.line 1).side p = 0) :
    ∃ a b c : ℝ, A.covectors = Set.range (fun p : ℝ × ℝ =>
      ![SignType.sign p.1, SignType.sign p.2, SignType.sign (a * p.1 + b * p.2 + c)]) := by
  obtain ⟨a, b, c, _, hr⟩ := chart A hm
  exact ⟨a, b, c, hr⟩

/-- For a pencil of three distinct lines the normalized covectors are the signs of
`x`, `y`, and `x+y`. The point where the three lines meet is included. -/
public theorem covectors_concurrent (A : Arrangement 3)
    (hc : ∃ p, ∀ i, (A.line i).side p = 0) :
    ∃ e : Fin 3 → SignType, (∀ i, e i ≠ 0) ∧ A.covectors =
      Set.range (fun p : ℝ × ℝ => fun i =>
        e i * SignType.sign (![p.1, p.2, p.1 + p.2] i)) := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨a, b, c, H, hr⟩ := chart A ⟨o, ho 0, ho 1⟩
  have ho' (i) := (side_zero _ _).mp (ho i)
  have hc' : c = 0 := by simpa [ho'] using (H o).symm
  subst c
  obtain ⟨u, hu₁, hu₂⟩ := A.distinct 1 2 (by decide)
  obtain ⟨v, hv₀, hv₂⟩ := A.distinct 0 2 (by decide)
  simp only [ne_eq, side_zero] at hu₁ hu₂ hv₀ hv₂
  have ha : a ≠ 0 := fun h => hu₂ (by simpa [h, hu₁] using H u)
  have hb : b ≠ 0 := fun h => hv₂ (by simpa [h, hv₀] using H v)
  let e : Fin 3 → SignType := ![SignType.sign (1/a), SignType.sign (1/b), 1]
  refine ⟨e, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact sign_ne_zero.mpr (one_div_ne_zero ha)
    · exact sign_ne_zero.mpr (one_div_ne_zero hb)
    · exact one_ne_zero
  · rw [hr]
    ext z
    constructor
    · rintro ⟨⟨x,y⟩, rfl⟩
      refine ⟨(a*x, b*y), funext fun i => ?_⟩
      fin_cases i <;> simp [e, ← sign_mul, ha, hb]
    · rintro ⟨⟨x,y⟩, rfl⟩
      refine ⟨((1/a)*x, (1/b)*y), funext fun i => ?_⟩
      fin_cases i <;> simp [e, ← sign_mul, ha, hb]

/-- Two parallel lines and a transversal have normalized signs `x, y, 1-y`,
where the two parameters vary independently. -/
public theorem covectors_transversal (A : Arrangement 3)
    (hm : ∃ p, (A.line 0).side p = 0 ∧ (A.line 1).side p = 0)
    (hp : ¬∃ p, (A.line 1).side p = 0 ∧ (A.line 2).side p = 0) :
    ∃ e : Fin 3 → SignType, (∀ i, e i ≠ 0) ∧ A.covectors =
      Set.range (fun p : ℝ × ℝ => fun i =>
        e i * SignType.sign (![p.1, p.2, 1 - p.2] i)) := by
  obtain ⟨a, b, c, H, hr⟩ := chart A hm
  have nz (x : ℝ) : a * x + c ≠ 0 := by
    intro h
    have mem : ![SignType.sign x, 0, 0] ∈ A.covectors := by
      rw [hr]
      exact ⟨(x,0), by simp [h]⟩
    obtain ⟨p, hcov⟩ := mem
    exact hp ⟨p, congrFun hcov 1, congrFun hcov 2⟩
  have hc : c ≠ 0 := by simpa using nz 0
  have ha : a = 0 := by
    by_contra hn
    exact nz (-c/a) (by field_simp; ring)
  subst a
  obtain ⟨p, hz, _⟩ := A.distinct 2 0 (by decide)
  have hb : b ≠ 0 := by
    intro hb
    have H' := H p
    rw [(side_zero _ _).mp hz] at H'
    exact hc (by simpa [hb] using H'.symm)
  let k := -c / b
  have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hb
  have hbk : b * k = -c := by unfold k; field_simp
  let e : Fin 3 → SignType := ![1, SignType.sign k, SignType.sign c]
  have transform (x y : ℝ) :
      ![SignType.sign x, SignType.sign (k*y), SignType.sign (0*x + b*(k*y) + c)] =
        (fun i => e i * SignType.sign (![x, y, 1-y] i)) := by
    funext i
    fin_cases i
    · simp [e]
    · simp [e, sign_mul]
    · have h : 0*x + b*(k*y) + c = c*(1-y) := by rw [← mul_assoc, hbk]; ring
      change SignType.sign (0*x + b*(k*y) + c) = SignType.sign c * SignType.sign (1-y)
      rw [h, sign_mul]
  refine ⟨e, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact one_ne_zero
    · exact sign_ne_zero.mpr hk
    · exact sign_ne_zero.mpr hc
  · rw [hr]
    ext z
    constructor
    · rintro ⟨⟨x,y⟩, rfl⟩
      refine ⟨(x,y/k), ?_⟩
      simpa only [← mul_div_assoc, mul_div_cancel_left₀ _ hk] using (transform x (y/k)).symm
    · rintro ⟨⟨x,y⟩, rfl⟩
      exact ⟨(x,k*y), transform x y⟩

private theorem value_surj (l : Line) : Function.Surjective (value l) := by
  intro t
  rcases l.nondegenerate with ha | hb
  · refine ⟨((t + l.c) / l.a, 0), ?_⟩
    simp [value, ← mul_div_assoc, ha]
  · refine ⟨(0, (t + l.c) / l.b), ?_⟩
    simp [value, ← mul_div_assoc, hb]

private theorem proportional (l m : Line) (h : det l m = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ m.a = k * l.a ∧ m.b = k * l.b := by
  change l.a * m.b - m.a * l.b = 0 at h
  suffices ∃ k : ℝ, m.a = k * l.a ∧ m.b = k * l.b by
    obtain ⟨k, ha, hb⟩ := this
    refine ⟨k, ?_, ha, hb⟩
    rintro rfl
    simp only [zero_mul] at ha hb
    exact m.nondegenerate.elim (fun h => h ha) (fun h => h hb)
  rcases l.nondegenerate with ha | hb
  · refine ⟨m.a/l.a, by simp [ha], ?_⟩
    field_simp
    linear_combination h
  · refine ⟨m.b/l.b, ?_, by simp [hb]⟩
    field_simp
    linear_combination -h

/-- For three parallel lines the covectors are parametrized by a real coordinate
and three distinct thresholds, with one independent choice of orientation per line. -/
public theorem covectors_all_parallel (A : Arrangement 3)
    (hp : ∀ i j, i ≠ j → ¬∃ p, (A.line i).side p = 0 ∧ (A.line j).side p = 0) :
    ∃ r : Fin 3 → ℝ, Function.Injective r ∧ ∃ e : Fin 3 → SignType,
      (∀ i, e i ≠ 0) ∧ A.covectors =
        Set.range (fun (t : ℝ) i => e i * SignType.sign (t - r i)) := by
  classical
  let l := A.line 0
  have hd (i : Fin 3) : det l (A.line i) = 0 := by
    by_cases hi : i = 0
    · subst i
      simp [det, l]
    · by_contra hn
      exact hp 0 i (Ne.symm hi) ⟨solve l (A.line i) 0 0,
        (side_zero _ _).mpr (solve_left _ _ hn _ _),
        (side_zero _ _).mpr (solve_right _ _ hn _ _)⟩
  choose k hk ha hb using fun i => proportional l (A.line i) (hd i)
  let r (i : Fin 3) := (A.line i).c / k i - l.c
  have hval (p : ℝ × ℝ) (i : Fin 3) :
      value (A.line i) p = k i * (value l p - r i) := by
    simp only [value, ha i, hb i, r]
    field_simp [hk i]
    ring
  refine ⟨r, ?_, fun i => SignType.sign (k i), fun i => sign_ne_zero.mpr (hk i), ?_⟩
  · intro i j heq
    by_contra hij
    obtain ⟨p, ht⟩ := value_surj l (r i)
    apply hp i j hij
    refine ⟨p, (side_zero _ _).mpr ?_, (side_zero _ _).mpr ?_⟩ <;> simp [hval, ht, heq]
  · have hs (p : ℝ × ℝ) (i : Fin 3) :
        (A.line i).side p = SignType.sign (k i) * SignType.sign (value l p - r i) := by
      change SignType.sign (value _ _) = _
      rw [hval, sign_mul]
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨value l p, funext fun i => (hs p i).symm⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨p, rfl⟩ := value_surj l t
      exact ⟨p, funext (hs p)⟩

private theorem sign_eq_of_order {x y : ℝ} (hn : x < 0 ↔ y < 0) (hp : 0 < x ↔ 0 < y) :
    SignType.sign x = SignType.sign y := by simp [sign_apply, hn, hp]

private theorem match_thresholds (r s : Fin 3 → ℝ) (hr : StrictMono r) (hs : StrictMono s)
    (t : ℝ) : ∃ u : ℝ, ∀ i, SignType.sign (t - r i) = SignType.sign (u - s i) := by
  have hr₀ := hr (show (0 : Fin 3) < 1 by decide)
  have hr₁ := hr (show (1 : Fin 3) < 2 by decide)
  have hs₀ := hs (show (0 : Fin 3) < 1 by decide)
  have hs₁ := hs (show (1 : Fin 3) < 2 by decide)
  have cases₃ (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  refine if h₀ : t < r 0 then ⟨s 0 - 1, ?_⟩ else
    if h₁ : t ≤ r 0 then ⟨s 0, ?_⟩ else
    if h₂ : t < r 1 then ⟨(s 0 + s 1)/2, ?_⟩ else
    if h₃ : t ≤ r 1 then ⟨s 1, ?_⟩ else
    if h₄ : t < r 2 then ⟨(s 1 + s 2)/2, ?_⟩ else
    if h₅ : t ≤ r 2 then ⟨s 2, ?_⟩ else ⟨s 2 + 1, ?_⟩
  all_goals
    intro i
    rcases cases₃ i with rfl | rfl | rfl <;>
      apply sign_eq_of_order <;> constructor <;> intro H <;> linarith

private abbrev Signs := Fin 3 → SignType

private def twist (σ : Equiv.Perm (Fin 3)) (e w : Signs) (i : Fin 3) : SignType :=
  e i * w (σ i)

private def HasModel (A : Arrangement 3) (M : Set Signs) : Prop :=
  ∃ σ e, (∀ i, e i ≠ 0) ∧ A.covectors = twist σ e '' M

private noncomputable def indexValue (i : Fin 3) : ℝ := i.val

private noncomputable def parallelModel : Set Signs :=
  Set.range fun (t : ℝ) i => SignType.sign (t - indexValue i)

private noncomputable def concurrentModel : Set Signs :=
  Set.range fun (p : ℝ × ℝ) i => SignType.sign (![p.1, p.2, p.1 + p.2] i)

private noncomputable def transversalModel : Set Signs :=
  Set.range fun (p : ℝ × ℝ) i => SignType.sign (![p.1, p.2, 1 - p.2] i)

private noncomputable def triangleModel : Set Signs :=
  (fun (w : Fin 3 → ℝ) i => SignType.sign (w i)) '' {w | ∑ i, w i = 1}

private theorem parallel_model (A : Arrangement 3)
    (hp : ∀ i j, i ≠ j → ¬∃ p, (A.line i).side p = 0 ∧ (A.line j).side p = 0) :
    HasModel A parallelModel := by
  obtain ⟨r, hr, e, he, hc⟩ := covectors_all_parallel A hp
  let σ := Tuple.sort r
  have hr' : StrictMono (r ∘ σ) :=
    (Tuple.monotone_sort r).strictMono_of_injective (hr.comp σ.injective)
  have hi : StrictMono indexValue := by
    intro i j h
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from h)
  refine ⟨σ.symm, e, he, ?_⟩
  rw [hc, parallelModel, ← Set.range_comp']
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := match_thresholds _ _ hr' hi t
    refine ⟨u, funext fun i => ?_⟩
    simp only [twist, ← hu, Function.comp_apply, Equiv.apply_symm_apply]
  · rintro ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := match_thresholds _ _ hi hr' t
    refine ⟨u, funext fun i => ?_⟩
    simp only [twist, hu, Function.comp_apply, Equiv.apply_symm_apply]

private theorem concurrent_model (A : Arrangement 3) (h : ∃ p, ∀ i, (A.line i).side p = 0) :
    HasModel A concurrentModel := by
  obtain ⟨e, he, hr⟩ := covectors_concurrent A h
  exact ⟨Equiv.refl _, e, he, by rw [hr, concurrentModel, ← Set.range_comp']; rfl⟩

private theorem transversal_model (A : Arrangement 3)
    (hm : ∃ p, (A.line 0).side p = 0 ∧ (A.line 1).side p = 0)
    (hp : ¬∃ p, (A.line 1).side p = 0 ∧ (A.line 2).side p = 0) :
    HasModel A transversalModel := by
  obtain ⟨e, he, hr⟩ := covectors_transversal A hm hp
  exact ⟨Equiv.refl _, e, he, by rw [hr, transversalModel, ← Set.range_comp']; rfl⟩

private theorem triangle_model (A : Arrangement 3) (h : A.IsGeneral) : HasModel A triangleModel := by
  obtain ⟨e, he, hr⟩ := AffineLineTriangle.covectors_barycentric A h
  exact ⟨Equiv.refl _, e, he, by rw [hr, triangleModel, Set.image_image]; rfl⟩

private theorem equivalent_of_model {A B : Arrangement 3} {M : Set Signs}
    (hA : HasModel A M) (hB : HasModel B M) : Equivalent A B := by
  obtain ⟨σ, a, ha, eA⟩ := hA
  obtain ⟨τ, b, hb, eB⟩ := hB
  let π := τ.trans σ.symm
  refine ⟨π, fun i => b i * a (π i), fun i => mul_ne_zero (hb i) (ha _), ?_⟩
  rw [eA, eB, Set.image_image]
  congr 1
  funext w i
  have cancel (x y z : SignType) (hy : y ≠ 0) : x * z = (x*y)*(y*z) := by
    cases x <;> cases y <;> cases z <;> first | rfl | exact (hy rfl).elim
  simpa [twist, π] using cancel (b i) (a (π i)) (w (τ i)) (ha _)

private def relabel (A : Arrangement 3) (σ : Equiv.Perm (Fin 3)) : Arrangement 3 where
  line i := A.line (σ i)
  distinct i j h := A.distinct (σ i) (σ j) (σ.injective.ne h)

private theorem model_relabel {A : Arrangement 3} {M : Set Signs} (σ : Equiv.Perm (Fin 3))
    (h : HasModel (relabel A σ) M) : HasModel A M := by
  obtain ⟨τ, e, he, h⟩ := h
  have unlabel : A.covectors = (fun (w : Signs) i => w (σ.symm i)) '' (relabel A σ).covectors := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p,rfl⟩, funext fun i => by simp [relabel]⟩
    · rintro ⟨_, ⟨p,rfl⟩, rfl⟩
      exact ⟨p, funext fun i => by simp [relabel]⟩
  refine ⟨σ.symm.trans τ, fun i => e (σ.symm i), fun i => he _, ?_⟩
  rw [unlabel, h, Set.image_image]
  rfl

private def Meets (A : Arrangement 3) (i j : Fin 3) : Prop :=
  ∃ p, (A.line i).side p = 0 ∧ (A.line j).side p = 0

private theorem meet_symm {A : Arrangement 3} {i j : Fin 3} (h : Meets A i j) : Meets A j i := by
  obtain ⟨p, h₁, h₂⟩ := h
  exact ⟨p,h₂,h₁⟩

private theorem meets_all (A : Arrangement 3)
    (h₀₁ : Meets A 0 1) (h₀₂ : Meets A 0 2) (h₁₂ : Meets A 1 2) :
    ∀ i j, i ≠ j → Meets A i j := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | assumption | apply meet_symm; assumption

private theorem meets_none (A : Arrangement 3)
    (h₀₁ : ¬Meets A 0 1) (h₀₂ : ¬Meets A 0 2) (h₁₂ : ¬Meets A 1 2) :
    ∀ i j, i ≠ j → ¬Meets A i j := by
  intro i j h hm
  fin_cases i <;> fin_cases j <;>
    first | exact h rfl | exact h₀₁ hm | exact h₀₂ hm | exact h₁₂ hm |
      exact h₀₁ (meet_symm hm) | exact h₀₂ (meet_symm hm) | exact h₁₂ (meet_symm hm)

private theorem mixed_model (A : Arrangement 3) (i j k : Fin 3)
    (hσ : Function.Bijective ![i,j,k]) (hm : Meets A i j) (hp : ¬ Meets A j k) :
    HasModel A transversalModel := by
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective ![i,j,k] hσ
  apply model_relabel σ
  exact transversal_model (relabel A σ) hm hp

private noncomputable def models : Fin 4 → Set Signs :=
  ![parallelModel, transversalModel, concurrentModel, triangleModel]

private theorem classify (A : Arrangement 3) : ∃ k, HasModel A (models k) := by
  classical
  by_cases a : Meets A 0 1 <;> by_cases b : Meets A 0 2 <;> by_cases c : Meets A 1 2
  · have hall := meets_all A a b c
    by_cases hc : ∃ p, ∀ i, (A.line i).side p = 0
    · exact ⟨2, concurrent_model A hc⟩
    · refine ⟨3, triangle_model A ⟨hall, ?_⟩⟩
      rintro i j k hij hjk hik ⟨p, pi, pj, pk⟩
      apply hc
      refine ⟨p, fun q => ?_⟩
      have cases₃ : q = i ∨ q = j ∨ q = k := by omega
      rcases cases₃ with rfl | rfl | rfl <;> assumption
  · exact ⟨1, mixed_model A 0 1 2 (by decide) a c⟩
  · exact ⟨1, mixed_model A 1 0 2 (by decide) (meet_symm a) b⟩
  · exact ⟨1, mixed_model A 0 1 2 (by decide) a c⟩
  · exact ⟨1, mixed_model A 2 0 1 (by decide) (meet_symm b) a⟩
  · exact ⟨1, mixed_model A 0 2 1 (by decide) b (fun h => c (meet_symm h))⟩
  · exact ⟨1, mixed_model A 2 1 0 (by decide) (meet_symm c) (fun h => a (meet_symm h))⟩
  · exact ⟨0, parallel_model A (meets_none A a b c)⟩

/-- Every triple is a parallel family, a parallel pair with a transversal,
a concurrent pencil, or a triangle. -/
public theorem upper : UpperBound 3 4 := by
  classical
  intro A _
  choose k hk using fun i => classify (A i)
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by decide)
  exact ⟨i, j, hij, equivalent_of_model (hk i) (heq.symm ▸ hk j)⟩

end LeapsInBounds.Proofs.AffineLineTriple
