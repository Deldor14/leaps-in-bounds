module

public import LeapsInBounds.Statements.ChromaticNumberSpace
import LeapsInBounds.Proofs.ChromaticFour43.Cover
import LeapsInBounds.Proofs.ChromaticFour43.Gap

/-!
# A 43-coloring of four-dimensional Euclidean space

After L. L. Ivanov and N. V. Glushkova, *New upper bounds for the chromatic
numbers of Euclidean spaces*, arXiv:2609.20436, Theorem 3.1. We retain the
index-43 color congruence and replace their basis by integral coordinates
for which the covering and separation inequalities hold strictly around
the common scale 16340. The coloring uses any choice of a nearest site.
-/

namespace LeapsInBounds.Proofs.ChromaticNumberFour43

open ChromaticFour43

private theorem center_sub (s t : Site) : center (s-t) = center s-center t := by
  ext j
  fin_cases j <;> simp [center,basis] <;> ring

private theorem center_neg (s : Site) : center (-s) = -center s := by
  ext j
  fin_cases j <;> simp [center,basis] <;> ring

private theorem facet (p : E) (s u : Site)
    (hs : ∀ t : Site, dist p (center s) ≤ dist p (center t)) :
    2*dot (p-center s) (center u) ≤ dot (center u) (center u) := by
  have hh := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hs (s+u))
  rw [center_add,dist_sq,dist_sq] at hh
  simp [dot] at hh ⊢
  linarith only [hh]

private theorem slabs (p q : E) (s t : Site)
    (hs : ∀ v : Site, dist p (center s) ≤ dist p (center v))
    (ht : ∀ v : Site, dist q (center t) ≤ dist q (center v)) : Slabs (t-s) (q-p) := by
  intro u
  have h₁ := facet p s u hs
  have h₂ := facet q t (-u) ht
  rw [center_neg] at h₂
  rw [center_sub]
  simp [dot] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

private theorem box (a b c d : ℤ) (h : lengthSq a b c d ≤ 32660^2) :
    (-8 ≤ a ∧ a ≤ 8) ∧ (-5 ≤ b ∧ b ≤ 5) ∧ (-4 ≤ c ∧ c ≤ 4) ∧ (-3 ≤ d ∧ d ≤ 3) := by
  let A := 10000*a-5000*b+3738*c-4382*d
  let B := 8660*b+2902*c+1787*d
  let C := 11604*c-5802*d
  let D := 10049*d
  change A^2+B^2+C^2+D^2 ≤ 32660^2 at h
  have cap (x : ℤ) (h' : x^2 ≤ 32660^2) : -32660 ≤ x ∧ x ≤ 32660 :=
    abs_le.mp (by simpa using sq_le_sq.mp h')
  have za := sq_nonneg A
  have zb := sq_nonneg B
  have zc := sq_nonneg C
  have zd := sq_nonneg D
  have hA := cap A (by linarith)
  have hB := cap B (by linarith)
  have hC := cap C (by linarith)
  have hD := cap D (by linarith)
  dsimp [A,B,C,D] at hA hB hC hD
  omega

private def color (s : Site) : Fin 43 :=
  ⟨((41*s 0+14*s 1+37*s 2-s 3)%43).toNat,by omega⟩

private theorem excluded (p q : E) (s t : Site) (h : dist p q = 16340)
    (hs : ∀ v : Site, dist p (center s) ≤ dist p (center v))
    (ht : ∀ v : Site, dist q (center t) ≤ dist q (center v)) : color s ≠ color t := by
  intro hcolor
  obtain ⟨v,hv⟩ := covering p
  obtain ⟨w,hw⟩ := covering q
  have rs := (hs v).trans hv
  have rt := (ht w).trans hw
  have bound : dist (center t) (center s) ≤ 32660 := by
    linarith only [dist_triangle (center t) q (center s), dist_triangle q p (center s),
      dist_comm q p, dist_comm (center t) q,h,rs,rt]
  let i : Site := t-s
  have hnorm : ‖center i‖ ≤ 32660 := by
    simpa [i,center_sub,dist_eq_norm] using bound
  have coord : lengthSq (i 0) (i 1) (i 2) (i 3) ≤ 32660^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 32660)).mpr hnorm
    rw [← dist_zero_right,dist_sq] at hh
    simp [basis,center] at hh
    unfold lengthSq
    exact_mod_cast hh
  obtain ⟨ha,hb,hc,hd⟩ := box _ _ _ _ coord
  have he := congrArg Fin.val hcolor
  change ((41*s 0+14*s 1+37*s 2-s 3)%43).toNat =
    ((41*t 0+14*t 1+37*t 2-t 3)%43).toNat at he
  have hm : (41*i 0+14*i 1+37*i 2-i 3)%43=0 := by
    dsimp [i]
    omega
  have hi : ![i 0,i 1,i 2,i 3] = i := by ext j; fin_cases j <;> rfl
  have hd' : ‖q-p‖ = 16340 := by simpa [dist_eq_norm,norm_sub_rev] using h
  obtain ⟨h0,h1,h2,h3⟩ := short_separation (i 0) (i 1) (i 2) (i 3) (q-p) hd'
    ha hb hc hd hm coord (hi ▸ slabs p q s t hs ht)
  have eq : t = s := by
    funext j
    apply sub_eq_zero.mp
    change i j = 0
    fin_cases j <;> assumption
  subst t
  linarith only [dist_triangle p (center s) q,dist_comm (center s) q,rs,rt,h]

public theorem upper : ChromaticNumberSpace.UpperBound 4 43 := by
  classical
  choose site minimal using nearest
  refine ⟨fun x => color (site ((16340:ℝ) • x)),?_⟩
  intro x y hxy
  apply excluded _ _ _ _ _ (minimal _) (minimal _)
  rw [dist_smul₀,hxy]
  norm_num [Real.norm_eq_abs]

end LeapsInBounds.Proofs.ChromaticNumberFour43
