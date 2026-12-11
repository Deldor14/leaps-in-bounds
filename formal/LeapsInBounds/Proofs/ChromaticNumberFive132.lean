module

public import LeapsInBounds.Statements.ChromaticNumberSpace
import LeapsInBounds.Proofs.ChromaticFive132.Cover
import LeapsInBounds.Proofs.ChromaticFive132.Gap

/-!
# A 132-coloring of five-dimensional Euclidean space

After L. L. Ivanov and N. V. Glushkova, *New upper bounds for the chromatic
numbers of Euclidean spaces*, arXiv:2609.20436, Theorem 3.2. We retain the
index-132 color congruence and replace their basis by integral coordinates
for which the covering and separation inequalities hold strictly around
the common scale 17655. The coloring uses any choice of a nearest site.
-/

namespace LeapsInBounds.Proofs.ChromaticNumberFive132

open ChromaticFive132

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

private theorem box (a b c d e : ℤ) (h : lengthSq a b c d e ≤ 35255^2) :
    (-8 ≤ a ∧ a ≤ 8) ∧ (-6 ≤ b ∧ b ≤ 6) ∧ (-7 ≤ c ∧ c ≤ 7) ∧ (-4 ≤ d ∧ d ≤ 4) ∧ (-3 ≤ e ∧ e ≤ 3) := by
  let A := 8907*a + 9688*b + 7814*c + 4058*d + 2975*e
  let B := 12676*b + 11132*c + 4887*d + 5783*e
  let C := 10564*c + 7342*d + 5008*e
  let D := 9353*d - 583*e
  let E := 8964*e
  change A^2+B^2+C^2+D^2+E^2 ≤ 35255^2 at h
  have cap (x : ℤ) (h' : x^2 ≤ 35255^2) : -35255 ≤ x ∧ x ≤ 35255 :=
    abs_le.mp (by simpa using sq_le_sq.mp h')
  have zA := sq_nonneg A
  have zB := sq_nonneg B
  have zC := sq_nonneg C
  have zD := sq_nonneg D
  have zE := sq_nonneg E
  have hA := cap A (by linarith)
  have hB := cap B (by linarith)
  have hC := cap C (by linarith)
  have hD := cap D (by linarith)
  have hE := cap E (by linarith)
  dsimp [A,B,C,D,E] at hA hB hC hD hE
  have alo : -9 < a := by linarith only [hA.1, hB.2, hC.1, hD.2, hE.1]
  have ahi : a < 9 := by linarith only [hA.2, hB.1, hC.2, hD.1, hE.2]
  have blo : -7 < b := by linarith only [hB.1, hC.2, hD.1, hE.2]
  have bhi : b < 7 := by linarith only [hB.2, hC.1, hD.2, hE.1]
  have clo : -8 < c := by linarith only [hC.1, hD.2, hE.2]
  have chi : c < 8 := by linarith only [hC.2, hD.1, hE.1]
  have dlo : -5 < d := by linarith only [hD.1, hE.1]
  have dhi : d < 5 := by linarith only [hD.2, hE.2]
  have elo : -4 < e := by linarith only [hE.1]
  have ehi : e < 4 := by linarith only [hE.2]
  omega

private def color (s : Site) : Fin 132 :=
  ⟨((88*s 0 + 89*s 1 + 127*s 2 + 57*s 3 + 3*s 4)%132).toNat,by omega⟩

private theorem excluded (p q : E) (s t : Site) (h : dist p q = 17655)
    (hs : ∀ v : Site, dist p (center s) ≤ dist p (center v))
    (ht : ∀ v : Site, dist q (center t) ≤ dist q (center v)) : color s ≠ color t := by
  intro hcolor
  obtain ⟨v,hv⟩ := covering p
  obtain ⟨w,hw⟩ := covering q
  have rs := (hs v).trans hv
  have rt := (ht w).trans hw
  have bound : dist (center t) (center s) ≤ 35255 := by
    linarith only [dist_triangle (center t) q (center s), dist_triangle q p (center s),
      dist_comm q p, dist_comm (center t) q,h,rs,rt]
  let i : Site := t-s
  have hnorm : ‖center i‖ ≤ 35255 := by
    simpa [i,center_sub,dist_eq_norm] using bound
  have coord : lengthSq (i 0) (i 1) (i 2) (i 3) (i 4) ≤ 35255^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 35255)).mpr hnorm
    rw [← dist_zero_right,dist_sq] at hh
    simp [basis,center] at hh
    unfold lengthSq
    exact_mod_cast hh
  obtain ⟨ha,hb,hc,hd,he⟩ := box _ _ _ _ _ coord
  have hcolor_val := congrArg Fin.val hcolor
  change ((88*s 0 + 89*s 1 + 127*s 2 + 57*s 3 + 3*s 4)%132).toNat =
    ((88*t 0 + 89*t 1 + 127*t 2 + 57*t 3 + 3*t 4)%132).toNat at hcolor_val
  have hm : (88*i 0 + 89*i 1 + 127*i 2 + 57*i 3 + 3*i 4)%132=0 := by
    dsimp [i]
    omega
  have hi : ![i 0,i 1,i 2,i 3,i 4] = i := by ext j; fin_cases j <;> rfl
  have hd' : ‖q-p‖ = 17655 := by simpa [dist_eq_norm,norm_sub_rev] using h
  obtain ⟨h0,h1,h2,h3,h4⟩ := short_separation (i 0) (i 1) (i 2) (i 3) (i 4) (q-p) hd'
    ha hb hc hd he hm coord (hi ▸ slabs p q s t hs ht)
  have eq : t = s := by
    funext j
    apply sub_eq_zero.mp
    change i j = 0
    fin_cases j <;> assumption
  subst t
  linarith only [dist_triangle p (center s) q,dist_comm (center s) q,rs,rt,h]

public theorem upper : ChromaticNumberSpace.UpperBound 5 132 := by
  classical
  choose site minimal using nearest
  refine ⟨fun x => color (site ((17655:ℝ) • x)),?_⟩
  intro x y hxy
  apply excluded _ _ _ _ _ (minimal _) (minimal _)
  rw [dist_smul₀,hxy]
  norm_num [Real.norm_eq_abs]

end LeapsInBounds.Proofs.ChromaticNumberFive132
