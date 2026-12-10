module

public import LeapsInBounds.Proofs.CircleInSquareEight.Data
import Mathlib.Tactic

/-! # The trapezoids cover the normalized square -/

@[expose] public section
namespace LeapsInBounds.Proofs.CircleInSquareEight

private def zero : Q3 := ⟨0,0⟩
private def twelve : Q3 := ⟨12,0⟩
private def level (e : Edge) (k : Q3) := decide ((vertex e.l).y=k ∧ (vertex e.r).y=k)
private def validEdge (a b : Q3) (e : Edge) (r : Region) :=
  decide ((vertex e.l).x=a ∧ (vertex e.r).x=b ∧ e.l∈ids[r.val]! ∧ e.r∈ids[r.val]!)
private def validBands (a b : Q3) (e : Edge) : List Band → Bool
  | [] => level e twelve
  | k::ks => validEdge a b e k.tag && validEdge a b k.top k.tag && validBands a b k.top ks
private def validPanels (a : Q3) : List Panel → Bool
  | [] => decide (a=twelve)
  | k::ks => level k.bottom zero && validBands a k.right k.bottom k.bands && validPanels k.right ks

set_option maxRecDepth 8192 in
private theorem coverageData : validPanels zero panels = true := by decide +kernel

private noncomputable def ordinate (e : Edge) (t : ℝ) :=
  lerp t (vertex e.l).y.val (vertex e.r).y.val

private lemma flat {e : Edge} {k : Q3} (h : level e k = true) (t : ℝ) :
    ordinate e t = k.val := by
  obtain ⟨hl,hr⟩ := decide_eq_true_eq.mp h
  simp [ordinate,hl,hr,lerp]
  ring

private lemma segment {a b : Q3} {e : Edge} {r : Region} (he : validEdge a b e r = true)
    {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : lerp t a.val b.val = x) :
    Hull (regionVerts r) (x, ordinate e t) := by
  obtain ⟨al,br,il,ir⟩ := decide_eq_true_eq.mp he
  intro P hc hV
  have hp := hc t ht ht' _ _ (hV (vertex e.l) (List.mem_map_of_mem il))
    (hV (vertex e.r) (List.mem_map_of_mem ir))
  simpa only [mix,Vertex.pt,al,br,hx,ordinate] using hp

private lemma bands_cover {a b : Q3} {x y t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : lerp t a.val b.val = x) (hy : y < 12)
    (ks : List Band) (e : Edge) (he : ordinate e t ≤ y) (hv : validBands a b e ks = true) :
    ∃ r, Hull (regionVerts r) (x,y) := by
  induction ks generalizing e with
  | nil =>
    have h := flat (k:=twelve) hv t
    norm_num [twelve,Q3.val] at h
    linarith
  | cons k ks ih =>
    simp only [validBands,Bool.and_eq_true_iff] at hv
    by_cases h : y ≤ ordinate k.top t
    · obtain ⟨u,hu,hu',eq⟩ := exists_lerp he h
      refine ⟨k.tag, fun P hc mem => ?_⟩
      have hp := hc u hu hu' _ _
        (segment hv.1.1 ht ht' hx P hc mem) (segment hv.1.2 ht ht' hx P hc mem)
      have same : lerp u x x = x := by unfold lerp;ring
      simpa only [mix,same,eq] using hp
    · exact ih k.top (le_of_not_ge h) hv.2

private lemma panels_cover {x y : ℝ} (hx : x < 12) (hy : 0 ≤ y) (hy' : y < 12)
    (ks : List Panel) (a : Q3) (ha : a.val ≤ x) (hv : validPanels a ks = true) :
    ∃ r, Hull (regionVerts r) (x,y) := by
  induction ks generalizing a with
  | nil =>
    have h : a = twelve := decide_eq_true_eq.mp hv
    subst a
    norm_num [twelve,Q3.val] at ha
    linarith
  | cons k ks ih =>
    simp only [validPanels,Bool.and_eq_true_iff] at hv
    by_cases h : x ≤ k.right.val
    · obtain ⟨t,ht,ht',eq⟩ := exists_lerp ha h
      apply bands_cover ht ht' eq hy' k.bands k.bottom _ hv.1.2
      have z := flat (k:=zero) hv.1.1 t
      norm_num [zero,Q3.val] at z
      linarith
    · exact ih k.right (le_of_not_ge h) hv.2

theorem cover {p : Point} (hx : 0 ≤ p.1 ∧ p.1 < 12) (hy : 0 ≤ p.2 ∧ p.2 < 12) :
    ∃ r, Hull (regionVerts r) p := by
  exact panels_cover hx.2 hy.1 hy.2 panels zero (by simpa [zero,Q3.val] using hx.1) coverageData

end LeapsInBounds.Proofs.CircleInSquareEight
