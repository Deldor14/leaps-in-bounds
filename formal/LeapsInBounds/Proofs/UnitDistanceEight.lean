module

public import LeapsInBounds.Proofs.UnitDistanceSeven
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sublists
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Eight points determine at most fourteen unit distances

Schade (1993) determined the exact value. Alexeev, Mixon and Parshall,
*The Erdős unit distance problem for small point sets*, Table 3, record
the wheel as the unique seven-point maximizer. Here we prove the needed
universal-centre property directly. Besides four-cliques and three common
neighbours, the proof uses the forbidden graph F(6,9,1) of Chilakamarri
and Mahoney, drawn in Figure 2 of Globus and Parshall, *Small unit-distance
graphs in the plane* (2020). The two finite checks below distinguish three
edges among four neighbours and the possible pairs of contacts of two exterior
vertices with a four-vertex path.
-/

namespace LeapsInBounds.Proofs.UnitDistanceEight

public abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma midpoint_of_sum {a b c : Plane} (h : a+b=c+c) :
    midpoint ℝ a b = c := by
  rw [midpoint_eq_smul_add, h, ← two_smul ℝ c, smul_smul]
  norm_num

/-- Two distinct equilateral apices over the same base add up to its two endpoints. -/
theorem apices_sum {o b a c : Plane} (hob : dist o b = 1) (hac : a ≠ c)
    (hao : dist a o = 1) (hab : dist a b = 1)
    (hco : dist c o = 1) (hcb : dist c b = 1) : a+c=o+b := by
  let t := o+b-a
  have t₁ : dist t o = 1 := by
    rw [dist_eq_norm, show t-o=b-a by dsimp [t]; abel, ← dist_eq_norm, dist_comm, hab]
  have t₂ : dist t b = 1 := by
    rw [dist_eq_norm, show t-b=o-a by dsimp [t]; abel, ← dist_eq_norm, dist_comm, hao]
  have hob' : o ≠ b := fun h => by simp [h] at hob
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hob' hac
    hao hco t₁ hab hcb t₂ with h | h
  · have eq : o+b=a+a := by rw [← sub_eq_iff_eq_add]; exact h
    have hm := midpoint_of_sum eq
    have hd := dist_left_midpoint (𝕜 := ℝ) o b
    rw [hm, hob, dist_comm o a, hao] at hd
    norm_num at hd
  · rw [← h]
    dsimp [t]
    abel

/-- Globus–Parshall, Figure 2: F(6,9,1) has no injective unit-edge drawing. -/
public theorem no_F691 {o a b c d t : Plane}
    (hac : a ≠ c) (hbd : b ≠ d) (hto : t ≠ o)
    (hoa : dist o a = 1) (hob : dist o b = 1) (hoc : dist o c = 1) (hod : dist o d = 1)
    (hab : dist a b = 1) (hbc : dist b c = 1) (hcd : dist c d = 1)
    (hta : dist t a = 1) (htd : dist t d = 1) : False := by
  have h₁ := apices_sum hob hac (by rwa [dist_comm]) hab (by rwa [dist_comm]) (by rwa [dist_comm])
  have h₂ := apices_sum hoc hbd (by rwa [dist_comm]) hbc (by rwa [dist_comm]) (by rwa [dist_comm])
  have hm : midpoint ℝ a d = o := by
    apply midpoint_of_sum
    calc a+d = (a+c)+(b+d)-(b+c) := by abel
         _ = o+o := by rw [h₁,h₂]; abel
  have hO := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq o a d
  have hT := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq t a d
  rw [hm,dist_self,hoa,hod] at hO
  rw [hm,hta,htd] at hT
  exact hto (dist_eq_zero.mp (by nlinarith))

end LeapsInBounds.Proofs.UnitDistanceEight

namespace LeapsInBounds.Proofs.UnitDistanceEight.Path

abbrev V := Fin 7
abbrev Edge := V × V

def joined (es : List Edge) (i j : V) : Bool :=
  es.contains (i,j) || es.contains (j,i)

inductive Shape | k23 | f691

def edges : Shape → List Edge
  | .k23 => [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]
  | .f691 => [(0,1),(1,2),(2,3),(3,4),(0,4),(1,4),(2,4),(0,5),(3,5)]

private theorem forbidden (k : Shape) (p : V ↪ Plane)
    (draw : ∀ i j, joined (edges k) i j → dist (p i) (p j) = 1) : False := by
  cases k with
  | k23 =>
    have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp)
      (p.injective.ne (by decide : (0 : V) ≠ 1)) (p.injective.ne (by decide : (2 : V) ≠ 3))
      (draw 2 0 (by decide)) (draw 3 0 (by decide)) (draw 4 0 (by decide))
      (draw 2 1 (by decide)) (draw 3 1 (by decide)) (draw 4 1 (by decide))
    rcases h with h | h <;> exact absurd (p.injective h) (by decide)
  | f691 =>
    apply no_F691 (o := p 4) (a := p 0) (b := p 1) (c := p 2) (d := p 3) (t := p 5)
    all_goals first | exact p.injective.ne (by decide) | exact draw _ _ (by decide)

-- The centre is 0, the path around it is 1-2-3-4, and 5,6 are exterior.
def pairs : List (V × V) := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def extension (x y : Edge) : List Edge :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(5,6),
   (5,x.1),(5,x.2),(6,y.1),(6,y.2)]

structure Placement where
  shape : Shape
  map : V ↪ V

def hits (es : List Edge) (p : Placement) : Bool :=
  (edges p.shape).all fun e => joined es (p.map e.1) (p.map e.2)

private theorem hits_forbids {es : List Edge} {c : Placement} (h : hits es c)
    (p : V ↪ Plane) (draw : ∀ i j, joined es i j → dist (p i) (p j) = 1) : False := by
  apply forbidden c.shape (c.map.trans p)
  intro i j hij
  have H := List.all_eq_true.mp h
  have hmem : (i,j) ∈ edges c.shape ∨ (j,i) ∈ edges c.shape := by
    simpa [joined] using hij
  rcases hmem with hx | hx
  · exact draw _ _ (H (i,j) hx)
  · rw [dist_comm]
    exact draw _ _ (H (j,i) hx)

-- Each row gives an explicit embedding of an obstruction.
private def witnesses : List Placement := [
  ⟨.k23, ⟨![1,3,0,2,5,4,6], by decide⟩⟩,
  ⟨.k23, ⟨![2,4,0,3,5,1,6], by decide⟩⟩,
  ⟨.f691, ⟨![1,2,3,4,0,5,6], by decide⟩⟩,
  ⟨.k23, ⟨![1,3,0,2,6,4,5], by decide⟩⟩,
  ⟨.k23, ⟨![2,4,0,3,6,1,5], by decide⟩⟩,
  ⟨.f691, ⟨![1,2,3,4,0,6,5], by decide⟩⟩,
  ⟨.f691, ⟨![2,0,4,5,3,6,1], by decide⟩⟩,
  ⟨.f691, ⟨![2,0,4,6,3,5,1], by decide⟩⟩,
  ⟨.k23, ⟨![1,2,0,5,6,3,4], by decide⟩⟩,
  ⟨.k23, ⟨![2,3,0,5,6,1,4], by decide⟩⟩,
  ⟨.k23, ⟨![3,4,0,5,6,1,2], by decide⟩⟩,
  ⟨.f691, ⟨![0,1,5,6,2,3,4], by decide⟩⟩,
  ⟨.f691, ⟨![0,1,6,5,2,3,4], by decide⟩⟩]

private theorem cover36 :
    pairs.all (fun x => pairs.all fun y => witnesses.any (hits (extension x y))) := by
  decide +kernel

/-- The saturated degree-four case is impossible. The four neighbours form
a path, the two outside vertices are adjacent, and each touches two path vertices. -/
theorem no_saturated_path {x y : Edge} (hx : x ∈ pairs) (hy : y ∈ pairs)
    (p : V ↪ Plane)
    (draw : ∀ i j, joined (extension x y) i j → dist (p i) (p j) = 1) : False := by
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp cover36 x hx) y hy)
  exact hits_forbids hc p draw

end LeapsInBounds.Proofs.UnitDistanceEight.Path

namespace LeapsInBounds.Proofs.UnitDistanceEight.Path

def orderings := ([1,2,3,4] : List V).permutations'

def hasPath (es : List Edge) : List V → Bool
  | [a,b,c,d] => joined es a b && joined es b c && joined es c d
  | _ => false

def hasTriangle (es : List Edge) : List V → Bool
  | [a,b,c,_] => joined es a b && joined es b c && joined es c a
  | _ => false

def hasClaw (es : List Edge) : List V → Bool
  | [a,b,c,d] => joined es a b && joined es a c && joined es a d
  | _ => false

private theorem cover20 :
    (pairs.sublistsLen 3).all (fun es =>
      orderings.any (hasPath es) || orderings.any (hasTriangle es) || orderings.any (hasClaw es)) := by
  decide +kernel

/-- Among four neighbours of a centre, a triangle gives K₄ with the centre,
and a claw gives K₂,₃ with the centre. The only possible three-edge shape is a path. -/
theorem neighbour_path {es : List Edge} (he : es ∈ pairs.sublistsLen 3)
    (ht : orderings.any (hasTriangle es) = false) (hc : orderings.any (hasClaw es) = false) :
    ∃ order ∈ orderings, hasPath es order := by
  have H := List.all_eq_true.mp cover20 es he
  rw [ht, hc] at H
  exact List.any_eq_true.mp (by simpa using H)

-- The edge partition has the spokes, the internal neighbour edges, the
-- cross edges from each exterior vertex, and possibly the exterior edge.
theorem degree_four_saturation {inside x y outside : ℕ}
    (hi : inside ≤ 3) (hx : x ≤ 2) (hy : y ≤ 2) (ho : outside ≤ 1)
    (ht : 12 ≤ 4 + inside + x + y + outside) :
    inside = 3 ∧ x = 2 ∧ y = 2 ∧ outside = 1 := by omega

theorem degree_five_bound {inside cross : ℕ} (hi : inside ≤ 4) (hx : cross ≤ 2) :
    5 + inside + cross ≤ 11 := by omega

end LeapsInBounds.Proofs.UnitDistanceEight.Path

namespace LeapsInBounds.Proofs.UnitDistanceEight
open LeapsInBounds LeapsInBounds.UnitDistance SimpleGraph Finset
open Classical

noncomputable def near (v : Plane) (s : Finset Plane) := s.filter (fun x => dist v x = 1)

@[simp] theorem mem_near {v x : Plane} {s : Finset Plane} :
    x ∈ near v s ↔ x ∈ s ∧ dist v x = 1 := by simp [near]

theorem near_subset (v : Plane) (s : Finset Plane) : near v s ⊆ s := filter_subset _ _

@[simp] theorem not_self_near (v : Plane) (s : Finset Plane) : v ∉ near v s := by simp

theorem degree_near (s : Finset Plane) (v : s) :
    (unitDistanceGraph (s : Set Plane)).degree v = (near v s).card := by
  let G := unitDistanceGraph (s : Set Plane)
  change (G.neighborFinset v).card = _
  apply Finset.card_bij (fun (x : s) _ => x.val)
  · intro x hx
    exact mem_near.mpr ⟨x.property, (mem_neighborFinset _ _ _).mp hx⟩
  · intro _ _ _ _ e
    exact Subtype.ext e
  · intro y hy
    obtain ⟨hs,hd⟩ := mem_near.mp hy
    exact ⟨⟨y,hs⟩,(mem_neighborFinset _ _ _).mpr hd,rfl⟩

theorem erase_count (s : Finset Plane) {v : Plane} (hv : v ∈ s) :
    unitPairs (s.erase v) + (near v s).card = unitPairs s := by
  let w : s := ⟨v,hv⟩
  let G := unitDistanceGraph (s : Set Plane)
  let H := unitDistanceGraph ((s.erase v : Finset Plane) : Set Plane)
  let iso : G.induce {w}ᶜ ≃g H := {
    toFun := fun x => ⟨x.val.val, mem_erase.mpr ⟨fun h => x.property (Subtype.ext h),x.val.property⟩⟩
    invFun := fun x => ⟨⟨x.val,(mem_erase.mp x.property).2⟩,
      fun h => (mem_erase.mp x.property).1 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  rw [← degree_near s w]
  change H.edgeSet.ncard + G.degree w = G.edgeSet.ncard
  simp only [Set.ncard_eq_toFinset_card']
  change H.edgeFinset.card + G.degree w = G.edgeFinset.card
  rw [← iso.card_edgeFinset_eq, card_edgeFinset_induce_compl_singleton,
    card_edgeFinset_deleteIncidenceSet, Nat.sub_add_cancel (G.degree_le_card_edgeFinset w)]

theorem insert_count (s : Finset Plane) {v : Plane} (hv : v ∉ s) :
    unitPairs (insert v s) = unitPairs s + (near v s).card := by
  have h := erase_count (insert v s) (mem_insert_self v s)
  have e : near v (insert v s) = near v s := by simp [near, Finset.filter_insert]
  simpa [erase_insert hv,e] using h.symm

theorem circle_bound {o : Plane} {s : Finset Plane}
    (hu : ∀ x ∈ s, dist x o = 1) (hpos : s.Nonempty) (hsize : s.card ≤ 5) :
    unitPairs s + 1 ≤ s.card := by
  let G := unitDistanceGraph (s : Set Plane)
  have : Nonempty s := hpos.to_subtype
  have h := LeapsInBounds.Proofs.UnitDistanceSix.circle_acyclic G o (Function.Embedding.subtype _)
    (fun i => hu i i.property) (fun h => h) (by simpa using hsize)
  simpa [unitPairs,G] using h.ncard_edgeSet_add_one_le_card

theorem common_bound {o x : Plane} (hx : x ≠ o) {n : Finset Plane}
    (u : ∀ z ∈ n, dist z o = 1) : (near x n).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  obtain ⟨ha,ax⟩ := mem_near.mp ha
  obtain ⟨hb,bx⟩ := mem_near.mp hb
  obtain ⟨hc,cx⟩ := mem_near.mp hc
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hx hab
    (by rwa [_root_.dist_comm] : dist a x = 1) (by rwa [_root_.dist_comm] : dist b x = 1)
    (by rwa [_root_.dist_comm] : dist c x = 1)
    (u a ha) (u b hb) (u c hc) with e | e
  · exact hac e.symm
  · exact hbc e.symm

theorem near_insert_card (v x : Plane) (s : Finset Plane) (hx : x ∉ s) :
    (near v (insert x s)).card = (if dist v x = 1 then 1 else 0) + (near v s).card := by
  have hn : x ∉ near v s := fun h => hx (mem_near.mp h).1
  unfold near at hn ⊢
  rw [Finset.filter_insert]
  split <;> simp_all [Nat.add_comm]

/-- At least fifteen pairs force a deletion attaining the seven-point bound. -/
theorem equality_deletion (s : Finset Plane) (hs : s.card = 8) (he : 15 ≤ unitPairs s) :
    ∃ v ∈ s, unitPairs (s.erase v) = 12 := by
  by_contra! h
  have lim (v : s) : unitPairs (s.erase v.val) ≤ 11 := by
    have hu := Proofs.UnitDistanceSeven.upper (s.erase v.val) (by rw [card_erase_of_mem v.property, hs])
    have hn := h v v.property
    omega
  have hh := Finset.sum_le_sum (s := (univ : Finset s)) (fun v _ => lim v)
  have hc : (∑ v : s, unitPairs (s.erase v.val)) ≤ 88 := by simpa [hs] using hh
  have hd := Proofs.UnitDistanceSeven.sum_unitPairs_erase s
  rw [hs] at hd
  have hsame : (∑ v : s, unitPairs (s.erase v.val)) + 2 * unitPairs s = 8 * unitPairs s := by
    convert! hd
  omega

end LeapsInBounds.Proofs.UnitDistanceEight

namespace LeapsInBounds.Proofs.UnitDistanceEight
open LeapsInBounds LeapsInBounds.UnitDistance Finset
open Classical
open LeapsInBounds.Proofs.UnitDistanceEight.Path

def ringLabels : List V := [1,2,3,4]

noncomputable def ringSet (p : V → Plane) : Finset Plane := {p 1,p 2,p 3,p 4}

theorem mem_ringSet {p : V → Plane} {z : Plane} :
    z ∈ ringSet p ↔ ∃ i ∈ ringLabels, p i = z := by simp [ringSet,ringLabels,eq_comm]

noncomputable def actual (p : V → Plane) : List Edge := pairs.filter fun e => decide (dist (p e.1) (p e.2) = 1)

theorem joined_actual {p : V → Plane} {i j : V} (h : joined (actual p) i j) :
    dist (p i) (p j) = 1 := by
  have hm : (i,j) ∈ actual p ∨ (j,i) ∈ actual p := by simpa [joined] using h
  rcases hm with hm | hm
  · exact of_decide_eq_true (List.mem_filter.mp hm).2
  · rw [dist_comm]; exact of_decide_eq_true (List.mem_filter.mp hm).2

theorem actual_length (p : V ↪ Plane) : (actual p).length = unitPairs (ringSet p) := by
  have sing (a : Plane) : unitPairs {a} = 0 := by
    let G := unitDistanceGraph (({a} : Finset Plane) : Set Plane)
    have hg : G = ⊥ := by
      ext u v
      have hu : u.val = a := by simpa using u.property
      have hv : v.val = a := by simpa using v.property
      have e : u = v := Subtype.ext (hu.trans hv.symm)
      simp [e]
    change G.edgeSet.ncard = 0
    simp [hg]
  have self (a b : V) (h : a ≠ b) : p a ≠ p b := p.injective.ne h
  have h12 := self 1 2 (by decide)
  have h13 := self 1 3 (by decide)
  have h14 := self 1 4 (by decide)
  have h23 := self 2 3 (by decide)
  have h24 := self 2 4 (by decide)
  have h34 := self 3 4 (by decide)
  have near1 (v a : Plane) : (near v {a}).card = (if dist v a = 1 then 1 else 0) := by
    change (({a} : Finset Plane).filter _).card = _
    rw [Finset.filter_singleton]; split <;> simp
  simp [ringSet, insert_count, near_insert_card, sing, near1, actual, pairs,
    ← List.countP_eq_length_filter, List.countP_cons, h12, h13, h14, h23, h24, h34]
  omega

end LeapsInBounds.Proofs.UnitDistanceEight

namespace LeapsInBounds.Proofs.UnitDistanceEight
open LeapsInBounds LeapsInBounds.UnitDistance Finset LeapsInBounds.Proofs.UnitDistanceEight.Path
open Classical

private def reorder (l : List V) : V → V := ![0,l[0]!,l[1]!,l[2]!,l[3]!,5,6]

private def orderOK (l : List V) : Prop :=
  let r := reorder l
  Function.Injective r ∧ l = [r 1,r 2,r 3,r 4] ∧
  ∀ i : V, i ∈ ringLabels ↔ ∃ j : V, j ∈ ringLabels ∧ r j = i

private instance (l : List V) : Decidable (orderOK l) := by
  unfold orderOK Function.Injective
  infer_instance

private theorem order_spec {l : List V} (h : l ∈ orderings) : orderOK l := by
  have H : orderings.all (fun l => decide (orderOK l)) := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H _ h)

private theorem no_triangle {o a b c : Plane} (hab : a ≠ b) (hac : a ≠ c)
    (hob : dist o b = 1) (hoc : dist o c = 1) (hoa : dist o a = 1)
    (ab : dist a b = 1) (ac : dist a c = 1) (bc : dist b c = 1) : False := by
  have h₁ := apices_sum hob hac (by rwa [dist_comm]) ab (by rwa [dist_comm]) (by rwa [dist_comm])
  have h₂ := apices_sum hoc hab (by rwa [dist_comm]) ac (by rwa [dist_comm]) bc
  have eb : b = c := by
    ext i
    have X := congrArg (fun z : Plane => z i) h₁
    have Y := congrArg (fun z : Plane => z i) h₂
    simp only [PiLp.add_apply] at X Y
    linarith
  simp [eb] at bc

private theorem no_claw {o a b c d : Plane} (hoa : o ≠ a) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (bo : dist b o = 1) (co : dist c o = 1) (doo : dist d o = 1)
    (ba : dist b a = 1) (ca : dist c a = 1) (da : dist d a = 1) : False := by
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hoa hbc
    bo co doo ba ca da with h | h
  · exact hbd h.symm
  · exact hcd h.symm

/-- Order the four neighbours along their path, fixing the three other labels. -/
theorem order_ring (p : V ↪ Plane) (spoke : ∀ i ∈ ringLabels, dist (p 0) (p i) = 1)
    (card : unitPairs (ringSet p) = 3) :
    ∃ r : V ↪ V, r 0 = 0 ∧ r 5 = 5 ∧ r 6 = 6 ∧
      (∀ i, i ∈ ringLabels ↔ ∃ j ∈ ringLabels, r j = i) ∧
      dist (p (r 1)) (p (r 2)) = 1 ∧ dist (p (r 2)) (p (r 3)) = 1 ∧
      dist (p (r 3)) (p (r 4)) = 1 := by
  let es := actual p
  have he : es ∈ pairs.sublistsLen 3 :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, (actual_length p).trans card⟩
  have spokes {l : List V} (hl : l ∈ orderings) {i : V} (hi : i ∈ ringLabels) :
      dist (p 0) (p (reorder l i)) = 1 := spoke _ (((order_spec hl).2.2 _).mpr ⟨i,hi,rfl⟩)
  have ht : orderings.any (hasTriangle es) = false := by
    by_contra! h
    obtain ⟨l,hl,hh⟩ := List.any_eq_true.mp (by simpa using h)
    let r := reorder l
    have ri := (order_spec hl).1
    have lEq := (order_spec hl).2.1
    change l = [r 1,r 2,r 3,r 4] at lEq
    change hasTriangle es l = true at hh
    rw [lEq] at hh
    simp only [hasTriangle, Bool.and_eq_true] at hh
    apply no_triangle (p.injective.ne (ri.ne (by decide : (1:V) ≠ 2)))
      (p.injective.ne (ri.ne (by decide : (1:V) ≠ 3)))
      (spokes hl (i:=2) (by decide)) (spokes hl (i:=3) (by decide)) (spokes hl (i:=1) (by decide))
      (joined_actual hh.1.1) (by rw [dist_comm]; exact joined_actual hh.2) (joined_actual hh.1.2)
  have hc : orderings.any (hasClaw es) = false := by
    by_contra! h
    obtain ⟨l,hl,hh⟩ := List.any_eq_true.mp (by simpa using h)
    let r := reorder l
    have ri := (order_spec hl).1
    have lEq := (order_spec hl).2.1
    change l = [r 1,r 2,r 3,r 4] at lEq
    change hasClaw es l = true at hh
    rw [lEq] at hh
    simp only [hasClaw, Bool.and_eq_true] at hh
    apply no_claw (p.injective.ne (show (0:V) ≠ r 1 from ri.ne (by decide : (0:V) ≠ 1)))
      (p.injective.ne (ri.ne (by decide : (2:V) ≠ 3))) (p.injective.ne (ri.ne (by decide : (2:V) ≠ 4)))
      (p.injective.ne (ri.ne (by decide : (3:V) ≠ 4)))
    · rw [dist_comm]; exact spokes hl (i:=2) (by decide)
    · rw [dist_comm]; exact spokes hl (i:=3) (by decide)
    · rw [dist_comm]; exact spokes hl (i:=4) (by decide)
    · rw [dist_comm]; exact joined_actual hh.1.1
    · rw [dist_comm]; exact joined_actual hh.1.2
    · rw [dist_comm]; exact joined_actual hh.2
  obtain ⟨l,hl,hh⟩ := neighbour_path he ht hc
  let r : V ↪ V := ⟨reorder l, (order_spec hl).1⟩
  have lEq : l = [r 1,r 2,r 3,r 4] := (order_spec hl).2.1
  rw [lEq] at hh
  simp only [hasPath, Bool.and_eq_true] at hh
  exact ⟨r,rfl,rfl,rfl,(order_spec hl).2.2, joined_actual hh.1.1,joined_actual hh.1.2,joined_actual hh.2⟩

end LeapsInBounds.Proofs.UnitDistanceEight

namespace LeapsInBounds.Proofs.UnitDistanceEight
open LeapsInBounds LeapsInBounds.UnitDistance Finset LeapsInBounds.Proofs.UnitDistanceEight.Path
open Classical

private theorem two_contacts (q : V ↪ Plane) {v : V} (h : 2 ≤ (near (q v) (ringSet q)).card) :
    ∃ e ∈ pairs, dist (q v) (q e.1) = 1 ∧ dist (q v) (q e.2) = 1 := by
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp h
  obtain ⟨ha,da⟩ := mem_near.mp ha
  obtain ⟨hb,db⟩ := mem_near.mp hb
  obtain ⟨i,hi,rfl⟩ := mem_ringSet.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_ringSet.mp hb
  have H : ∀ i j : V, i ∈ ringLabels → j ∈ ringLabels → i ≠ j →
      (i,j) ∈ pairs ∨ (j,i) ∈ pairs := by
    intro u v hu hv hne
    simp only [ringLabels,List.mem_cons,List.not_mem_nil,or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | exact Or.inl (by decide) | exact Or.inr (by decide)
  rcases H i j hi hj (fun e => hab (congrArg q e)) with h | h
  · exact ⟨(i,j),h,da,db⟩
  · exact ⟨(j,i),h,db,da⟩

theorem labelled_saturation (p : V ↪ Plane) (spoke : ∀ i ∈ ringLabels, dist (p 0) (p i) = 1)
    (card : unitPairs (ringSet p) = 3)
    (h5 : 2 ≤ (near (p 5) (ringSet p)).card) (h6 : 2 ≤ (near (p 6) (ringSet p)).card)
    (h56 : dist (p 5) (p 6) = 1) : False := by
  obtain ⟨r,r0,r5,r6,range,h12,h23,h34⟩ := order_ring p spoke card
  let q := r.trans p
  have same : ringSet q = ringSet p := by
    ext z
    rw [mem_ringSet,mem_ringSet]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨r j,(range _).mpr ⟨j,hj,rfl⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj,rfl⟩ := (range _).mp hi
      exact ⟨j,hj,rfl⟩
  have Q5 : q 5 = p 5 := congrArg p r5
  have Q6 : q 6 = p 6 := congrArg p r6
  have Q0 : q 0 = p 0 := congrArg p r0
  have sp (j : V) (hj : j ∈ ringLabels) : dist (q 0) (q j) = 1 := by
    rw [Q0]; exact spoke (r j) ((range _).mpr ⟨j,hj,rfl⟩)
  obtain ⟨x,hx,x1,x2⟩ := two_contacts q (v:=5) (by rwa [Q5,same])
  obtain ⟨y,hy,y1,y2⟩ := two_contacts q (v:=6) (by rwa [Q6,same])
  have facts : ∀ e ∈ extension x y, dist (q e.1) (q e.2) = 1 := by
    simp only [extension,List.forall_mem_cons,List.not_mem_nil,false_implies]
    exact ⟨sp 1 (by decide), sp 2 (by decide),sp 3 (by decide),sp 4 (by decide),
      h12,h23,h34,by rwa [Q5,Q6],x1,x2,y1,y2,fun _ => trivial⟩
  apply no_saturated_path hx hy q
  intro i j h
  have hm : (i,j) ∈ extension x y ∨ (j,i) ∈ extension x y := by simpa [joined] using h
  rcases hm with he | he
  · exact facts (i,j) he
  · rw [dist_comm]; exact facts (j,i) he

set_option maxHeartbeats 600000 in
theorem four_impossible {o x y : Plane} {n : Finset Plane}
    (hn : n.card = 4) (ho : o ∉ n) (hx : x ∉ n) (hy : y ∉ n)
    (hox : o ≠ x) (hoy : o ≠ y) (hxy : x ≠ y)
    (spoke : ∀ z ∈ n, dist o z = 1) (card : unitPairs n = 3)
    (h5 : 2 ≤ (near x n).card) (h6 : 2 ≤ (near y n).card) (H : dist x y = 1) : False := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp hn
  let f : V → Plane := ![o,a,b,c,d,x,y]
  have hi : Function.Injective f := by
    apply List.nodup_ofFn.mp
    simp at ho hx hy
    simp [f,List.ofFn_succ]
    grind
  let p : V ↪ Plane := ⟨f,hi⟩
  apply labelled_saturation p
  · intro j hj
    simp only [ringLabels,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> exact spoke _ (by simp [p,f])
  · exact card
  · exact h5
  · exact h6
  · exact H

end LeapsInBounds.Proofs.UnitDistanceEight

namespace LeapsInBounds.Proofs.UnitDistanceEight
open LeapsInBounds LeapsInBounds.UnitDistance Finset
open Classical

public def UniversalCentre (t : Finset Plane) (c : Plane) : Prop :=
  c ∈ t ∧ ∀ z ∈ t, z ≠ c → dist z c = 1

/-- A new point has at most two contacts with a seven-point maximizer that has a centre. -/
theorem exterior_bound {t : Finset Plane} (hc : t.card = 7) (he : unitPairs t = 12)
    {c x : Plane} (centre : UniversalCentre t c) (hx : x ∉ t) : (near x t).card ≤ 2 := by
  let rim := t.erase c
  have hrim : ∀ z ∈ rim, dist z c = 1 := fun z h =>
    centre.2 z (mem_erase.mp h).2 (mem_erase.mp h).1
  have hc' : c ∉ rim := notMem_erase _ _
  have splitT : insert c rim = t := insert_erase centre.1
  have hcnt := near_insert_card x c rim hc'
  rw [splitT] at hcnt
  have hxc : x ≠ c := fun h => hx (h ▸ centre.1)
  by_cases con : dist x c = 1
  · by_contra! h
    obtain ⟨r, hr⟩ : (near x rim).Nonempty := card_pos.mp (by simp [con] at hcnt; omega)
    obtain ⟨rr,xr⟩ := mem_near.mp hr
    have rt := (mem_erase.mp rr).2
    have rc := (mem_erase.mp rr).1
    have minR : 3 ≤ (near r t).card := by
      have del := erase_count t rt
      have small := Proofs.UnitDistanceSix.upper (t.erase r) (by rw [card_erase_of_mem rt, hc])
      omega
    have hrt := near_insert_card r c rim hc'
    rw [splitT, ite_eq_left (hrim r rr)] at hrt
    have xout : x ∉ rim := fun h => hx (mem_erase.mp h).2
    have b := common_bound rc (n := insert x rim) (by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact con
      · exact hrim _ hz)
    have plus := near_insert_card r x rim xout
    rw [ite_eq_left (by rwa [dist_comm])] at plus
    omega
  · rw [ite_eq_right con, zero_add] at hcnt
    exact hcnt.trans_le (common_bound hxc hrim)

/-- The reduction from eight points to the universal-centre property on seven. -/
theorem upper_of_seven_centres
    (centres : ∀ t : Finset Plane, t.card = 7 → unitPairs t = 12 → ∃ c, UniversalCentre t c) :
    UnitDistance.UpperBound 8 14 := by
  intro s hs
  by_contra! he
  obtain ⟨x,hx,ht⟩ := equality_deletion s hs (by omega)
  have hc : (s.erase x).card = 7 := by rw [card_erase_of_mem hx, hs]
  obtain ⟨c,centre⟩ := centres _ hc ht
  have xo : x ∉ s.erase x := notMem_erase _ _
  have bound := exterior_bound hc ht centre xo
  have ins := insert_count (s.erase x) xo
  rw [insert_erase hx] at ins
  omega

end LeapsInBounds.Proofs.UnitDistanceEight

namespace LeapsInBounds.Proofs.UnitDistanceEight
open LeapsInBounds LeapsInBounds.UnitDistance Finset
open Classical

private theorem high_degree (t : Finset Plane) (hc : t.card = 7) (he : unitPairs t = 12) :
    ∃ o ∈ t, 4 ≤ (near o t).card := by
  by_contra! h
  let G := unitDistanceGraph (t : Set Plane)
  have low (v : t) : G.degree v ≤ 3 := by
    change (unitDistanceGraph (t : Set Plane)).degree v ≤ 3
    rw [degree_near]; have := h v v.property; omega
  have sm := Finset.sum_le_sum (s := (univ : Finset t)) (fun v _ => low v)
  have de : (∑ v : t, G.degree v) = 2 * G.edgeFinset.card := by
    convert! G.sum_degrees_eq_twice_card_edges
  have count : G.edgeFinset.card = 12 := by
    simpa only [unitPairs, Set.ncard_eq_toFinset_card',SimpleGraph.edgeFinset,G] using he
  rw [de,count] at sm
  simp [hc] at sm

/-- An arbitrary seven-point maximizer contains a point at distance one from the other six. -/
public theorem seven_centres (t : Finset Plane) (hc : t.card = 7) (he : unitPairs t = 12) :
    ∃ o, UniversalCentre t o := by
  obtain ⟨o,ho,deg⟩ := high_degree t hc he
  let n := near o t
  let rem := t.erase o
  have cn : ∀ z ∈ n, dist o z = 1 := fun _ h => (mem_near.mp h).2
  have co : ∀ z ∈ n, dist z o = 1 := fun z h => (dist_comm _ _).trans (cn z h)
  have no : o ∉ n := not_self_near o t
  have sub : n ⊆ rem := fun z hz => mem_erase.mpr ⟨fun h => no (h ▸ hz),(mem_near.mp hz).1⟩
  have cr : rem.card = 6 := by dsimp [rem]; rw [card_erase_of_mem ho,hc]
  have hi := card_le_card sub
  have sum : unitPairs rem + n.card = 12 := (erase_count t ho).trans he
  change 4 ≤ n.card at deg
  by_cases full : n.card = 6
  · have eq : n = rem := Finset.eq_of_subset_of_card_le sub (by omega)
    refine ⟨o,ho,fun z hz hzo => co z ?_⟩
    rw [eq]; exact mem_erase.mpr ⟨hzo,hz⟩
  have small : n.card ≤ 5 := by omega
  have np : n.Nonempty := card_pos.mp (by omega)
  have forest := circle_bound co np small
  have spare : (rem \ n).card = 6 - n.card := by rw [card_sdiff_of_subset sub,cr]
  have partition := sdiff_union_of_subset sub
  have rest {z : Plane} (hz : z ∈ rem \ n) : z ≠ o ∧ z ∉ n :=
    ⟨(mem_erase.mp (mem_sdiff.mp hz).1).1, (mem_sdiff.mp hz).2⟩
  by_cases five : n.card = 5
  · have one : (rem \ n).card = 1 := by omega
    obtain ⟨x,xe⟩ := card_eq_one.mp one
    have xr := rest (z:=x) (by rw [xe]; exact mem_singleton_self _)
    have sr : rem = insert x n := by simpa [xe] using partition.symm
    have cs := insert_count n xr.2
    have cb := common_bound xr.1 co
    rw [sr,cs] at sum
    omega
  have four : n.card = 4 := by omega
  obtain ⟨x,y,hxy,xy⟩ := card_eq_two.mp (show (rem \ n).card = 2 by omega)
  have xr := rest (z:=x) (by rw [xy]; simp)
  have yr := rest (z:=y) (by rw [xy]; simp)
  have sr : rem = insert x (insert y n) := by simpa [xy] using partition.symm
  have insY := insert_count n yr.2
  have insX := insert_count (insert y n) (v:=x) (by simp [xr.2,hxy])
  have xnear := near_insert_card x y n yr.2
  have bx := common_bound xr.1 co
  have by' := common_bound yr.1 co
  rw [sr,insX,insY,xnear] at sum
  have total : 12 ≤ 4 + unitPairs n + (near x n).card + (near y n).card +
      (if dist x y = 1 then 1 else 0) := by omega
  obtain ⟨hn,hx,hy,hit⟩ := Path.degree_four_saturation (by omega) bx by' (by split <;> omega) total
  have edge : dist x y = 1 := by split at hit <;> simp_all
  exact False.elim (four_impossible four no xr.2 yr.2 xr.1.symm yr.1.symm hxy cn hn hx.ge hy.ge edge)

/-- The sharp upper bound for unit distances on eight points in the Euclidean plane. -/
public theorem upper : UnitDistance.UpperBound 8 14 := upper_of_seven_centres seven_centres

end LeapsInBounds.Proofs.UnitDistanceEight
