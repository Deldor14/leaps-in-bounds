module

public import LeapsInBounds.Proofs.DiskCoveringCells
import Mathlib.Tactic

/-! # Exact certificates for clipped nearest-site polygons

For each site the certificate lists a cyclic sequence of bounding lines.
Adjacent intersections give rational corners. The checker proves that
the sides follow from the cell inequalities and that the fan triangles
are counterclockwise and have all their vertices in the required disk.
No assertion that the list is a full Voronoi diagram is needed. -/

@[expose] public section

namespace LeapsInBounds.Proofs.DiskCoveringRationalFan

open DiskCoveringCells

abbrev QPoint := ℚ × ℚ

def realPoint (p : QPoint) : Point := (p.1, p.2)

def normSq (p : QPoint) := p.1^2 + p.2^2

def distSq (a b : QPoint) := (a.1-b.1)^2 + (a.2-b.2)^2

def orient (a b c : QPoint) :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

structure Line where
  x : ℚ
  y : ℚ
  h : ℚ

private def Holds (l : Line) (p : Point) : Prop :=
  (l.x : ℝ)*p.1 + (l.y : ℝ)*p.2 ≤ l.h

inductive Side (n : ℕ) where
  | cap (j : Fin n)
  | near (j : Fin n)

def line {n} (s : Fin n → QPoint) (r : ℚ) (i : Fin n) : Side n → Line
  | .cap j => ⟨2*(s j).1, 2*(s j).2, 1 + normSq (s j) - r^2⟩
  | .near j => ⟨2*((s j).1-(s i).1), 2*((s j).2-(s i).2), normSq (s j)-normSq (s i)⟩

private theorem line_holds {n} {s : Fin n → QPoint} {r : ℚ} {i p}
    (h : Cell (fun j => realPoint (s j)) r i p) (e : Side n) : Holds (line s r i e) p := by
  cases e with
  | cap j =>
    have H := h.1 j
    simp only [Holds, line, normSq, realPoint, score] at H ⊢
    push_cast
    linarith only [H]
  | near j =>
    have H := h.2 j
    simp only [Holds, line, normSq, realPoint, score] at H ⊢
    push_cast
    linarith only [H]

def intersection (a b : Line) : QPoint :=
  let d := a.x*b.y - b.x*a.y
  ((a.h*b.y-b.h*a.y)/d, (a.x*b.h-b.x*a.h)/d)

structure Corner (n : ℕ) where
  pt : QPoint
  side : Side n

def corners {n} (s : Fin n → QPoint) (r : ℚ) (i : Fin n) (edges : List (Side n)) :
    List (Corner n) :=
  edges.zipWith (fun a b => ⟨intersection (line s r i a) (line s r i b), b⟩) (edges.rotate 1)

def edgeOK (a b : QPoint) (l : Line) : Bool :=
  let u := b.2-a.2
  let v := a.1-b.1
  let k := if l.x = 0 then v/l.y else u/l.x
  decide (0 ≤ k ∧ k*l.x = u ∧ k*l.y = v ∧ k*l.h ≤ u*a.1+v*a.2)

private theorem edge_sound (a b : QPoint) (l : Line) {p : Point} (h : Holds l p)
    (ok : edgeOK a b l = true) : 0 ≤ turn (realPoint a) (realPoint b) p := by
  let k := if l.x = 0 then (a.1-b.1)/l.y else (b.2-a.2)/l.x
  obtain ⟨hk, hx, hy, hh⟩ : 0 ≤ k ∧ k*l.x=b.2-a.2 ∧ k*l.y=a.1-b.1 ∧
      k*l.h ≤ (b.2-a.2)*a.1+(a.1-b.1)*a.2 := of_decide_eq_true ok
  have K : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  have X : (k : ℝ)*l.x = (b.2 : ℝ)-a.2 := by exact_mod_cast hx
  have Y : (k : ℝ)*l.y = (a.1 : ℝ)-b.1 := by exact_mod_cast hy
  have H : (k : ℝ)*l.h ≤ ((b.2 : ℝ)-a.2)*a.1+((a.1 : ℝ)-b.1)*a.2 := by exact_mod_cast hh
  have U := mul_le_mul_of_nonneg_left h K
  change (k : ℝ)*((l.x : ℝ)*p.1+(l.y : ℝ)*p.2) ≤ _ at U
  rw [mul_add, ← mul_assoc, ← mul_assoc, X, Y] at U
  simp only [turn, realPoint]
  linarith only [H,U]

def step {n} (s : Fin n → QPoint) (r : ℚ) (i : Fin n) (a b c : Corner n) : Bool :=
  decide (0 < orient a.pt b.pt c.pt ∧ distSq c.pt (s i) ≤ r^2) &&
    edgeOK b.pt c.pt (line s r i b.side)

def fan {n} (s : Fin n → QPoint) (r : ℚ) (i : Fin n) (a b c : Corner n) :
    List (Corner n) → Bool
  | [] => step s r i a b c && edgeOK c.pt a.pt (line s r i c.side)
  | d :: ds => step s r i a b c && fan s r i a c d ds

private theorem ball_cast {v o : QPoint} {r : ℚ} (h : distSq v o ≤ r^2) :
    sqDist (realPoint v) (realPoint o) ≤ (r : ℝ)^2 := by
  simpa only [realPoint,sqDist,distSq, Rat.cast_add,Rat.cast_sub,Rat.cast_pow] using
    (Rat.cast_le (K := ℝ)).mpr h

private theorem det_cast {a b c : QPoint} (h : 0 < orient a b c) :
    0 < turn (realPoint a) (realPoint b) (realPoint c) := by
  simpa only [turn,realPoint,orient,Rat.cast_zero,Rat.cast_sub,Rat.cast_mul] using
    (Rat.cast_lt (K := ℝ)).mpr h

private theorem triangle_sound {n} {s : Fin n → QPoint} {r : ℚ} {i p}
    (h : Cell (fun j => realPoint (s j)) r i p) (a b c : Corner n)
    (hs : step s r i a b c = true)
    (start : 0 ≤ turn (realPoint a.pt) (realPoint b.pt) p)
    (close : 0 ≤ turn (realPoint c.pt) (realPoint a.pt) p)
    (ha : distSq a.pt (s i) ≤ r^2) (hb : distSq b.pt (s i) ≤ r^2) :
    sqDist p (realPoint (s i)) ≤ (r:ℝ)^2 := by
  obtain ⟨hs₁, hs₂⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨det, hc⟩ := of_decide_eq_true hs₁
  exact triangle _ _ _ _ _ _ (det_cast det)
    (edge_sound _ _ _ (line_holds h b.side) hs₂) close start
    (ball_cast ha) (ball_cast hb) (ball_cast hc)

private theorem fan_sound {n} {s : Fin n → QPoint} {r : ℚ} {i p}
    (h : Cell (fun j => realPoint (s j)) r i p) (a b c : Corner n) (tail : List (Corner n))
    (ok : fan s r i a b c tail = true)
    (start : 0 ≤ turn (realPoint a.pt) (realPoint b.pt) p)
    (ha : distSq a.pt (s i) ≤ r^2) (hb : distSq b.pt (s i) ≤ r^2) :
    sqDist p (realPoint (s i)) ≤ (r:ℝ)^2 := by
  induction tail generalizing b c with
  | nil =>
    obtain ⟨hs, hc⟩ := Bool.and_eq_true_iff.mp ok
    exact triangle_sound h a b c hs start (edge_sound _ _ _ (line_holds h c.side) hc) ha hb
  | cons d ds ih =>
    obtain ⟨hs, hd⟩ := Bool.and_eq_true_iff.mp ok
    by_cases close : 0 ≤ turn (realPoint c.pt) (realPoint a.pt) p
    · exact triangle_sound h a b c hs start close ha hb
    · have hca := turn_swap (realPoint c.pt) (realPoint a.pt) p
      have hc := (of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1).2
      exact ih c d hd (by linarith only [hca,lt_of_not_ge close]) hc

/-- Verify a cyclic list of constraints for a single nearest-site cell. -/
def checkCell {n} (s : Fin n → QPoint) (r : ℚ) (i : Fin n) (edges : List (Side n)) : Bool :=
  match corners s r i edges with
  | a :: b :: c :: rest =>
    decide (distSq a.pt (s i) ≤ r^2 ∧ distSq b.pt (s i) ≤ r^2) &&
      edgeOK a.pt b.pt (line s r i a.side) && fan s r i a b c rest
  | _ => false

/-- A checked list of sides for each site yields a covering in the Euclidean plane. -/
theorem certified {n} [NeZero n] (s : Fin n → QPoint) (r : ℚ) (hr : 0 ≤ r)
    (edges : Fin n → List (Side n)) (hc : ∀ i, checkCell s r i (edges i) = true) :
    DiskCovering.UpperBound n (r : ℝ) := by
  apply cover (fun j => realPoint (s j)) _ (by exact_mod_cast hr)
  intro i p h
  have ok := hc i
  unfold checkCell at ok
  split at ok
  next a b c ds _ =>
    obtain ⟨ab,hf⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hab,he⟩ := Bool.and_eq_true_iff.mp ab
    obtain ⟨ha,hb⟩ := of_decide_eq_true hab
    exact fan_sound h a b c ds hf (edge_sound _ _ _ (line_holds h a.side) he) ha hb
  contradiction

end LeapsInBounds.Proofs.DiskCoveringRationalFan
