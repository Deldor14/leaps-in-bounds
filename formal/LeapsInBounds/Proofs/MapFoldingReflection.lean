module

public import LeapsInBounds.Proofs.MapFoldingIntervals
import Mathlib.Tactic

namespace LeapsInBounds.Proofs.MapFoldingReflection

open MapFoldingEnumeration MapFoldingIntervals MapFoldingPacked

/-- Reverse cyclic order while keeping the distinguished first level at zero. -/
@[expose] public def reflectRank (k x : ℕ) := if x = 0 then 0 else k - x
@[expose] public def reflect (p : List ℕ) := p.map (reflectRank p.length)

private lemma rank_lt {k x : ℕ} (h : x < k) : reflectRank k x < k := by
  unfold reflectRank; split <;> omega

private lemma invol {k x : ℕ} (h : x < k) : reflectRank k (reflectRank k x) = x := by
  unfold reflectRank; split_ifs <;> omega

private lemma flip_l (a b c d : ℕ) : crossb a b c d = crossb b a c d := by
  simp only [crossb, min_comm a b, max_comm a b]
private lemma flip_r (a b c d : ℕ) : crossb a b c d = crossb a b d c := by
  simp only [crossb, min_comm c d, max_comm c d]
private lemma flip_pairs (a b c d : ℕ) : crossb a b c d = crossb c d a b := by
  unfold crossb; rw [Bool.or_comm]

private lemma ordered {k a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hd : d < k) :
    crossb (reflectRank k a) (reflectRank k c) (reflectRank k b) (reflectRank k d) = true := by
  simp [reflectRank, crossb, show b ≠ 0 by omega, show c ≠ 0 by omega, show d ≠ 0 by omega]
  split <;> omega

private lemma cross_forward {k a b c d : ℕ} (ha : a < k) (hb : b < k)
    (hc : c < k) (hd : d < k) (h : crossb a b c d = true) :
    crossb (reflectRank k a) (reflectRank k b) (reflectRank k c) (reflectRank k d) = true := by
  have sorted {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hb : b < k) (hd : d < k)
      (h : crossb a b c d = true) :
      crossb (reflectRank k a) (reflectRank k b) (reflectRank k c) (reflectRank k d) = true := by
    simp [crossb, min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] at h
    rcases h with ⟨⟨h₁,h₂⟩,h₃⟩ | ⟨⟨h₁,h₂⟩,h₃⟩
    · exact ordered h₁ h₂ h₃ hd
    · rw [flip_pairs]; exact ordered h₁ h₂ h₃ hb
  rcases Nat.le_total a b with hab | hba <;> rcases Nat.le_total c d with hcd | hdc
  · exact sorted hab hcd hb hd h
  · rw [flip_r] at h ⊢; exact sorted hab hdc hb hc h
  · rw [flip_l] at h ⊢; exact sorted hba hcd ha hd h
  · rw [flip_l,flip_r] at h ⊢; exact sorted hba hdc ha hc h

private lemma cross_reflect {k a b c d : ℕ} (ha : a < k) (hb : b < k) (hc : c < k) (hd : d < k) :
    crossb (reflectRank k a) (reflectRank k b) (reflectRank k c) (reflectRank k d) = crossb a b c d := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_, cross_forward ha hb hc hd⟩
  simpa only [invol ha, invol hb, invol hc, invol hd] using
    cross_forward (rank_lt ha) (rank_lt hb) (rank_lt hc) (rank_lt hd) h

private lemma tests_reflect {p : List ℕ} (hpos : 0 < p.length) (hp : ∀ x ∈ p, x < p.length)
    (tests : List Rule) : tests.all (fun r => r.ok (reflect p)) = tests.all (fun r => r.ok p) := by
  congr 1; funext r
  have get (i : ℕ) : (reflect p).getD i 0 = reflectRank p.length (p.getD i 0) := by
    simp only [reflect, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases p[i]? <;> rfl
  have bound (i : ℕ) : p.getD i 0 < p.length := by
    by_cases h : i < p.length
    · simpa [List.getD_eq_getElem?_getD, h] using hp _ (List.getElem_mem h)
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : p.length ≤ i)] using hpos
  simp only [Rule.ok, get, cross_reflect (bound _) (bound _) (bound _) (bound _)]

private lemma child_length (p : List ℕ) (r : ℕ) : (addRank p r).length = p.length+1 := by
  simp [addRank]

private lemma child_bound {p : List ℕ} (hp : ∀ x ∈ p, x < p.length) {r : ℕ} (hr : r ≤ p.length) :
    ∀ x ∈ addRank p r, x < (addRank p r).length := by
  intro x hx
  rw [child_length]; simp only [addRank, List.mem_append, List.mem_map, List.mem_singleton] at hx
  rcases hx with ⟨y,hy,rfl⟩ | rfl
  · have := hp y hy; unfold raiseRank; split <;> omega
  · omega

private lemma reflect_child {p : List ℕ} (hp : ∀ x ∈ p, x < p.length) {r : ℕ}
    (hr : 0 < r) (hr' : r ≤ p.length) :
    reflect (addRank p r) = addRank (reflect p) (p.length+1-r) := by
  simp only [reflect, addRank, List.length_append, List.length_map, List.length_singleton, List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left; intro x hx
    have xlt := hp x hx
    simp only [Function.comp_apply, reflectRank, raiseRank]
    split_ifs <;> first | contradiction | omega
  · simp [reflectRank, Nat.ne_of_gt hr]

private def gaps (k : ℕ) := List.range' 1 k

private lemma reversed (k : ℕ) : ((gaps k).map (fun r => k+1-r)).Perm (gaps k) := by
  have mem (r : ℕ) : r ∈ gaps k ↔ 1 ≤ r ∧ r ≤ k := by simp [gaps, List.mem_range'_1]; omega
  have nodup : (gaps k).Nodup := List.nodup_range' 1
  apply (List.perm_ext_iff_of_nodup (nodup.map_on ?_) nodup).2
  · intro r; simp only [List.mem_map, mem]; constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩; omega
    · intro ⟨hr,hr'⟩; exact ⟨k+1-r, ⟨by omega,by omega⟩,by omega⟩
  · intro x hx y hy he; have := (mem x).1 hx; have := (mem y).1 hy; omega

private lemma sum_filtered (p : α → Bool) (v : α → ℕ) (l : List α) :
    ((l.filter p).map v).sum = (l.map (fun x => if p x then v x else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h,ih]

private def branch (stage : List Rule) (rest : List (List Rule)) (p : List ℕ) (r : ℕ) :=
  if stage.all (fun u => u.ok (addRank p r)) then countInsertions rest (addRank p r) else 0

private lemma expand (stage : List Rule) (rest : List (List Rule)) (p : List ℕ) :
    countInsertions (stage::rest) p = ((gaps p.length).map (branch stage rest p)).sum := by
  simp only [countInsertions, extensions, sum_filtered, List.map_map, Function.comp_def, gaps]
  rfl

/-- Reversing the normalized stack leaves its number of legal completions unchanged. -/
public theorem count_reflect (tests : List (List Rule)) (p : List ℕ) (hp : ∀ x ∈ p, x < p.length) :
    countInsertions tests (reflect p) = countInsertions tests p := by
  induction tests generalizing p with
  | nil => rfl
  | cons stage rest ih =>
    have len : (reflect p).length = p.length := by simp [reflect]
    rw [expand, expand, len]
    have perm := ((reversed p.length).map (branch stage rest (reflect p))).sum_eq
    rw [← perm, List.map_map]
    apply congrArg List.sum; apply List.map_congr_left
    intro r hr
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hr
    have pos : 0 < r := by omega
    have cap : r ≤ p.length := by omega
    have ok := child_bound hp cap
    have check := tests_reflect (p := addRank p r) (by rw [child_length]; omega) ok stage
    simp only [Function.comp_apply, branch, ← reflect_child hp pos cap, check, ih _ ok]

/-- Packed interval searches can reuse the count already verified for a reflected prefix. -/
public theorem packed_count_reflect (tests : List (List Rule)) (p : List ℕ)
    (width : p.length + tests.length ≤ 16) (hp : ∀ x ∈ p, x < p.length) :
    countGaps (tests.map (·.map packRule)) p.length (encode (reflect p)) (16^p.length) =
    countGaps (tests.map (·.map packRule)) p.length (encode p) (16^p.length) := by
  have len : (reflect p).length = p.length := by simp [reflect]
  have hb (x : ℕ) (hx : x ∈ reflect p) : x < (reflect p).length := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [len]; exact rank_lt (hp _ hy)
  have h := countGaps_cardinality tests (reflect p) (len ▸ width) hb
  rw [len] at h
  rw [h, countGaps_cardinality tests p width hp, length_insertions, length_insertions, count_reflect tests p hp]

end LeapsInBounds.Proofs.MapFoldingReflection
