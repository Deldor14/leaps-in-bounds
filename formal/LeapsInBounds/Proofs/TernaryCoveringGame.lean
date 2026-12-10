module

public import LeapsInBounds.Proofs.TernaryCoveringSphere
import Mathlib.Tactic

/-! A finite obstruction for the partition game of Haas, Halupczok and
Schlage-Puchta, "Lower bounds for q-ary codes with large covering radius",
Electronic Journal of Combinatorics 16 (2009), R133, Theorem 9 and Table 1.
A profile counts rows requiring one through six further matches. A row that
needs more matches than there are remaining columns is omitted. -/

namespace LeapsInBounds.Proofs.TernaryCoveringGame
open Finset TernaryCoveringCode TernaryCoveringSphere

private abbrev Digit := Fin 3
variable {M : ℕ}
private abbrev Row (M : ℕ) := Fin M
private abbrev Family (M t : ℕ) := Row M → Fin t → Digit
private structure Profile where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  deriving DecidableEq

private def tab (g : Fin 6 → ℕ) : Profile := ⟨g 0,g 1,g 2,g 3,g 4,g 5⟩
private def atTier (p : Profile) : Fin 6 → ℕ := ![p.a,p.b,p.c,p.d,p.e,p.f]
private theorem at_tab (g : Fin 6 → ℕ) (j : Fin 6) : atTier (tab g) j = g j := by
  fin_cases j <;> rfl
private theorem profile_ext {p q : Profile} (h : ∀ j, atTier p j = atTier q j) : p = q := by
  cases p; cases q
  exact Profile.mk.injEq .. |>.mpr ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩

private def total (p : Profile) := p.a+p.b+p.c+p.d+p.e+p.f
private def dot (p q : Profile) := p.a*q.a + p.b*q.b + p.c*q.c + p.d*q.d + p.e*q.e + p.f*q.f
private theorem total_eq (p : Profile) : total p = ∑ j, atTier p j := by
  simp [Fin.sum_univ_succ,atTier,total,Nat.add_assoc]
private theorem dot_eq (p q : Profile) : dot p q = ∑ j, atTier p j * atTier q j := by
  simp [Fin.sum_univ_succ,atTier,dot,Nat.add_assoc]

private def ballWeight (t j : ℕ) := if j < t then volume t (t-(j+1)) else 0
private def weights (t : ℕ) := tab (fun j => ballWeight t j.val)

private noncomputable def count (p : Row M → Prop) : ℕ := by
  classical exact ∑ i, if p i then 1 else 0
private theorem count_mono {p q : Row M → Prop} (h : ∀ i, p i → q i) : count p ≤ count q := by
  classical
  apply sum_le_sum
  intro i _
  by_cases hp : p i <;> simp [hp, h i]
private noncomputable def tally (t : ℕ) (need : Row M → ℕ) (keep : Row M → Prop) : Profile :=
  tab fun j => count (fun i => need i = j.val+1 ∧ j.val<t ∧ keep i)
private def Covers {t : ℕ} (f : Family M t) (need : Row M → ℕ) :=
  ∀ y : Fin t → Digit, ∃ i, hammingDist y (f i) + need i ≤ t
private def Balanced {t : ℕ} (m : ℕ) (f : Family M t) :=
  ∀ j z, m ≤ count (fun i => f i j = z)
private def Realizes (M t m : ℕ) (s : Profile) := ∃ (f : Family M t) (need : Row M → ℕ),
  (∀ i, 1 ≤ need i ∧ need i ≤ 6) ∧ Balanced m f ∧ Covers f need ∧ tally t need (fun _ => True) = s

private theorem covers_volume {t : ℕ} {f : Family M t} {need : Row M → ℕ}
    (hn : ∀ i, 1 ≤ need i ∧ need i ≤ 6) (hc : Covers f need) :
    3^t ≤ dot (tally t need (fun _ => True)) (weights t) := by
  classical
  let balls (i : Row M) : Finset (Fin t → Digit) :=
    if need i ≤ t then ball (f i) (t-need i) else ∅
  have cov : (univ : Finset (Fin t → Digit)) ⊆ univ.biUnion balls := by
    intro w _
    obtain ⟨i,hi⟩ := hc w
    have H : need i ≤ t := by omega
    exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [balls,H,mem_ball] using
      (show hammingDist w (f i) ≤ t-need i by omega)⟩
  have hb := (card_le_card cov).trans (card_biUnion_le : (univ.biUnion balls).card ≤ _)
  rw [dot_eq]
  simp only [tally, weights, at_tab, count, sum_mul]
  rw [sum_comm]
  calc
    3^t ≤ ∑ i, (balls i).card := by simpa using hb
    _ = _ := by
      apply sum_congr rfl
      intro i _
      let j : Fin 6 := ⟨need i - 1, by have := hn i; omega⟩
      have hj : need i = j.val+1 := by dsimp [j]; have := hn i; omega
      rw [sum_eq_single j]
      · by_cases H : need i ≤ t
        · have hjt : j.val<t := by omega
          simp [balls,card_ball,hj,hjt,ballWeight]
        · have hjt : ¬ j.val<t := by omega
          simp [balls,H,hjt]
      · intro b _ hbj
        have hne : need i ≠ b.val+1 := by
          intro h; apply hbj; apply Fin.ext; omega
        simp [hne]
      · simp

private theorem total_tally (t : ℕ) (need : Row M → ℕ) (keep : Row M → Prop)
    (hn : ∀ i, 1 ≤ need i ∧ need i ≤ 6) :
    total (tally t need keep) = count (fun i => need i ≤ t ∧ keep i) := by
  classical
  rw [total_eq]
  simp only [tally, at_tab, count]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let j : Fin 6 := ⟨need i - 1, by have := hn i; omega⟩
  have hj : need i = j.val+1 := by dsimp [j]; have := hn i; omega
  rw [sum_eq_single j]
  · simp [hj]
  · intro b _ hbj
    have hne : need i ≠ b.val+1 := by intro h; apply hbj; apply Fin.ext; omega
    simp [hne]
  · simp

private theorem color_split (p : Row M → Prop) (col : Row M → Digit) :
    count (fun i => p i ∧ col i = 0) + count (fun i => p i ∧ col i = 1) +
    count (fun i => p i ∧ col i = 2) = count p := by
  classical
  simp only [count, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases (show col i = 0 ∨ col i = 1 ∨ col i = 2 from (show ∀ z : Digit, z = 0 ∨ z = 1 ∨ z = 2 by decide) (col i)) with h|h|h <;> simp [h]

private def child (t : ℕ) (s p : Profile) := tab fun j =>
  if j.val<t then atTier s j - atTier p j +
    (if h : j.val+1<6 then atTier p ⟨j.val+1,h⟩ else 0) else 0
private def tailNeed (need : Row M → ℕ) (col : Row M → Digit) (z : Digit) (i : Row M) :=
  if col i = z then need i-1 else need i

private theorem child_spec (t : ℕ) (need : Row M → ℕ) (col : Row M → Digit) (z : Digit)
    (hn : ∀ i, need i ≤ 6) :
    tally t (tailNeed need col z) (fun _ => True) =
      child t (tally (t+1) need (fun _ => True)) (tally (t+1) need (fun i => col i = z)) := by
  classical
  apply profile_ext
  intro j
  simp only [child,tally,at_tab]
  split_ifs with hj hk
  · have h₀ : j.val < t+1 := by omega
    have h₁ : j.val+1 < t+1 := by omega
    simp only [h₀,h₁,and_true,true_and]
    have hsub := count_mono (p := fun i => need i = j.val+1 ∧ col i=z)
      (q := fun i => need i=j.val+1) (fun _ h => h.1)
    suffices H : count (fun i => tailNeed need col z i = j.val+1) +
        count (fun i => need i = j.val+1 ∧ col i = z) =
        count (fun i => need i = j.val+1) + count (fun i => need i = j.val+1+1 ∧ col i = z) by
      simp only [hj,and_true]
      omega
    simp only [count, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : col i=z <;> simp [h,tailNeed]; split_ifs <;> omega
  · have h₀ : j.val<t+1 := by omega
    simp only [hj,h₀,and_true,true_and,add_zero]
    have hsub := count_mono (p := fun i => need i = j.val+1 ∧ col i=z)
      (q := fun i => need i=j.val+1) (fun _ h => h.1)
    suffices H : count (fun i => tailNeed need col z i = j.val+1) +
        count (fun i => need i = j.val+1 ∧ col i=z) = count (fun i => need i=j.val+1) by omega
    simp only [count, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have := hn i
    have := j.isLt
    by_cases h : col i=z <;> simp [h,tailNeed]; split_ifs <;> omega
  · simp [hj,count]

private theorem covers_tail {t : ℕ} {f : Family M (t+1)} {need : Row M → ℕ}
    (hc : Covers f need) (hn : ∀ i, 1 ≤ need i) (z : Digit) :
    Covers (fun i => Fin.tail (f i)) (tailNeed need (fun i => f i 0) z) := by
  intro w
  obtain ⟨i,hi⟩ := hc (Fin.cons z w)
  refine ⟨i,?_⟩
  rw [hammingDist_eq_tail,Fin.cons_zero,Fin.tail_cons] at hi
  have := hn i
  by_cases h : f i 0 = z <;> simp [tailNeed,h,Ne.symm] at * <;> omega

private theorem count_pos {p : Row M → Prop} {i : Row M} (h : p i) : 0 < count p := by
  classical
  calc 0 < (if p i then 1 else 0 : ℕ) := by simp [h]
       _ ≤ ∑ j : Row M, (if p j then 1 else 0 : ℕ) :=
         single_le_sum (f := fun j : Row M => (if p j then 1 else 0 : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ i)

private theorem child_real {t m : ℕ} (f : Family M (t+1)) (need : Row M → ℕ)
    (hn : ∀ i, 1 ≤ need i ∧ need i ≤ 6) (hb : Balanced m f) (hc : Covers f need)
    (z : Digit) (hz : (tally (t+1) need (fun i => f i 0 = z)).a = 0) :
    Realizes M t m (child t (tally (t+1) need (fun _ => True)) (tally (t+1) need (fun i => f i 0=z))) := by
  classical
  refine ⟨fun i => Fin.tail (f i),tailNeed need (fun i => f i 0) z,?_,
    fun j a => hb j.succ a,covers_tail hc (fun i => (hn i).1) z,child_spec _ _ _ _ (fun i => (hn i).2)⟩
  intro i
  have hi := hn i
  simp only [tailNeed]
  split_ifs with h
  · have H : need i ≠ 1 := by
      intro he
      change count (fun i => need i = 1 ∧ 0 < t+1 ∧ f i 0 = z) = 0 at hz
      exact (Nat.not_lt_zero _) (hz ▸ count_pos (p := fun r => need r = 1 ∧ 0 < t+1 ∧ f r 0 = z)
        (i := i) ⟨he,by omega,h⟩)
    omega
  · exact hi

private theorem total_true : count (fun _ : Row M => True) = M := by simp [count,Row]
private theorem class_small {t m : ℕ} {f : Family M t} (hb : Balanced m f)
    (j : Fin t) (z : Digit) : count (fun i => f i j=z) + 2*m ≤ M := by
  have H := color_split (fun _ => True) (fun i => f i j)
  simp only [true_and,total_true] at H
  have h₀ := hb j 0
  have h₁ := hb j 1
  have h₂ := hb j 2
  rcases (show ∀ z : Digit, z=0 ∨ z=1 ∨ z=2 by decide) z with rfl|rfl|rfl <;> omega
private theorem class_pad (t : ℕ) (need : Row M → ℕ) (p : Row M → Prop) :
    count p + count (fun i => need i ≤ t ∧ True) ≤
      count (fun i => need i ≤ t ∧ p i) + M := by
  classical
  conv_rhs => rhs; rw [← total_true (M := M)]
  simp only [count, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : need i ≤ t <;> by_cases k : p i <;> simp [h,k]

private def picks (s : Profile) : List Profile := do
  let a ← List.range (s.a+1)
  let b ← List.range (s.b+1)
  let c ← List.range (s.c+1)
  let d ← List.range (s.d+1)
  let e ← List.range (s.e+1)
  let f ← List.range (s.f+1)
  return ⟨a,b,c,d,e,f⟩
private theorem mem_picks {p s : Profile} (h : ∀ j, atTier p j ≤ atTier s j) : p ∈ picks s := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  have ha := Nat.lt_succ_of_le (h 0)
  have hb := Nat.lt_succ_of_le (h 1)
  have hc := Nat.lt_succ_of_le (h 2)
  have hd := Nat.lt_succ_of_le (h 3)
  have he := Nat.lt_succ_of_le (h 4)
  have hf := Nat.lt_succ_of_le (h 5)
  simp [picks, List.bind_eq_flatMap, List.pure_def, atTier] at *
  exact ⟨ha,hb,hc,hd,he,hf⟩

-- Base 64 turns a componentwise partition into an integer sum. The proof
-- uses only the forward implication, so decoding is unnecessary.
private def packed (p : Profile) : ℕ :=
  p.f + 64*(p.e + 64*(p.d + 64*(p.c + 64*(p.b + 64*p.a))))
private theorem pack_split (t : ℕ) (need : Row M → ℕ) (col : Row M → Digit) :
    let P := fun z => tally t need (fun i => col i = z)
    packed (P 0)+packed (P 1)+packed (P 2)=packed (tally t need (fun _ => True)) := by
  dsimp only
  have H (k : Fin 6) := color_split (fun i => need i = k.val+1 ∧ k.val<t) col
  simp only [and_assoc] at H
  simp only [packed,tally,tab,and_true,Fin.val_zero,Fin.val_one,Fin.isValue]
  have h₀ := H 0; have h₁ := H 1; have h₂ := H 2
  have h₃ := H 3; have h₄ := H 4; have h₅ := H 5
  simp only [Fin.val_zero,Fin.val_one] at h₀ h₁
  omega

-- A color class has size between m and M−2m. An omitted row may fill
-- a class without contributing an active match. When no row has finished,
-- the child must pass the volume bound and avoid every excluded profile.
private def qualified (M t m : ℕ) (s p : Profile) (bad : List Profile) (wts : Profile) : Bool :=
  total p+2*m ≤ M && m+total s ≤ total p+M &&
  (p.a != 0 || (let q := child t s p; 3^t ≤ dot q wts && !(bad.contains q)))
private def possible (M t m : ℕ) (s : Profile) (bad : List Profile) : List ℕ :=
  let wts := weights t
  ((picks s).filter fun p => qualified M t m s p bad wts).map packed
private theorem pick_mem {t m : ℕ} (f : Family M (t+1)) (need : Row M → ℕ)
    (hn : ∀ i, 1 ≤ need i ∧ need i ≤ 6) (hb : Balanced m f) (hc : Covers f need)
    (bad : List Profile) (ih : ∀ q ∈ bad, ¬Realizes M t m q) (z : Digit) :
    packed (tally (t+1) need (fun i => f i 0=z)) ∈
      possible M t m (tally (t+1) need (fun _ => True)) bad := by
  classical
  let s := tally (t+1) need (fun _ => True)
  let p := tally (t+1) need (fun i => f i 0=z)
  have hm : p ∈ picks s := mem_picks (fun j => by
    simp only [p,s,tally,at_tab]; apply count_mono; tauto)
  have hmax : total p+2*m ≤ M := by
    have H := class_small hb 0 z
    rw [total_tally _ _ _ hn]
    exact (Nat.add_le_add_right (count_mono (fun _ h => h.2)) _).trans H
  have hmin : m+total s ≤ total p+M := by
    simp only [s,p,total_tally _ _ _ hn]
    exact (Nat.add_le_add_right (hb 0 z) _).trans (class_pad _ _ _)
  apply List.mem_map.mpr
  refine ⟨p,List.mem_filter.mpr ⟨hm,?_⟩,rfl⟩
  simp only [qualified,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  refine ⟨⟨hmax,hmin⟩,?_⟩
  by_cases hz : p.a=0
  · have H := child_real f need hn hb hc z hz
    obtain ⟨g,b,hb',_,hc',he⟩ := H
    have vol := covers_volume hb' hc'
    rw [he] at vol
    right
    refine ⟨vol,?_⟩
    simpa using (show child t s p ∉ bad from fun h => ih _ h (child_real f need hn hb hc z hz))
  · left; simpa using hz

-- Two pointers test pair sums in an ascending and a descending list.
private def noPair : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | _+1, _, [], _ => true
  | _+1, _, _, [] => true
  | k+1, v, a::as, b::bs =>
    if a+b < v then noPair k v as (b::bs)
    else if v < a+b then noPair k v (a::as) bs else false

private theorem noPair_sound {k v : ℕ} {a b : List ℕ}
    (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≥ ·))
    (h : noPair k v a b = true) : ∀ x ∈ a, ∀ y ∈ b, x+y ≠ v := by
  induction k generalizing a b with
  | zero => simp [noPair] at h
  | succ k ih =>
    cases a with
    | nil => simp
    | cons a as =>
      cases b with
      | nil => simp
      | cons b bs =>
        simp only [noPair] at h
        obtain ⟨ha₀,ha₁⟩ := List.pairwise_cons.mp ha
        obtain ⟨hb₀,hb₁⟩ := List.pairwise_cons.mp hb
        split at h
        · intro x hx y hy
          rcases List.mem_cons.mp hx with rfl|hx
          · rcases List.mem_cons.mp hy with rfl|hy
            · omega
            · have := hb₀ y hy; omega
          · exact ih ha₁ (List.pairwise_cons.mpr ⟨hb₀,hb₁⟩) h x hx y hy
        · split at h
          · intro x hx y hy
            rcases List.mem_cons.mp hy with rfl|hy
            · rcases List.mem_cons.mp hx with rfl|hx
              · omega
              · have := ha₀ x hx; omega
            · exact ih (List.pairwise_cons.mpr ⟨ha₀,ha₁⟩) hb₁ h x hx y hy
          · contradiction

private def noTriple (xs : List ℕ) (v : ℕ) :=
  xs.all fun x => v < x || noPair (2*xs.length+1) (v-x) xs xs.reverse
private theorem not_real {t m : ℕ} {s : Profile} (bad : List Profile)
    (ih : ∀ q ∈ bad, ¬Realizes M t m q) {xs : List ℕ} (entries : possible M t m s bad = xs)
    (ordered : xs.Pairwise (· ≤ ·)) (chk : noTriple xs (packed s) = true) :
    ¬Realizes M (t+1) m s := by
  rintro ⟨f,need,hn,hb,hc,rfl⟩
  let val (z : Digit) := packed (tally (t+1) need (fun i => f i 0=z))
  have mem (z : Digit) : val z ∈ xs := entries ▸ pick_mem f need hn hb hc bad ih z
  have H := List.all_eq_true.mp chk (val 0) (mem 0)
  have he : val 0+val 1+val 2 = _ := pack_split (t+1) need (fun i => f i 0)
  simp only [Bool.or_eq_true] at H
  rcases H with H|H
  · have := of_decide_eq_true H; omega
  · have H' := noPair_sound ordered (List.pairwise_reverse.mpr ordered) H
      (val 1) (mem 1) (val 2) (List.mem_reverse.mpr (mem 2))
    omega
private abbrev Layer := List (Profile × List Profile)
private def profiles (layer : Layer) := layer.map Prod.fst

private def verifies (M t m : ℕ) (previous : List Profile) (entry : Profile × List Profile) : Bool :=
  let xs := possible M t m entry.1 entry.2
  entry.2.all (fun q => previous.contains q) && decide (xs.Pairwise (· ≤ ·)) &&
    noTriple xs (packed entry.1)

private theorem verify_layer {t m : ℕ} {previous : List Profile} {layer : Layer}
    (ih : ∀ q ∈ previous, ¬ Realizes M t m q) (chk : layer.all (verifies M t m previous) = true) :
    ∀ q ∈ profiles layer, ¬ Realizes M (t+1) m q := by
  intro q hq
  obtain ⟨⟨s,bad⟩,he,rfl⟩ := List.mem_map.mp hq
  have H := List.all_eq_true.mp chk (s,bad) he
  simp only [verifies,Bool.and_eq_true,decide_eq_true_eq] at H
  exact not_real bad (fun q h => ih q (by simpa using List.all_eq_true.mp H.1.1 q h))
    rfl H.1.2 H.2

-- Each line gives one profile and the child profiles needed to rule out all
-- three-way splits. Lean generates the possible parts and checks the obstruction.

section
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
private def layer_4_2 : Layer := [
  (⟨2,0,0,0,0,0⟩,[])]

private theorem layer_4_2_sound : ∀ q ∈ profiles layer_4_2, ¬Realizes 16 2 4 q :=
  verify_layer (t := 1) (previous := ([] : List Profile)) (by simp) (by decide +kernel)

private def layer_4_3 : Layer := [
  (⟨0,4,0,0,0,0⟩,[]),
  (⟨1,1,1,0,0,0⟩,[]),
  (⟨1,1,2,0,0,0⟩,[]),
  (⟨1,1,3,0,0,0⟩,[⟨2,0,0,0,0,0⟩])]

private theorem layer_4_3_sound : ∀ q ∈ profiles layer_4_3, ¬Realizes 16 3 4 q :=
  verify_layer (t := 2) (previous := (profiles layer_4_2)) layer_4_2_sound (by decide +kernel)

private def layer_4_4 : Layer := [
  (⟨0,1,5,3,0,0⟩,[]),
  (⟨0,1,5,4,0,0⟩,[]),
  (⟨0,2,1,6,0,0⟩,[⟨1,1,1,0,0,0⟩]),
  (⟨0,2,1,7,0,0⟩,[⟨1,1,1,0,0,0⟩]),
  (⟨0,2,1,8,0,0⟩,[⟨1,1,2,0,0,0⟩,⟨1,1,3,0,0,0⟩]),
  (⟨0,2,2,1,0,0⟩,[⟨1,1,2,0,0,0⟩]),
  (⟨0,2,2,2,0,0⟩,[⟨1,1,2,0,0,0⟩,⟨1,1,3,0,0,0⟩]),
  (⟨0,2,2,3,0,0⟩,[⟨1,1,2,0,0,0⟩,⟨1,1,3,0,0,0⟩]),
  (⟨0,2,2,4,0,0⟩,[⟨0,4,0,0,0,0⟩,⟨1,1,2,0,0,0⟩,⟨1,1,3,0,0,0⟩]),
  (⟨1,0,1,7,0,0⟩,[]),
  (⟨1,0,1,8,0,0⟩,[⟨1,1,1,0,0,0⟩]),
  (⟨1,0,1,9,0,0⟩,[⟨1,1,1,0,0,0⟩,⟨1,1,2,0,0,0⟩]),
  (⟨1,0,2,2,0,0⟩,[⟨1,1,1,0,0,0⟩,⟨1,1,2,0,0,0⟩]),
  (⟨1,0,2,3,0,0⟩,[⟨1,1,1,0,0,0⟩,⟨1,1,2,0,0,0⟩]),
  (⟨1,0,2,4,0,0⟩,[⟨1,1,1,0,0,0⟩,⟨1,1,2,0,0,0⟩,⟨1,1,3,0,0,0⟩]),
  (⟨1,0,2,5,0,0⟩,[⟨1,1,1,0,0,0⟩,⟨1,1,2,0,0,0⟩,⟨1,1,3,0,0,0⟩]),
  (⟨1,0,3,1,0,0⟩,[⟨1,1,2,0,0,0⟩,⟨1,1,3,0,0,0⟩])]

private theorem layer_4_4_sound : ∀ q ∈ profiles layer_4_4, ¬Realizes 16 4 4 q :=
  verify_layer (t := 3) (previous := (profiles layer_4_3)) layer_4_3_sound (by decide +kernel)

private def layer_4_5 : Layer := [
  (⟨0,0,4,3,6,0⟩,[]),
  (⟨0,0,4,3,7,0⟩,[]),
  (⟨0,0,4,4,4,0⟩,[⟨0,1,5,3,0,0⟩,⟨0,2,2,4,0,0⟩]),
  (⟨0,1,0,10,2,0⟩,[]),
  (⟨0,1,0,10,3,0⟩,[]),
  (⟨0,1,1,5,6,0⟩,[⟨1,0,1,7,0,0⟩]),
  (⟨0,1,1,5,7,0⟩,[⟨1,0,1,7,0,0⟩,⟨1,0,1,8,0,0⟩]),
  (⟨0,1,1,5,8,0⟩,[⟨0,1,5,3,0,0⟩,⟨1,0,1,7,0,0⟩,⟨1,0,1,8,0,0⟩]),
  (⟨0,1,1,6,2,0⟩,[⟨0,1,5,3,0,0⟩,⟨1,0,1,7,0,0⟩]),
  (⟨0,1,1,6,3,0⟩,[⟨0,1,5,3,0,0⟩,⟨0,2,1,6,0,0⟩,⟨1,0,1,7,0,0⟩]),
  (⟨0,1,1,6,6,0⟩,[⟨0,1,5,3,0,0⟩,⟨0,1,5,4,0,0⟩,⟨0,2,1,6,0,0⟩,⟨0,2,1,7,0,0⟩,⟨0,2,1,8,0,0⟩,⟨0,2,2,4,0,0⟩,⟨1,0,1,7,0,0⟩,⟨1,0,1,8,0,0⟩]),
  (⟨0,1,2,1,8,0⟩,[⟨0,2,1,6,0,0⟩,⟨0,2,1,7,0,0⟩,⟨0,2,1,8,0,0⟩]),
  (⟨0,1,2,1,9,0⟩,[⟨0,2,1,6,0,0⟩,⟨0,2,1,7,0,0⟩,⟨0,2,1,8,0,0⟩]),
  (⟨0,1,2,2,6,0⟩,[⟨0,2,1,6,0,0⟩,⟨0,2,1,7,0,0⟩,⟨0,2,1,8,0,0⟩,⟨0,2,2,1,0,0⟩,⟨0,2,2,2,0,0⟩,⟨0,2,2,3,0,0⟩,⟨0,2,2,4,0,0⟩]),
  (⟨1,0,0,2,13,0⟩,[]),
  (⟨1,0,0,3,9,0⟩,[⟨1,0,1,7,0,0⟩,⟨1,0,1,8,0,0⟩,⟨1,0,1,9,0,0⟩]),
  (⟨1,0,0,3,10,0⟩,[⟨1,0,1,7,0,0⟩,⟨1,0,1,8,0,0⟩,⟨1,0,1,9,0,0⟩]),
  (⟨1,0,0,4,7,0⟩,[⟨1,0,1,7,0,0⟩,⟨1,0,1,8,0,0⟩,⟨1,0,1,9,0,0⟩,⟨1,0,2,2,0,0⟩,⟨1,0,2,3,0,0⟩,⟨1,0,2,4,0,0⟩,⟨1,0,2,5,0,0⟩,⟨1,0,3,1,0,0⟩])]

private theorem layer_4_5_sound : ∀ q ∈ profiles layer_4_5, ¬Realizes 16 5 4 q :=
  verify_layer (t := 4) (previous := (profiles layer_4_4)) layer_4_4_sound (by decide +kernel)

private def layer_4_6 : Layer := [
  (⟨0,0,1,6,5,4⟩,[⟨0,0,4,3,6,0⟩,⟨0,0,4,3,7,0⟩,⟨0,0,4,4,4,0⟩,⟨0,1,1,5,7,0⟩]),
  (⟨0,0,2,2,9,3⟩,[⟨0,1,1,5,6,0⟩,⟨0,1,1,5,7,0⟩]),
  (⟨0,0,2,3,4,7⟩,[]),
  (⟨0,0,2,3,5,6⟩,[⟨0,0,4,3,6,0⟩,⟨0,0,4,3,7,0⟩,⟨0,1,1,5,6,0⟩,⟨0,1,1,5,7,0⟩,⟨0,1,1,5,8,0⟩]),
  (⟨0,1,0,2,9,4⟩,[⟨0,1,1,5,6,0⟩]),
  (⟨0,1,0,2,10,3⟩,[⟨0,1,0,10,2,0⟩,⟨0,1,1,5,6,0⟩,⟨0,1,1,5,7,0⟩,⟨1,0,0,2,13,0⟩]),
  (⟨0,1,0,2,11,2⟩,[⟨0,1,0,10,3,0⟩,⟨0,1,1,5,7,0⟩,⟨0,1,1,5,8,0⟩,⟨0,1,1,6,6,0⟩]),
  (⟨0,1,0,3,6,6⟩,[⟨0,1,1,5,6,0⟩,⟨0,1,1,5,7,0⟩,⟨0,1,1,6,2,0⟩,⟨0,1,1,6,3,0⟩,⟨0,1,2,1,8,0⟩,⟨0,1,2,1,9,0⟩,⟨0,1,2,2,6,0⟩,⟨1,0,0,3,9,0⟩,⟨1,0,0,3,10,0⟩,⟨1,0,0,4,7,0⟩])]

private theorem layer_4_6_sound : ∀ q ∈ profiles layer_4_6, ¬Realizes 16 6 4 q :=
  verify_layer (t := 5) (previous := (profiles layer_4_5)) layer_4_5_sound (by decide +kernel)

private def layer_4_7 : Layer := [
  (⟨0,0,0,4,6,6⟩,[⟨0,0,2,2,9,3⟩]),
  (⟨0,0,0,5,2,9⟩,[⟨0,0,2,3,4,7⟩]),
  (⟨0,0,1,1,8,6⟩,[]),
  (⟨0,0,1,1,9,5⟩,[⟨0,0,1,6,5,4⟩,⟨0,0,2,2,9,3⟩,⟨0,1,0,2,10,3⟩,⟨0,1,0,2,11,2⟩]),
  (⟨0,0,1,2,5,8⟩,[⟨0,0,1,6,5,4⟩,⟨0,0,2,2,9,3⟩,⟨0,0,2,3,4,7⟩,⟨0,0,2,3,5,6⟩,⟨0,1,0,2,9,4⟩,⟨0,1,0,2,10,3⟩,⟨0,1,0,2,11,2⟩,⟨0,1,0,3,6,6⟩])]

private theorem layer_4_7_sound : ∀ q ∈ profiles layer_4_7, ¬Realizes 16 7 4 q :=
  verify_layer (t := 6) (previous := (profiles layer_4_6)) layer_4_6_sound (by decide +kernel)

private def layer_4_8 : Layer := [
  (⟨0,0,0,1,7,8⟩,[⟨0,0,0,4,6,6⟩,⟨0,0,1,1,8,6⟩]),
  (⟨0,0,0,2,4,10⟩,[⟨0,0,0,4,6,6⟩,⟨0,0,0,5,2,9⟩,⟨0,0,1,1,8,6⟩,⟨0,0,1,1,9,5⟩,⟨0,0,1,2,5,8⟩])]

private theorem layer_4_8_sound : ∀ q ∈ profiles layer_4_8, ¬Realizes 16 8 4 q :=
  verify_layer (t := 7) (previous := (profiles layer_4_7)) layer_4_7_sound (by decide +kernel)

private def layer_4_9 : Layer := [
  (⟨0,0,0,0,4,12⟩,[⟨0,0,0,1,7,8⟩,⟨0,0,0,2,4,10⟩])]

private theorem layer_4_9_sound : ∀ q ∈ profiles layer_4_9, ¬Realizes 16 9 4 q :=
  verify_layer (t := 8) (previous := (profiles layer_4_8)) layer_4_8_sound (by decide +kernel)

private theorem at_4_9_00004c : ¬ Realizes 16 9 4 ⟨0,0,0,0,4,12⟩ :=
  layer_4_9_sound _ (by decide)

private def layer_5_4 : Layer := [
  (⟨0,1,5,3,0,0⟩,[]),
  (⟨0,1,5,4,0,0⟩,[]),
  (⟨0,1,5,5,0,0⟩,[]),
  (⟨0,2,1,7,0,0⟩,[]),
  (⟨0,2,1,8,0,0⟩,[]),
  (⟨0,2,1,9,0,0⟩,[]),
  (⟨0,2,1,10,0,0⟩,[]),
  (⟨1,0,1,9,0,0⟩,[]),
  (⟨1,0,1,10,0,0⟩,[]),
  (⟨1,0,1,11,0,0⟩,[]),
  (⟨1,0,1,12,0,0⟩,[]),
  (⟨1,0,1,13,0,0⟩,[])]

private theorem layer_5_4_sound : ∀ q ∈ profiles layer_5_4, ¬Realizes 16 4 5 q :=
  verify_layer (t := 3) (previous := ([] : List Profile)) (by simp) (by decide +kernel)

private def layer_5_5 : Layer := [
  (⟨0,0,3,8,2,0⟩,[]),
  (⟨0,0,3,8,4,0⟩,[]),
  (⟨0,0,4,3,7,0⟩,[]),
  (⟨0,0,4,3,8,0⟩,[]),
  (⟨0,0,4,3,9,0⟩,[]),
  (⟨0,0,4,4,6,0⟩,[⟨0,1,5,3,0,0⟩,⟨0,1,5,4,0,0⟩]),
  (⟨0,0,4,4,7,0⟩,[⟨0,1,5,3,0,0⟩,⟨0,1,5,4,0,0⟩]),
  (⟨0,0,4,4,8,0⟩,[⟨0,1,5,4,0,0⟩]),
  (⟨0,1,0,10,3,0⟩,[]),
  (⟨0,1,0,10,4,0⟩,[]),
  (⟨0,1,0,10,5,0⟩,[]),
  (⟨0,1,0,11,3,0⟩,[⟨1,0,1,12,0,0⟩,⟨1,0,1,13,0,0⟩]),
  (⟨0,1,1,5,8,0⟩,[⟨0,1,5,3,0,0⟩]),
  (⟨0,1,1,5,9,0⟩,[⟨0,1,5,3,0,0⟩]),
  (⟨0,1,1,6,7,0⟩,[⟨0,1,5,3,0,0⟩,⟨0,1,5,4,0,0⟩,⟨0,2,1,7,0,0⟩,⟨0,2,1,8,0,0⟩,⟨0,2,1,9,0,0⟩]),
  (⟨0,1,1,6,8,0⟩,[⟨0,1,5,3,0,0⟩,⟨0,1,5,4,0,0⟩,⟨0,2,1,8,0,0⟩,⟨0,2,1,9,0,0⟩]),
  (⟨0,1,1,7,5,0⟩,[⟨0,1,5,3,0,0⟩,⟨0,1,5,4,0,0⟩,⟨0,1,5,5,0,0⟩,⟨0,2,1,7,0,0⟩,⟨0,2,1,8,0,0⟩,⟨0,2,1,9,0,0⟩,⟨0,2,1,10,0,0⟩,⟨1,0,1,9,0,0⟩,⟨1,0,1,10,0,0⟩,⟨1,0,1,11,0,0⟩,⟨1,0,1,12,0,0⟩]),
  (⟨0,1,1,7,6,0⟩,[⟨0,1,5,3,0,0⟩,⟨0,1,5,4,0,0⟩,⟨0,1,5,5,0,0⟩,⟨0,2,1,8,0,0⟩,⟨0,2,1,9,0,0⟩,⟨0,2,1,10,0,0⟩,⟨1,0,1,10,0,0⟩,⟨1,0,1,11,0,0⟩,⟨1,0,1,12,0,0⟩]),
  (⟨0,1,1,7,7,0⟩,[⟨0,1,5,4,0,0⟩,⟨0,1,5,5,0,0⟩,⟨0,2,1,9,0,0⟩,⟨0,2,1,10,0,0⟩,⟨1,0,1,11,0,0⟩,⟨1,0,1,12,0,0⟩])]

private theorem layer_5_5_sound : ∀ q ∈ profiles layer_5_5, ¬Realizes 16 5 5 q :=
  verify_layer (t := 4) (previous := (profiles layer_5_4)) layer_5_4_sound (by decide +kernel)

private def layer_5_6 : Layer := [
  (⟨0,0,0,10,2,4⟩,[⟨0,0,3,8,2,0⟩]),
  (⟨0,0,1,6,5,4⟩,[⟨0,0,4,3,7,0⟩]),
  (⟨0,0,1,6,6,3⟩,[⟨0,0,3,8,2,0⟩,⟨0,0,4,3,8,0⟩,⟨0,0,4,3,9,0⟩,⟨0,0,4,4,6,0⟩]),
  (⟨0,0,1,6,7,2⟩,[⟨0,0,4,3,9,0⟩,⟨0,0,4,4,7,0⟩,⟨0,1,0,10,3,0⟩,⟨0,1,1,6,8,0⟩]),
  (⟨0,0,1,6,8,1⟩,[⟨0,0,3,8,4,0⟩,⟨0,1,0,10,4,0⟩,⟨0,1,0,10,5,0⟩,⟨0,1,0,11,3,0⟩]),
  (⟨0,0,2,2,10,2⟩,[⟨0,0,4,3,7,0⟩,⟨0,1,1,5,8,0⟩]),
  (⟨0,0,2,2,11,1⟩,[⟨0,0,4,3,8,0⟩,⟨0,0,4,3,9,0⟩,⟨0,1,1,5,9,0⟩]),
  (⟨0,0,2,2,12,0⟩,[⟨0,0,4,3,9,0⟩,⟨0,1,1,6,8,0⟩]),
  (⟨0,0,2,3,9,2⟩,[⟨0,0,4,3,8,0⟩,⟨0,0,4,3,9,0⟩,⟨0,0,4,4,6,0⟩,⟨0,1,1,5,9,0⟩,⟨0,1,1,6,7,0⟩,⟨0,1,1,6,8,0⟩,⟨0,1,1,7,5,0⟩]),
  (⟨0,0,2,3,10,1⟩,[⟨0,0,4,3,9,0⟩,⟨0,0,4,4,7,0⟩,⟨0,1,1,6,8,0⟩,⟨0,1,1,7,6,0⟩]),
  (⟨0,0,2,3,11,0⟩,[⟨0,0,4,4,8,0⟩,⟨0,1,1,7,7,0⟩]),
  (⟨0,1,0,2,13,0⟩,[⟨0,1,1,5,9,0⟩]),
  (⟨0,1,0,3,12,0⟩,[⟨0,1,1,6,8,0⟩,⟨0,1,1,7,7,0⟩])]

private theorem layer_5_6_sound : ∀ q ∈ profiles layer_5_6, ¬Realizes 16 6 5 q :=
  verify_layer (t := 5) (previous := (profiles layer_5_5)) layer_5_5_sound (by decide +kernel)

private def layer_5_7 : Layer := [
  (⟨0,0,0,3,11,2⟩,[]),
  (⟨0,0,0,4,7,5⟩,[⟨0,0,1,6,5,4⟩,⟨0,0,2,2,10,2⟩]),
  (⟨0,0,0,4,8,4⟩,[⟨0,0,0,10,2,4⟩,⟨0,0,1,6,6,3⟩,⟨0,0,2,2,11,1⟩,⟨0,0,2,2,12,0⟩,⟨0,0,2,3,9,2⟩]),
  (⟨0,0,0,4,9,3⟩,[⟨0,0,1,6,7,2⟩,⟨0,0,1,6,8,1⟩,⟨0,0,2,2,12,0⟩,⟨0,0,2,3,10,1⟩,⟨0,0,2,3,11,0⟩]),
  (⟨0,0,1,0,13,2⟩,[]),
  (⟨0,0,1,0,14,1⟩,[]),
  (⟨0,0,1,1,11,3⟩,[⟨0,0,1,6,6,3⟩,⟨0,0,1,6,7,2⟩,⟨0,0,2,2,11,1⟩,⟨0,0,2,3,9,2⟩,⟨0,1,0,2,13,0⟩]),
  (⟨0,0,1,1,12,2⟩,[⟨0,0,1,6,7,2⟩,⟨0,0,1,6,8,1⟩,⟨0,0,2,2,12,0⟩,⟨0,0,2,3,10,1⟩,⟨0,1,0,3,12,0⟩])]

private theorem layer_5_7_sound : ∀ q ∈ profiles layer_5_7, ¬Realizes 16 7 5 q :=
  verify_layer (t := 6) (previous := (profiles layer_5_6)) layer_5_6_sound (by decide +kernel)

private def layer_5_8 : Layer := [
  (⟨0,0,0,0,11,5⟩,[⟨0,0,0,3,11,2⟩]),
  (⟨0,0,0,1,8,7⟩,[⟨0,0,0,4,7,5⟩,⟨0,0,0,4,8,4⟩,⟨0,0,1,0,13,2⟩]),
  (⟨0,0,0,1,9,6⟩,[⟨0,0,0,3,11,2⟩,⟨0,0,0,4,8,4⟩,⟨0,0,0,4,9,3⟩,⟨0,0,1,0,13,2⟩,⟨0,0,1,0,14,1⟩,⟨0,0,1,1,11,3⟩,⟨0,0,1,1,12,2⟩])]

private theorem layer_5_8_sound : ∀ q ∈ profiles layer_5_8, ¬Realizes 16 8 5 q :=
  verify_layer (t := 7) (previous := (profiles layer_5_7)) layer_5_7_sound (by decide +kernel)

private def layer_5_9 : Layer := [
  (⟨0,0,0,0,5,11⟩,[⟨0,0,0,0,11,5⟩,⟨0,0,0,1,8,7⟩,⟨0,0,0,1,9,6⟩])]

private theorem layer_5_9_sound : ∀ q ∈ profiles layer_5_9, ¬Realizes 16 9 5 q :=
  verify_layer (t := 8) (previous := (profiles layer_5_8)) layer_5_8_sound (by decide +kernel)

private theorem at_5_9_00005b : ¬ Realizes 16 9 5 ⟨0,0,0,0,5,11⟩ :=
  layer_5_9_sound _ (by decide)

private def layer_2_6 : Layer := [
  (⟨0,0,2,3,4,1⟩,[])]

private theorem layer_2_6_sound : ∀ q ∈ profiles layer_2_6, ¬Realizes 10 6 2 q :=
  verify_layer (t := 5) (previous := ([] : List Profile)) (by simp) (by decide +kernel)

private def layer_2_7 : Layer := [
  (⟨0,0,0,5,3,2⟩,[⟨0,0,2,3,4,1⟩])]

private theorem layer_2_7_sound : ∀ q ∈ profiles layer_2_7, ¬Realizes 10 7 2 q :=
  verify_layer (t := 6) (previous := (profiles layer_2_6)) layer_2_6_sound (by decide +kernel)

private def layer_2_8 : Layer := [
  (⟨0,0,0,2,5,3⟩,[⟨0,0,0,5,3,2⟩])]

private theorem layer_2_8_sound : ∀ q ∈ profiles layer_2_8, ¬Realizes 10 8 2 q :=
  verify_layer (t := 7) (previous := (profiles layer_2_7)) layer_2_7_sound (by decide +kernel)

private def layer_2_9 : Layer := [
  (⟨0,0,0,0,6,4⟩,[⟨0,0,0,2,5,3⟩])]

private theorem layer_2_9_sound : ∀ q ∈ profiles layer_2_9, ¬Realizes 10 9 2 q :=
  verify_layer (t := 8) (previous := (profiles layer_2_8)) layer_2_8_sound (by decide +kernel)

private def layer_2_10 : Layer := [
  (⟨0,0,0,0,2,8⟩,[⟨0,0,0,0,6,4⟩])]

private theorem layer_2_10_sound : ∀ q ∈ profiles layer_2_10, ¬Realizes 10 10 2 q :=
  verify_layer (t := 9) (previous := (profiles layer_2_9)) layer_2_9_sound (by decide +kernel)

private theorem ten_rows_2 : ¬ Realizes 10 10 2 ⟨0,0,0,0,2,8⟩ :=
  layer_2_10_sound _ (by decide)

private def layer_3_2 : Layer := [
  (⟨2,0,0,0,0,0⟩,[])]

private theorem layer_3_2_sound : ∀ q ∈ profiles layer_3_2, ¬Realizes 10 2 3 q :=
  verify_layer (t := 1) (previous := ([] : List Profile)) (by simp) (by decide +kernel)

private def layer_3_3 : Layer := [
  (⟨0,4,1,0,0,0⟩,[]),
  (⟨1,1,1,0,0,0⟩,[]),
  (⟨1,1,2,0,0,0⟩,[]),
  (⟨1,1,3,0,0,0⟩,[⟨2,0,0,0,0,0⟩])]

private theorem layer_3_3_sound : ∀ q ∈ profiles layer_3_3, ¬Realizes 10 3 3 q :=
  verify_layer (t := 2) (previous := (profiles layer_3_2)) layer_3_2_sound (by decide +kernel)

private def layer_3_4 : Layer := [
  (⟨0,2,2,1,0,0⟩,[⟨1,1,2,0,0,0⟩]),
  (⟨0,2,2,2,0,0⟩,[⟨1,1,2,0,0,0⟩,⟨1,1,3,0,0,0⟩]),
  (⟨0,2,2,3,0,0⟩,[⟨1,1,2,0,0,0⟩,⟨1,1,3,0,0,0⟩]),
  (⟨0,2,3,1,0,0⟩,[⟨0,4,1,0,0,0⟩,⟨1,1,3,0,0,0⟩]),
  (⟨1,0,2,3,0,0⟩,[⟨1,1,1,0,0,0⟩,⟨1,1,2,0,0,0⟩,⟨1,1,3,0,0,0⟩])]

private theorem layer_3_4_sound : ∀ q ∈ profiles layer_3_4, ¬Realizes 10 4 3 q :=
  verify_layer (t := 3) (previous := (profiles layer_3_3)) layer_3_3_sound (by decide +kernel)

private def layer_3_5 : Layer := [
  (⟨0,1,2,2,4,0⟩,[⟨0,2,2,1,0,0⟩,⟨0,2,2,2,0,0⟩]),
  (⟨0,1,2,3,2,0⟩,[⟨0,2,2,2,0,0⟩,⟨0,2,2,3,0,0⟩,⟨0,2,3,1,0,0⟩]),
  (⟨1,0,0,4,5,0⟩,[⟨1,0,2,3,0,0⟩])]

private theorem layer_3_5_sound : ∀ q ∈ profiles layer_3_5, ¬Realizes 10 5 3 q :=
  verify_layer (t := 4) (previous := (profiles layer_3_4)) layer_3_4_sound (by decide +kernel)

private def layer_3_6 : Layer := [
  (⟨0,0,2,3,4,1⟩,[]),
  (⟨0,0,2,4,1,3⟩,[]),
  (⟨0,1,0,3,5,1⟩,[]),
  (⟨0,1,0,4,3,2⟩,[⟨0,1,2,2,4,0⟩,⟨0,1,2,3,2,0⟩,⟨1,0,0,4,5,0⟩])]

private theorem layer_3_6_sound : ∀ q ∈ profiles layer_3_6, ¬Realizes 10 6 3 q :=
  verify_layer (t := 5) (previous := (profiles layer_3_5)) layer_3_5_sound (by decide +kernel)

private def layer_3_7 : Layer := [
  (⟨0,0,0,5,3,2⟩,[⟨0,0,2,3,4,1⟩]),
  (⟨0,0,1,2,5,2⟩,[]),
  (⟨0,0,1,2,6,1⟩,[⟨0,0,2,3,4,1⟩]),
  (⟨0,0,1,3,3,3⟩,[⟨0,0,2,3,4,1⟩,⟨0,0,2,4,1,3⟩,⟨0,1,0,3,5,1⟩,⟨0,1,0,4,3,2⟩])]

private theorem layer_3_7_sound : ∀ q ∈ profiles layer_3_7, ¬Realizes 10 7 3 q :=
  verify_layer (t := 6) (previous := (profiles layer_3_6)) layer_3_6_sound (by decide +kernel)

private def layer_3_8 : Layer := [
  (⟨0,0,0,2,5,3⟩,[⟨0,0,0,5,3,2⟩]),
  (⟨0,0,0,3,3,4⟩,[⟨0,0,0,5,3,2⟩,⟨0,0,1,2,5,2⟩,⟨0,0,1,2,6,1⟩,⟨0,0,1,3,3,3⟩]),
  (⟨0,0,1,0,6,3⟩,[⟨0,0,1,2,5,2⟩,⟨0,0,1,3,3,3⟩])]

private theorem layer_3_8_sound : ∀ q ∈ profiles layer_3_8, ¬Realizes 10 8 3 q :=
  verify_layer (t := 7) (previous := (profiles layer_3_7)) layer_3_7_sound (by decide +kernel)

private def layer_3_9 : Layer := [
  (⟨0,0,0,0,6,4⟩,[⟨0,0,0,2,5,3⟩]),
  (⟨0,0,0,1,4,5⟩,[⟨0,0,0,2,5,3⟩,⟨0,0,0,3,3,4⟩,⟨0,0,1,0,6,3⟩])]

private theorem layer_3_9_sound : ∀ q ∈ profiles layer_3_9, ¬Realizes 10 9 3 q :=
  verify_layer (t := 8) (previous := (profiles layer_3_8)) layer_3_8_sound (by decide +kernel)

private def layer_3_10 : Layer := [
  (⟨0,0,0,0,3,7⟩,[⟨0,0,0,0,6,4⟩,⟨0,0,0,1,4,5⟩])]

private theorem layer_3_10_sound : ∀ q ∈ profiles layer_3_10, ¬Realizes 10 10 3 q :=
  verify_layer (t := 9) (previous := (profiles layer_3_9)) layer_3_9_sound (by decide +kernel)

private theorem ten_rows_3 : ¬ Realizes 10 10 3 ⟨0,0,0,0,3,7⟩ :=
  layer_3_10_sound _ (by decide)

end
private theorem covers_perm {n : ℕ} (f : Family M n) (need : Row M → ℕ) (hc : Covers f need)
    (e : Equiv.Perm (Fin n)) : Covers (fun i j => f i (e j)) need := by
  intro w
  obtain ⟨i,hi⟩ := hc (fun j => w (e.symm j))
  refine ⟨i,?_⟩
  have hd : hammingDist w (fun j => f i (e j)) =
      hammingDist (fun j => w (e.symm j)) (f i) := by
    unfold hammingDist
    apply Finset.card_bij (fun j _ => e j)
    · intro j hj; simpa using hj
    · intro a _ b _ hab; exact e.injective hab
    · intro b hb; exact ⟨e.symm b,by simpa using hb,e.apply_symm_apply _⟩
  rwa [hd]

private theorem first_state (t : ℕ) (ht : 6 ≤ t) (col : Row M → Digit) (z : Digit) :
    let m := count (fun i => col i=z)
    tally t (tailNeed (fun _ => 6) col z) (fun _ => True) = ⟨0,0,0,0,m,M-m⟩ := by
  classical
  have hsum : count (fun i => col i=z)+count (fun i => col i≠z) = M := by
    conv_rhs => rw [← total_true (M := M)]
    simp only [count,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : col i=z <;> simp [h]
  have hneg : count (fun i => col i≠z) = M-count (fun i => col i=z) := by omega
  have classify (k : Fin 6) :
      atTier (tally t (tailNeed (fun _ => 6) col z) (fun _ => True)) k =
        if k.val=4 then count (fun i => col i=z)
        else if k.val=5 then count (fun i => col i≠z) else 0 := by
    have H : k.val < t := by have := k.isLt; omega
    simp only [tally,at_tab,H,and_true]
    split_ifs with h₄ h₅
    · apply congrArg count; funext i; apply propext
      by_cases h : col i=z <;> simp [h,tailNeed,h₄]
    · apply congrArg count; funext i; apply propext
      by_cases h : col i=z <;> simp [h,tailNeed,h₅]
    · unfold count
      apply sum_eq_zero
      intro i _
      by_cases h : col i=z <;> simp [tailNeed,h,h₄,h₅]
  dsimp only
  apply profile_ext
  intro j
  rw [classify j]
  fin_cases j <;> norm_num [atTier]; exact hneg

private theorem minimum_profile {t : ℕ} (ht : 6 ≤ t) (f : Family M (t+1))
    (hc : Covers f (fun _ => 6)) : ∃ m, 3*m ≤ M ∧
      3^t ≤ dot ⟨0,0,0,0,m,M-m⟩ (weights t) ∧ Realizes M t m ⟨0,0,0,0,m,M-m⟩ := by
  classical
  let size (ja : Fin (t+1) × Digit) := count (fun i => f i ja.1 = ja.2)
  obtain ⟨⟨j,z⟩,hmin⟩ := Finite.exists_min size
  let m := size (j,z)
  have hb : Balanced m f := fun j' z' => hmin (j',z')
  let e := Equiv.swap (0 : Fin (t+1)) j
  let g (i : Row M) (k : Fin (t+1)) := f i (e k)
  have hg : Covers g (fun _ => 6) := covers_perm _ _ hc e
  have hbg : Balanced m g := fun k a => hb (e k) a
  have h0 : count (fun i => g i 0=z) = m := by simp [m,g,e,size]
  have h5 := class_small hbg 0 z
  rw [h0] at h5
  let need := tailNeed (fun _ => 6) (fun i => g i 0) z
  have hn (i : Row M) : 1 ≤ need i ∧ need i ≤ 6 := by simp [need,tailNeed]; split <;> decide
  have hprof : tally t need (fun _ => True) = ⟨0,0,0,0,m,M-m⟩ := by
    simpa only [need,h0] using first_state t ht (fun i => g i 0) z
  have hct := covers_tail hg (fun _ => by decide) z
  have hv := covers_volume hn hct
  rw [hprof] at hv
  exact ⟨m,by omega,hv,fun i => Fin.tail (g i),need,hn,fun k a => hbg k.succ a,hct,hprof⟩

private theorem lower_of_game {n R M : ℕ} (hn : R+6 ≤ n)
    (hno : ∀ f : Family M n, Covers f (fun _ => 6) → False) : LowerBound n R (M+1) := by
  classical
  intro C hC
  by_contra! hsmall
  obtain ⟨c₀,h₀,_⟩ := hC (fun _ => 0)
  let e := Fintype.equivFin ↥C
  let centers (r : Row M) : ↥C :=
    if h : r.val < Fintype.card ↥C then e.symm ⟨r.val,h⟩ else ⟨c₀,h₀⟩
  have onto : Function.Surjective centers := by
    intro c
    have hi := (e c).isLt
    have hc : Fintype.card ↥C ≤ M := by simpa using (show C.card ≤ M by omega)
    refine ⟨⟨(e c).val,by omega⟩,?_⟩
    change (if h : (e c).val < Fintype.card ↥C then e.symm ⟨(e c).val,h⟩ else ⟨c₀,h₀⟩) = c
    rw [dite_eq_left hi]
    exact e.symm_apply_apply c
  apply hno (fun i => (centers i).val)
  intro w
  obtain ⟨c,hc,hd⟩ := hC w
  obtain ⟨i,hi⟩ := onto ⟨c,hc⟩
  exact ⟨i,by simpa [hi] using (show hammingDist w c + 6 ≤ n by omega)⟩

/-- Covering the ten-dimensional ternary cube with radius-four balls requires at least seventeen centers. -/
public theorem lower_10_4 : LowerBound 10 4 17 := by
  apply lower_of_game (M := 16) (by decide)
  intro f hc
  obtain ⟨m,hmax,hv,hr⟩ := minimum_profile (t := 9) (by decide) f hc
  have hw : weights 9 = ⟨19171,16867,12259,6883,2851,835⟩ := by decide +kernel
  simp [hw,dot] at hv
  norm_num at hv
  have hm : m=4 ∨ m=5 := by omega
  rcases hm with he|he
  · rw [he] at hr; exact at_4_9_00004c hr
  · rw [he] at hr; exact at_5_9_00005b hr

/-- The eleven-dimensional ternary cube cannot be covered by ten radius-five balls (Haas et al., Table 1). -/
public theorem lower_11_5 : LowerBound 11 5 11 := by
  apply lower_of_game (M := 10) (by decide)
  intro f hc
  obtain ⟨m,hmax,hv,hr⟩ := minimum_profile (t := 10) (by decide) f hc
  have hw : weights 10 = ⟨58025,52905,41385,26025,12585,4521⟩ := by decide +kernel
  simp [hw,dot] at hv
  norm_num at hv
  have hm : m=2 ∨ m=3 := by omega
  rcases hm with he|he
  · rw [he] at hr; exact ten_rows_2 hr
  · rw [he] at hr; exact ten_rows_3 hr

end LeapsInBounds.Proofs.TernaryCoveringGame
