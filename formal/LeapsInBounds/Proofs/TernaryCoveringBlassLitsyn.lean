module

public import LeapsInBounds.Proofs.TernaryCoveringSphere
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! The variable-distance proof of Theorem 1 of U. Blass and S. Litsyn,
"Several New Lower Bounds for Football Pool Systems", Ars Combinatoria 50
(1998), 297–302. A profile specifies how far a witness must be from each
of eight prescribed words. Fixing one coordinate lowers the requirements
for the rows that disagree with the chosen symbol. -/

namespace LeapsInBounds.Proofs.TernaryCoveringBlassLitsyn
open Finset TernaryCoveringCode TernaryCoveringSphere

private abbrev Row := Fin 8
private abbrev Digit := Fin 3
private abbrev Word (n : ℕ) := Fin n → Digit
private abbrev Profile := Row → ℕ
private def Far (n : ℕ) (p : Profile) :=
  ∀ c : Row → Word n, ∃ w : Word n, ∀ i, p i ≤ hammingDist w (c i)
private def count (p : Profile) (k : ℕ) := ((univ : Finset Row).filter (fun i => k ≤ p i)).card
private def Dom (p q : Profile) := ∀ i, count p (p i) ≤ count q (p i)
private instance (p q : Profile) : Decidable (Dom p q) := by unfold Dom; infer_instance

private theorem count_perm (p : Profile) (e : Equiv.Perm Row) (k : ℕ) :
    count (p ∘ e) k = count p k := by
  unfold count
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi; simpa using hi
  · intro a _ b _ hab; exact e.injective hab
  · intro b hb; exact ⟨e.symm b,by simpa using hb,e.apply_symm_apply _⟩

private theorem dominated {n : ℕ} {p q : Profile} (h : Dom p q) (hq : Far n q) : Far n p := by
  let ep := Tuple.sortDesc p
  let eq' := Tuple.sortDesc q
  have hh (j : Row) : p (ep j) ≤ q (eq' j) := by
    have h₀ : j.val < count (p ∘ ep) (p (ep j)) :=
      (Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc p)).mpr le_rfl
    have h₁ := h (ep j)
    rw [count_perm] at h₀
    have h₂ : j.val < count (q ∘ eq') (p (ep j)) := by rw [count_perm]; omega
    exact (Tuple.lt_card_ge_iff_apply_ge_of_antitone (Tuple.antitone_sortDesc q)).mp h₂
  intro c
  obtain ⟨w,hw⟩ := hq (fun i => c (ep (eq'.symm i)))
  refine ⟨w,fun i => ?_⟩
  have hj := hh (ep.symm i)
  simpa using hj.trans (hw (eq' (ep.symm i)))

private def residual (p : Profile) (c : Row → Digit) (a : Digit) (i : Row) :=
  p i - (if c i = a then 0 else 1)
private theorem prepend {n : ℕ} (p : Profile) (c : Row → Word (n+1)) (a : Digit)
    (h : Far n (residual p (fun i => c i 0) a)) :
    ∃ w, ∀ i, p i ≤ hammingDist w (c i) := by
  obtain ⟨w,hw⟩ := h (fun i => Fin.tail (c i))
  refine ⟨Fin.cons a w,fun i => ?_⟩
  have hh := hw i
  rw [hammingDist_eq_tail, Fin.cons_zero, Fin.tail_cons]
  by_cases he : c i 0 = a
  · simpa [residual,he] using hh
  · simp [residual,he,Ne.symm he] at hh ⊢
    omega

private def pick (p : Profile) (targets : List Profile) (c : Row → Digit) : Prop :=
  ∃ a : Digit, ∃ q ∈ targets, Dom (residual p c a) q
private instance (p : Profile) (ts : List Profile) (c : Row → Digit) : Decidable (pick p ts c) := by
  unfold pick; infer_instance
private theorem step {n : ℕ} {p : Profile} {ts : List Profile} (h : ∀ q ∈ ts, Far n q)
    (choose : ∀ c, pick p ts c) : Far (n+1) p := by
  intro c
  obtain ⟨a,q,hq,hd⟩ := choose (fun i => c i 0)
  exact prepend _ _ a (dominated hd (h q hq))

private def A : Profile := ![3,2,2,2,2,2,2,2]
private def B : Profile := ![3,3,3,3,3,2,2,2]
private def C : Profile := ![4,3,3,2,2,2,2,2]
private def D : Profile := ![4,4,3,3,3,3,3,3]
private def E : Profile := fun _ => 4

-- Enumerate words by their base-three digits. We count indices in a small
-- specified set and bound how many can be covered by any one radius-one ball.
private def word {n : ℕ} (i : ℕ) (j : Fin n) : Digit := Fin.ofNat 3 (i / 3^j.val)
private def pool₄ := (univ : Finset (Fin 81)).filter fun i =>
  hammingDist (word (n := 4) i.val) (fun _ => 0) = 3
private def pool₅ := (univ : Finset (Fin 243)).filter fun i =>
  hammingDist (word (n := 5) i.val) (fun _ => 0) = 4 ∧
  hammingDist (word (n := 5) i.val) (fun _ => 1) = 3 ∧
  hammingDist (word (n := 5) i.val) (fun _ => 2) = 3

private theorem available {α : Type*} [DecidableEq α] (T : Finset α) (rows : Finset Row)
    (bad : Row → α → Prop) [∀ i, DecidablePred (bad i)] (cap : ℕ)
    (small : ∀ i ∈ rows, (T.filter (bad i)).card ≤ cap) (room : rows.card*cap < T.card) :
    ∃ w ∈ T, ∀ i ∈ rows, ¬bad i w := by
  by_contra! h
  have hc : T ⊆ rows.biUnion (fun i => T.filter (bad i)) := by
    intro w hw
    obtain ⟨i,hi,hb⟩ := h w hw
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hw,hb⟩⟩
  have hu := (card_le_card hc).trans (card_biUnion_le : (rows.biUnion (fun i => T.filter (bad i))).card ≤ _)
  have hl := sum_le_sum small
  simp at hl
  omega

private theorem recode_distance {n : ℕ} (e : Fin n → Equiv.Perm Digit) (y x : Word n) :
    hammingDist (fun j => e j (y j)) x = hammingDist y (fun j => (e j).symm (x j)) := by
  simpa using hammingDist_comp (fun j => (e j : Digit → Digit))
    (x := y) (y := fun j => (e j).symm (x j)) (fun j => (e j).injective)

private theorem hits₄ (x : Word 4) :
    (pool₄.filter (fun t => hammingDist (word t.val) x ≤ 1)).card ≤ 4 := by
  have hh : ∀ a b c d : Digit, (pool₄.filter (fun t =>
    hammingDist (word t.val) (![a,b,c,d]) ≤ 1)).card ≤ 4 := by decide +kernel
  have he : ![x 0,x 1,x 2,x 3] = x := by funext i; fin_cases i <;> rfl
  simpa only [he] using hh (x 0) (x 1) (x 2) (x 3)

private theorem farA : Far 4 A := by
  intro c
  let e (j : Fin 4) := Equiv.swap (0 : Digit) (c 0 j)
  let g (i : Row) (j : Fin 4) := (e j).symm (c i j)
  let rows := (univ : Finset Row).erase 0
  have room : rows.card*4 < pool₄.card := by decide +kernel
  obtain ⟨t,ht,avoid⟩ := available pool₄ rows
    (fun i t => hammingDist (word t.val) (g i) ≤ 1) 4 (fun i _ => hits₄ (g i)) room
  refine ⟨fun j => e j (word t.val j),fun i => ?_⟩
  rw [recode_distance]
  change A i ≤ hammingDist (word t.val) (g i)
  by_cases hi : i = 0
  · subst i
    have hg : g 0 = fun _ => 0 := by funext j; simp [g,e]
    rw [hg]
    exact (mem_filter.mp ht).2.ge
  · have hh := avoid i (by simp [rows,hi])
    have hv : A i = 2 := by fin_cases i <;> simp_all [A]
    omega

private def distinct₃ (x y z : Digit) := x ≠ y ∧ x ≠ z ∧ y ≠ z
private instance (x y z : Digit) : Decidable (distinct₃ x y z) := by
  unfold distinct₃; infer_instance

private noncomputable def palette (x y z : Digit) (h : distinct₃ x y z) : Equiv.Perm Digit :=
  Equiv.ofBijective (![x,y,z]) (Finite.injective_iff_bijective.mp (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [distinct₃]))

private theorem hits₅ (x : Word 5) :
    (pool₅.filter (fun t => hammingDist (word t.val) x ≤ 1)).card ≤ 3 := by
  have hh : ∀ a b c d e : Digit, (pool₅.filter (fun t =>
    hammingDist (word t.val) (![a,b,c,d,e]) ≤ 1)).card ≤ 3 := by decide +kernel
  have he : ![x 0,x 1,x 2,x 3,x 4] = x := by funext i; fin_cases i <;> rfl
  simpa only [he] using hh (x 0) (x 1) (x 2) (x 3) (x 4)

private theorem distinct_case (c : Row → Word 5)
    (h : ∀ j, distinct₃ (c 0 j) (c 1 j) (c 2 j)) :
    ∃ w, ∀ i, C i ≤ hammingDist w (c i) := by
  let e (j : Fin 5) := palette (c 0 j) (c 1 j) (c 2 j) (h j)
  let g (i : Row) (j : Fin 5) := (e j).symm (c i j)
  let rows := (univ : Finset Row).filter (fun i => 3 ≤ i.val)
  have room : rows.card*3 < pool₅.card := by decide +kernel
  obtain ⟨t,ht,avoid⟩ := available pool₅ rows
    (fun i t => hammingDist (word t.val) (g i) ≤ 1) 3 (fun i _ => hits₅ (g i)) room
  obtain ⟨h₀,h₁,h₂⟩ := (mem_filter.mp ht).2
  refine ⟨fun j => e j (word t.val j),fun i => ?_⟩
  rw [recode_distance]
  change C i ≤ hammingDist (word t.val) (g i)
  have g₀ : g 0 = fun _ => 0 := by
    funext j; apply (e j).injective; rw [Equiv.apply_symm_apply]; rfl
  have g₁ : g 1 = fun _ => 1 := by
    funext j; apply (e j).injective; rw [Equiv.apply_symm_apply]; rfl
  have g₂ : g 2 = fun _ => 2 := by
    funext j; apply (e j).injective; rw [Equiv.apply_symm_apply]; rfl
  by_cases hi : 3 ≤ i.val
  · have hh := avoid i (by simp [rows,hi])
    have hv : C i = 2 := by fin_cases i <;> simp_all [C]
    omega
  · fin_cases i <;> simp_all [C]
-- Within an old profile level, only rows bearing the selected symbol keep
-- their full distance requirement. Others lose one. Thus only the three
-- frequencies at each level, not the order of the rows, matter here.
private def freq (p : Profile) (c : Row → Digit) (k : ℕ) (a : Digit) :=
  (((univ : Finset Row).filter (fun i => p i = k)).filter (fun i => c i = a)).card
private def level (p : Profile) (k : ℕ) := ((univ : Finset Row).filter (fun i => p i = k)).card

private theorem sum_freq (p : Profile) (c : Row → Digit) (k : ℕ) :
    freq p c k 0 + (freq p c k 1 + freq p c k 2) = level p k := by
  have h := (card_eq_sum_card_fiberwise (s := (univ : Finset Row).filter (fun i => p i = k))
    (t := (univ : Finset Digit)) (f := c) (fun _ _ => mem_univ _)).symm
  simpa [freq,level,Fin.sum_univ_succ] using h

private theorem freq_le (p : Profile) (c : Row → Digit) (k : ℕ) (a : Digit) :
    freq p c k a ≤ level p k := card_le_card (filter_subset _ _)

private theorem residual_count (p : Profile) (c : Row → Digit) (a : Digit) (k : ℕ) :
    count (residual p c a) (k+1) = count p (k+2) + freq p c (k+1) a := by
  let high := (univ : Finset Row).filter (fun i => k+2 ≤ p i)
  let tied := ((univ : Finset Row).filter (fun i => p i = k+1)).filter (fun i => c i = a)
  have he : (univ.filter (fun i => k+1 ≤ residual p c a i)) = high ∪ tied := by
    ext i
    by_cases h : c i = a <;> simp [high,tied,residual,h] <;> omega
  have dis : Disjoint high tied := by
    rw [disjoint_left]
    intro i hi ht
    simp [high] at hi
    simp [tied] at ht
    omega
  exact (congrArg Finset.card he).trans (card_union_of_disjoint dis)

private theorem choose_profile {p q : Profile} (c : Row → Digit) (a : Digit)
    (hp : ∀ i, p i ≤ 4) (hq : ∀ i, 2 ≤ q i)
    (h₃ : count p 4 + freq p c 3 a ≤ count q 3)
    (h₄ : freq p c 4 a ≤ count q 4) : Dom (residual p c a) q := by
  have h₅ : count p 5 = 0 := by
    simp only [count,card_eq_zero,filter_eq_empty_iff]
    intro i _; have hh := hp i; omega
  intro i
  have hh : residual p c a i ≤ 4 := (Nat.sub_le ..).trans (hp i)
  by_cases h : residual p c a i ≤ 2
  · have full : (univ.filter (fun j => residual p c a i ≤ q j)) = univ :=
      filter_eq_self.mpr fun j _ => h.trans (hq j)
    unfold count; rw [full]; exact card_le_card (filter_subset _ _)
  · rcases (show residual p c a i = 3 ∨ residual p c a i = 4 by omega) with u | u
    · rw [u,residual_count p c a 2]; exact h₃
    · rw [u,residual_count p c a 3]; simpa [h₅] using h₄

private theorem rare {g : Digit → ℕ} {k : ℕ}
    (h : g 0 + (g 1 + g 2) < 3*(k+1)) : ∃ a : Digit, g a ≤ k := by
  by_contra! h'
  have h₀ := h' 0
  have h₁ := h' 1
  have h₂ := h' 2
  omega

private theorem chooseB (c : Row → Digit) : pick B [A] c := by
  have hs := sum_freq B c 3
  rw [show level B 3 = 5 by decide] at hs
  obtain ⟨a,ha⟩ := rare (g := freq B c 3) (k := 1) (by omega)
  refine ⟨a,A,by simp,choose_profile c a (by decide) (by decide) ?_ ?_⟩
  · simpa only [show count B 4 = 0 by decide,zero_add,show count A 3 = 1 by decide] using ha
  · exact (freq_le B c 4 a).trans (by decide)

private theorem chooseC (c : Row → Digit) (bad : ¬distinct₃ (c 0) (c 1) (c 2)) :
    pick C [A] c := by
  have find : ∀ x y z : Digit, ¬distinct₃ x y z → ∃ a : Digit, x ≠ a ∧ y ≠ a ∧ z ≠ a := by decide
  obtain ⟨a,h₀,h₁,h₂⟩ := find _ _ _ bad
  have f₃ : freq C c 3 a = 0 := by
    simp only [freq,card_eq_zero,filter_eq_empty_iff]
    intro i hi
    have rows : ∀ j : Row, C j = 3 → j = 1 ∨ j = 2 := by decide
    rcases rows i (mem_filter.mp hi).2 with rfl | rfl <;> assumption
  have f₄ : freq C c 4 a = 0 := by
    simp only [freq,card_eq_zero,filter_eq_empty_iff]
    intro i hi
    have rows : ∀ j : Row, C j = 4 → j = 0 := by decide
    rcases rows i (mem_filter.mp hi).2 with rfl
    exact h₀
  refine ⟨a,A,by simp,choose_profile c a (by decide) (by decide) ?_ ?_⟩
  · rw [f₃]; decide
  · rw [f₄]; decide

private theorem chooseD (c : Row → Digit) : pick D [B,C] c := by
  let x := freq D c 4
  let y := freq D c 3
  have hx : x 0 + (x 1 + x 2) = 2 := (sum_freq D c 4).trans (by decide)
  have hy : y 0 + (y 1 + y 2) = 6 := (sum_freq D c 3).trans (by decide)
  have choose : ∃ a, (x a = 0 ∧ y a ≤ 3) ∨ (x a ≤ 1 ∧ y a ≤ 1) := by
    by_contra! none
    have h₀ := none 0
    have h₁ := none 1
    have h₂ := none 2
    omega
  obtain ⟨a,ha | ha⟩ := choose
  · refine ⟨a,B,by simp,choose_profile c a (by decide) (by decide) ?_ ?_⟩
    · change count D 4 + y a ≤ count B 3
      rw [show count D 4 = 2 by decide,show count B 3 = 5 by decide]; omega
    · change x a ≤ count B 4; rw [ha.1]; exact Nat.zero_le _
  · refine ⟨a,C,by simp,choose_profile c a (by decide) (by decide) ?_ ?_⟩
    · change count D 4 + y a ≤ count C 3
      rw [show count D 4 = 2 by decide,show count C 3 = 3 by decide]; omega
    · exact ha.1.trans (by decide)

private theorem chooseE (c : Row → Digit) : pick E [D] c := by
  have hs := sum_freq E c 4
  rw [show level E 4 = 8 by decide] at hs
  obtain ⟨a,ha⟩ := rare (g := freq E c 4) (k := 2) (by omega)
  refine ⟨a,D,by simp,choose_profile c a (by decide) (by decide) ?_ ?_⟩
  · have hh := freq_le E c 3 a
    rw [show level E 3 = 0 by decide] at hh
    rw [show count E 4 = 8 by decide,show count D 3 = 8 by decide]; omega
  · exact ha.trans (by decide)

private theorem farB : Far 5 B := by
  apply step (ts := [A]) _ chooseB
  simpa using farA

private theorem reindex_distance {n : ℕ} (e : Equiv.Perm (Fin n)) (x y : Word n) :
    hammingDist (fun j => x (e.symm j)) y = hammingDist x (fun j => y (e j)) := by
  unfold hammingDist
  apply Finset.card_bij (fun j _ => e.symm j)
  · intro j hj; simpa using hj
  · intro a _ b _ hab; exact e.symm.injective hab
  · intro b hb; exact ⟨e b,by simpa using hb,e.symm_apply_apply _⟩

private theorem farC : Far 5 C := by
  intro c
  by_cases h : ∀ j, distinct₃ (c 0 j) (c 1 j) (c 2 j)
  · exact distinct_case c h
  push Not at h
  obtain ⟨j,hj⟩ := h
  let e := Equiv.swap (0 : Fin 5) j
  let c' (i : Row) (k : Fin 5) := c i (e k)
  have miss : ¬distinct₃ (c' 0 0) (c' 1 0) (c' 2 0) := by simpa [c',e] using hj
  obtain ⟨a,p,hp,hd⟩ := chooseC (fun i => c' i 0) miss
  simp only [List.mem_singleton] at hp
  subst p
  obtain ⟨w,hw⟩ := prepend C c' a (dominated hd farA)
  exact ⟨fun k => w (e.symm k),fun i => by rw [reindex_distance]; exact hw i⟩

private theorem farD : Far 6 D := by
  apply step (ts := [B,C]) _ chooseD
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl
  · exact farB
  · exact farC

private theorem farE : Far 7 E := by
  apply step (ts := [D]) _ chooseE
  simpa using farD

/-- Blass and Litsyn's eight-row obstruction for radius three. -/
public theorem lower_7_3 : LowerBound 7 3 9 := by
  classical
  intro S hS
  by_contra! hsmall
  have hc : Fintype.card ↥S ≤ Fintype.card Row := by simpa using (show S.card ≤ 8 by omega)
  obtain ⟨u,hu,_⟩ := hS (fun _ => 0)
  let _ : Nonempty ↥S := ⟨⟨u,hu⟩⟩
  let ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨w,hw⟩ := farE (fun i => (Function.invFun emb i).val)
  obtain ⟨c,hs,hd⟩ := hS w
  have hh := hw (emb ⟨c,hs⟩)
  rw [Function.leftInverse_invFun emb.injective] at hh
  change 4 ≤ hammingDist w c at hh
  omega

/-- Two extra ternary coordinates can increase the allowed covering radius by
one while preserving any lower bound at most nine (Kéri and Östergård).
Fewer than nine centers miss a pair of prefix symbols. -/
public theorem lift_pair {n R m : ℕ} (hm : m ≤ 9) (lower : LowerBound n R m) :
    LowerBound (n+2) (R+1) m := by
  intro S hS
  by_contra! hsmall
  let pref (c : Word (n+2)) := (c 0, Fin.tail c 0)
  let tail (c : Word (n+2)) := Fin.tail (Fin.tail c)
  have missing : ∃ t : Digit × Digit, t ∉ S.image pref := by
    by_contra! h
    have hc : (univ : Finset (Digit × Digit)) ⊆ S.image pref := fun t _ => h t
    have hh := (card_le_card hc).trans card_image_le
    simp at hh
    omega
  obtain ⟨⟨a,b⟩,hab⟩ := missing
  have cover : IsCovering R (S.image tail) := by
    intro w
    obtain ⟨c,hc,hd⟩ := hS (Fin.cons a (Fin.cons b w))
    have absent : ¬(c 0 = a ∧ Fin.tail c 0 = b) := fun h =>
      hab (mem_image.mpr ⟨c,hc,Prod.ext h.1 h.2⟩)
    refine ⟨tail c, mem_image_of_mem _ hc, ?_⟩
    rw [hammingDist_eq_tail, Fin.cons_zero, Fin.tail_cons, hammingDist_eq_tail,
        Fin.cons_zero, Fin.tail_cons] at hd
    change hammingDist w (Fin.tail (Fin.tail c)) ≤ R
    by_cases h : a = c 0 <;> by_cases k : b = Fin.tail c 0 <;> simp_all <;> omega
  exact (Nat.not_le_of_lt hsmall) ((lower _ cover).trans card_image_le)

public theorem lower_9_4 : LowerBound 9 4 9 := lift_pair (by decide) lower_7_3

end LeapsInBounds.Proofs.TernaryCoveringBlassLitsyn
