module

public import LeapsInBounds.Statements.NonOverlappingCode
import Mathlib.Tactic

/-! A finite coloring certificate for binary cross-bifix-free codes. -/

namespace LeapsInBounds.Proofs.NonOverlappingClasses

open LeapsInBounds.NonOverlappingCode

private def word {n : ℕ} (x : BitVec n) (i : Fin n) : Fin 2 := if x.getMsbD i.val then 1 else 0
private def pack {n : ℕ} (u : Fin n → Fin 2) : BitVec n :=
  (BitVec.ofBoolListBE (List.ofFn (fun i => u i == 1))).cast (by simp)

private theorem word_pack {n : ℕ} (u : Fin n → Fin 2) : word (pack u) = u := by
  funext i
  simp [word, pack, List.getD_eq_getElem?_getD, i.isLt]
  split <;> omega

/-- Try each of the nonempty proper prefix lengths. -/
@[expose] public def overlapsB {n : ℕ} (x y : BitVec n) : Bool :=
  (List.range (n-1)).any fun k =>
    (List.range (k+1)).all fun i => x.getMsbD i == y.getMsbD (n-(k+1)+i)

private theorem sound {n : ℕ} {x y : BitVec n} (h : overlapsB x y = true) :
    Overlaps (word x) (word y) := by
  obtain ⟨k, hk, hi⟩ := List.any_eq_true.mp h
  have hk' : k < n-1 := List.mem_range.mp hk
  refine ⟨k+1, by omega, by omega, ?_⟩
  intro i hlt
  have eq := beq_iff_eq.mp (List.all_eq_true.mp hi i (List.mem_range.mpr hlt))
  simp [word, eq]

@[expose] public def row {n k : ℕ} (reps : Fin k → List (BitVec n)) (c : Fin k) :=
  reps c ++ (reps c).map (fun x => ~~~x)

/-- Check coverage of the unbordered words and the incompatibility of
distinct words in each class. Each row also contains the listed words'
bitwise complements. -/
@[expose] public def check {n k : ℕ} (reps : Fin k → List (BitVec n)) : Bool :=
  ((List.range ((2^n - 1) / 16 + 1)).all (fun block => (List.range 16).all fun offset =>
    let x := BitVec.ofNat n (16 * block + offset)
    overlapsB x x || (List.finRange k).any (fun c => (row reps c).contains x))) &&
  ((List.finRange k).all (fun c => (row reps c).all fun x => (row reps c).all fun y =>
    x == y || overlapsB x y || overlapsB y x))

/-- Assigning a class to each word of an admissible code is injective. -/
public theorem upper_of_check {n k : ℕ} (reps : Fin k → List (BitVec n))
    (certificate : check reps = true) : UpperBound n k := by
  classical
  intro C hC
  obtain ⟨covered, compatible_classes⟩ := Bool.and_eq_true_iff.mp certificate
  have belongs (u : C) : ∃ c, pack u.val ∈ row reps c := by
    let a := (pack u.val).toNat
    have ha : a < 2^n := (pack u.val).isLt
    have block := List.all_eq_true.mp covered (a / 16) (List.mem_range.mpr (by omega))
    have h := List.all_eq_true.mp block (a % 16) (List.mem_range.mpr (by omega))
    have hindex : 16 * (a / 16) + a % 16 = a := by omega
    simp only [hindex, a, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    change (overlapsB (pack u.val) (pack u.val) || _) = true at h
    rcases Bool.or_eq_true_iff.mp h with self | other
    · exact False.elim (hC _ u.property _ u.property (by simpa [word_pack] using sound self))
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp other
      exact ⟨c, List.contains_iff_mem.mp hc⟩
  choose color member using belongs
  have inj : Function.Injective color := by
    intro u v he
    have first := List.all_eq_true.mp compatible_classes (color u) (by simp)
    have second := List.all_eq_true.mp first (pack u.val) (member u)
    have last := List.all_eq_true.mp second (pack v.val) (he ▸ member v)
    rcases Bool.or_eq_true_iff.mp last with h | h
    · rcases Bool.or_eq_true_iff.mp h with eq | uv
      · apply Subtype.ext
        simpa [word_pack] using congrArg word (beq_iff_eq.mp eq)
      · exact False.elim (hC _ u.property _ v.property (by simpa [word_pack] using sound uv))
    · exact False.elim (hC _ v.property _ u.property (by simpa [word_pack] using sound h))
  simpa using Fintype.card_le_of_injective color inj

end LeapsInBounds.Proofs.NonOverlappingClasses
