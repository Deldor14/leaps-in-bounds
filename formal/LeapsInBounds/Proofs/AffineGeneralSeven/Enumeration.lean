module

public import LeapsInBounds.Proofs.AffineGeneralSeven.Words
import Mathlib.Tactic

/-! # Exhaustive extension of a partial orientation word

Both choices for the next bit are tested against the newly completed
four-label packets. The enumeration discards a branch only when its
known bits contradict one of those packets. -/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineGeneralSeven

def extensions : Nat → Nat → Nat → List Nat
  | 0, _, x => [x]
  | t+1, k, x =>
    let y := x + 2^k
    (if stage k x then extensions t (k+1) x else []) ++
    (if stage k y then extensions t (k+1) y else [])

private theorem next_prefix (w k : Nat) :
    w % 2^(k+1) = w % 2^k ∨ w % 2^(k+1) = w % 2^k + 2^k := by
  rw [pow_succ,Nat.mod_mul]
  have h := Nat.mod_lt (w/2^k) (by decide : 0<2)
  rcases (by omega : w/2^k%2=0 ∨ w/2^k%2=1) with h|h <;> simp [h]

theorem mem_extensions (w k t : Nat)
    (h : ∀ i, k ≤ i → i < k+t → stage i (w%2^(i+1)) = true) :
    w%2^(k+t) ∈ extensions t k (w%2^k) := by
  induction t generalizing k with
  | zero => simp [extensions]
  | succ t ih =>
    have step := h k (le_refl _) (by omega)
    have later := ih (k+1) (fun i a b => h i (by omega) (by omega))
    rw [show k+(t+1)=(k+1)+t by omega]
    rw [extensions,List.mem_append]
    rcases next_prefix w k with he|he
    · left
      rw [he] at step later
      simpa [step] using later
    · right
      rw [he] at step later
      simpa [step] using later

theorem encoded_base (g : G) (mono : StrictMono (AffineSimple.X g)) :
    ∃ a, a ∈ extensions 10 0 0 ∧ encode (word g)%2^20 ∈ extensions 10 10 a := by
  let z := encode (word g)
  have step (i : Nat) (hi : i<20) : stage i (z%2^(i+1)) = true :=
    word_stages g mono ⟨i,hi⟩
  refine ⟨z%2^10,?_,?_⟩
  · simpa [Nat.mod_one] using mem_extensions z 0 10 (fun i _ h => step i (by omega))
  · exact mem_extensions z 10 10 (fun i _ h => step i (by omega))

end LeapsInBounds.Proofs.AffineGeneralSeven
