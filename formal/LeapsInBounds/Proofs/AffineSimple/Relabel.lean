module

public import LeapsInBounds.Proofs.AffineSimple.Packets
import Mathlib.Tactic

/-! # Checking signed relabelings of triple clauses -/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineSimple

variable {n m : ℕ}

def transform (π : Equiv.Perm (Fin n)) (e s : Signs n) (i : Fin n) : SignType := e i*s (π i)

def Rel (M N : Set (Signs n)) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (e : Signs n), (∀ i,e i≠0) ∧ N = transform π e '' M

private theorem inv_pair (e s : SignType) (he : e≠0) : e*(e*s)=s := by
  cases e <;> cases s <;> first | rfl | exact (he rfl).elim

theorem Rel.trans {M N P : Set (Signs n)} (a : Rel M N) (b : Rel N P) : Rel M P := by
  obtain ⟨σ,e,he,rfl⟩ := a
  obtain ⟨τ,f,hf,rfl⟩ := b
  refine ⟨τ.trans σ,fun i => f i*e (τ i),fun i => mul_ne_zero (hf _) (he _),?_⟩
  rw [Set.image_image]
  congr 1
  funext s i
  simp [transform,mul_assoc]

theorem Rel.symm {M N : Set (Signs n)} (a : Rel M N) : Rel N M := by
  obtain ⟨σ,e,he,rfl⟩ := a
  refine ⟨σ.symm,fun i => e (σ.symm i),fun i => he _,?_⟩
  rw [Set.image_image]
  have h : (fun x => transform σ.symm (fun i => e (σ.symm i)) (transform σ e x)) = id := by
    funext s i
    simp [transform,inv_pair,he]
  simp [h]

variable (triples : Fin m → Triple n)

def coefficientBit (t : Triple n) (bit : Bool) (i : Fin n) : SignType :=
  let v : SignType := if bit then 1 else -1
  if i=t.2.1 then v else if i=t.1 ∨ i=t.2.2 then -v else 0

def coefficient (w : Fin m → Bool) (r : Fin m) (i : Fin n) : SignType :=
  coefficientBit (triples r) (w r) i

variable (distinct : ∀ r,(triples r).1 ≠ (triples r).2.1 ∧ (triples r).2.2 ≠ (triples r).2.1)
include distinct

private theorem as_clause (w : Fin m → Bool) (r : Fin m) (s : Signs n) :
    clause (w r) (s (triples r).1) (s (triples r).2.1) (s (triples r).2.2) ↔
      ∃ i,coefficient triples w r i ≠ 0 ∧ s i=coefficient triples w r i := by
  let v : SignType := if w r then 1 else -1
  have hn : v≠0 := by dsimp [v]; split <;> decide
  have hn' : -v≠0 := by dsimp [v]; split <;> decide
  have hm : coefficient triples w r (triples r).2.1 = v := by simp [coefficient,coefficientBit,v]
  have hl : coefficient triples w r (triples r).1 = -v := by simp [coefficient,coefficientBit,v,(distinct r).1]
  have hr : coefficient triples w r (triples r).2.2 = -v := by simp [coefficient,coefficientBit,v,(distinct r).2]
  change s (triples r).2.1=v ∨ s (triples r).1= -v ∨ s (triples r).2.2= -v ↔ _
  constructor
  · rintro (h|h|h)
    · exact ⟨_,hm ▸ hn,h.trans hm.symm⟩
    · exact ⟨_,hl ▸ hn',h.trans hl.symm⟩
    · exact ⟨_,hr ▸ hn',h.trans hr.symm⟩
  · rintro ⟨i,hi,hs⟩
    by_cases h : i=(triples r).2.1
    · exact Or.inl (h ▸ hs.trans (h ▸ hm))
    by_cases h' : i=(triples r).1
    · subst i
      exact Or.inr (Or.inl (hs.trans hl))
    by_cases h'' : i=(triples r).2.2
    · subst i
      exact Or.inr (Or.inr (hs.trans hr))
    exact (hi (by simp [coefficient,coefficientBit,h,h',h''])).elim

/-- A permutation of line labels and side reversals carry one clause system
to another if they carry the signed coefficients of every clause. -/
theorem recognized (u w : Fin m → Bool) (p : Fin n → Fin n) (b : Fin m → Fin m) (e : Signs n)
    (hp : Function.Bijective p) (hb : Function.Bijective b) (he : ∀ i,e i≠0)
    (hc : ∀ r i, coefficient triples w r i = e i*coefficient triples u (b r) (p i)) :
    Rel {s | accepts triples u s} {s | accepts triples w s} := by
  classical
  let π := Equiv.ofBijective p hp
  have local_iff (s : Signs n) (r : Fin m) :
      (∃ i,coefficient triples w r i≠0 ∧ transform π e s i=coefficient triples w r i) ↔
      ∃ j,coefficient triples u (b r) j≠0 ∧ s j=coefficient triples u (b r) j := by
    constructor
    · rintro ⟨i,hi,hs⟩
      rw [hc] at hi hs
      exact ⟨p i,right_ne_zero_of_mul hi,mul_left_cancel₀ (he _) hs⟩
    · rintro ⟨j,hj,hs⟩
      obtain ⟨i,rfl⟩ := hp.surjective j
      exact ⟨i,hc r i ▸ mul_ne_zero (he i) hj,by rw [hc];exact congrArg (e i*·) hs⟩
  have equiv (s) : accepts triples w (transform π e s) ↔ accepts triples u s := by
    constructor
    · intro h j
      obtain ⟨r,rfl⟩ := hb.surjective j
      exact (as_clause triples distinct _ _ _).mpr ((local_iff s r).mp ((as_clause triples distinct _ _ _).mp (h r)))
    · intro h r
      exact (as_clause triples distinct _ _ _).mpr ((local_iff s r).mpr ((as_clause triples distinct _ _ _).mp (h (b r))))
  refine ⟨π,e,he,Set.ext fun s => ?_⟩
  constructor
  · intro hs
    let x (i : Fin n) := e (π.symm i)*s (π.symm i)
    have h : transform π e x=s := by funext i; simp [x,transform,inv_pair,he]
    exact ⟨x,(equiv x).mp (h ▸ hs),h⟩
  · rintro ⟨s,hs,rfl⟩
    exact (equiv s).mpr hs

end LeapsInBounds.Proofs.AffineSimple
