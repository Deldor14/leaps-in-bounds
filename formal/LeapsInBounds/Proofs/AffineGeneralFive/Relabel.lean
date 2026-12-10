module

public import LeapsInBounds.Proofs.AffineGeneralFive.Packets
import Mathlib.Tactic

/-! # Checking signed relabelings of the ten clauses -/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineGeneralFive

def transform (π : Equiv.Perm (Fin 5)) (e s : Signs) (i : Fin 5) : SignType := e i*s (π i)

def Rel (M N : Set Signs) : Prop :=
  ∃ (π : Equiv.Perm (Fin 5)) (e : Signs), (∀ i,e i≠0) ∧ N = transform π e '' M

private theorem inv_pair (e s : SignType) (he : e≠0) : e*(e*s)=s := by
  cases e <;> cases s <;> first | rfl | exact (he rfl).elim

theorem Rel.trans {M N P : Set Signs} (a : Rel M N) (b : Rel N P) : Rel M P := by
  obtain ⟨σ,e,he,rfl⟩ := a
  obtain ⟨τ,f,hf,rfl⟩ := b
  refine ⟨τ.trans σ,fun i => f i*e (τ i),fun i => mul_ne_zero (hf _) (he _),?_⟩
  rw [Set.image_image]
  congr 1
  funext s i
  simp [transform,mul_assoc]

theorem Rel.symm {M N : Set Signs} (a : Rel M N) : Rel N M := by
  obtain ⟨σ,e,he,rfl⟩ := a
  refine ⟨σ.symm,fun i => e (σ.symm i),fun i => he _,?_⟩
  rw [Set.image_image]
  have h : (fun x => transform σ.symm (fun i => e (σ.symm i)) (transform σ e x)) = id := by
    funext s i
    simp [transform,inv_pair,he]
  simp [h]

def coefficient (w : Word) (r : Fin 10) (i : Fin 5) : SignType :=
  let v : SignType := if w r then 1 else -1
  if i=(triples r).2.1 then v else if i=(triples r).1 ∨ i=(triples r).2.2 then -v else 0

private theorem as_clause (w : Word) (r : Fin 10) (s : Signs) :
    clause (w r) (s (triples r).1) (s (triples r).2.1) (s (triples r).2.2) ↔
      ∃ i,coefficient w r i ≠ 0 ∧ s i=coefficient w r i := by
  let v : SignType := if w r then 1 else -1
  have hn : v≠0 := by dsimp [v]; split <;> decide
  have hn' : -v≠0 := by dsimp [v]; split <;> decide
  have distinct : ∀ r,(triples r).1 ≠ (triples r).2.1 ∧ (triples r).2.2 ≠ (triples r).2.1 := by decide
  have hm : coefficient w r (triples r).2.1 = v := by simp [coefficient,v]
  have hl : coefficient w r (triples r).1 = -v := by simp [coefficient,v,(distinct r).1]
  have hr : coefficient w r (triples r).2.2 = -v := by simp [coefficient,v,(distinct r).2]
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
    exact (hi (by simp [coefficient,h,h',h''])).elim

/-- A permutation of line labels and side reversals carry one clause system
to another if they carry the signed coefficients of all ten clauses. -/
theorem recognized (u w : Word) (p : Fin 5 → Fin 5) (b : Fin 10 → Fin 10) (e : Signs)
    (hp : Function.Bijective p) (hb : Function.Bijective b) (he : ∀ i,e i≠0)
    (hc : ∀ r i, coefficient w r i = e i*coefficient u (b r) (p i)) :
    Rel {s | accepts u s} {s | accepts w s} := by
  classical
  let π := Equiv.ofBijective p hp
  have local_iff (s : Signs) (r : Fin 10) :
      (∃ i,coefficient w r i≠0 ∧ transform π e s i=coefficient w r i) ↔
      ∃ j,coefficient u (b r) j≠0 ∧ s j=coefficient u (b r) j := by
    constructor
    · rintro ⟨i,hi,hs⟩
      rw [hc] at hi hs
      exact ⟨p i,right_ne_zero_of_mul hi,mul_left_cancel₀ (he _) hs⟩
    · rintro ⟨j,hj,hs⟩
      obtain ⟨i,rfl⟩ := hp.surjective j
      exact ⟨i,hc r i ▸ mul_ne_zero (he i) hj,by rw [hc];exact congrArg (e i*·) hs⟩
  have equiv (s) : accepts w (transform π e s) ↔ accepts u s := by
    constructor
    · intro h j
      obtain ⟨r,rfl⟩ := hb.surjective j
      exact (as_clause _ _ _).mpr ((local_iff s r).mp ((as_clause _ _ _).mp (h r)))
    · intro h r
      exact (as_clause _ _ _).mpr ((local_iff s r).mpr ((as_clause _ _ _).mp (h (b r))))
  refine ⟨π,e,he,Set.ext fun s => ?_⟩
  constructor
  · intro hs
    let x (i : Fin 5) := e (π.symm i)*s (π.symm i)
    have h : transform π e x=s := by funext i; simp [x,transform,inv_pair,he]
    exact ⟨x,(equiv x).mp (h ▸ hs),h⟩
  · rintro ⟨s,hs,rfl⟩
    exact (equiv s).mpr hs

end LeapsInBounds.Proofs.AffineGeneralFive
