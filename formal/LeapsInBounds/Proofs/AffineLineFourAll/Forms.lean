module

public import LeapsInBounds.Proofs.AffineLineFourAll.Moments

/-! # Finite sign descriptions of affine four-line arrangements -/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineLineFourAll

abbrev S4 := Fin 4 → SignType
abbrev S5 := Fin 5 → SignType
abbrev Code := Fin 5 → Fin 6

def masked (c : Code) (s : S5) (i : Fin 5) : SignType := if c i=5 then 0 else s i

def Admits (c : Code) (s : S5) : Prop :=
  let v := masked c s
  (∀ i, v i=0) ∨ ∃ i j, v i = -1 ∧ v j = 1 ∧
    ((∀ k l, v k ≠ 0 → v l ≠ 0 → c k = c l) ∨
    ((∃ a b, v a = -1 ∧ v b = 1 ∧ c a < c b) ∧
     (∃ a b, v a = -1 ∧ v b = 1 ∧ c b < c a)))

set_option synthInstance.maxSize 1024 in
instance (c : Code) (s : S5) : Decidable (Admits c s) := by unfold Admits; dsimp only; infer_instance

def patterns (c : Code) : Set S4 := {s | Admits c (Fin.snoc s 1)}

def Rich (c : Code) : Prop := ∀ i j, i ≠ j → ∃ s, Admits c s ∧ s i=0 ∧ s j≠0

def Two (c : Code) : Prop := ∃ i j, c i ≠ 5 ∧ c j ≠ 5 ∧ c i ≠ c j

def Dense (c : Code) : Prop := ∀ i k, c i ≠ 5 → k < c i → ∃ j,c j=k

def twist (σ : Equiv.Perm (Fin 4)) (e s : S4) (i : Fin 4) := e i * s (σ i)

def Rel (M N : Set S4) : Prop := ∃ σ e, (∀ i, e i≠0) ∧ N = twist σ e '' M

private theorem inv_pair (e s : SignType) (he : e≠0) : e*(e*s)=s := by
  cases e <;> cases s <;> first | rfl | exact (he rfl).elim

theorem twist_surjective (σ : Equiv.Perm (Fin 4)) (e : S4) (he : ∀ i,e i≠0) :
    Function.Surjective (twist σ e) := by
  intro s
  refine ⟨fun i => e (σ.symm i)*s (σ.symm i),funext fun i => ?_⟩
  simp [twist,inv_pair,he]

theorem rel_of_iff {M N : Set S4} (σ : Equiv.Perm (Fin 4)) (e : S4)
    (he : ∀ i, e i≠0) (h : ∀ s, twist σ e s ∈ N ↔ s ∈ M) : Rel M N := by
  refine ⟨σ,e,he,Set.ext fun s => ?_⟩
  constructor
  · intro hs
    obtain ⟨u,rfl⟩ := twist_surjective σ e he s
    exact ⟨u,(h u).mp hs,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact (h u).mpr hu

theorem Rel.trans {M N P : Set S4} (a : Rel M N) (b : Rel N P) : Rel M P := by
  obtain ⟨σ,e,he,rfl⟩ := a
  obtain ⟨τ,f,hf,rfl⟩ := b
  refine ⟨τ.trans σ,fun i => f i*e (τ i),fun i => mul_ne_zero (hf _) (he _),?_⟩
  rw [Set.image_image]
  congr 1
  funext s i
  simp [twist,mul_assoc]

theorem Rel.symm {M N : Set S4} (a : Rel M N) : Rel N M := by
  obtain ⟨σ,e,he,rfl⟩ := a
  refine ⟨σ.symm,fun i => e (σ.symm i),fun i => he _,?_⟩
  rw [Set.image_image]
  have h : (fun x => twist σ.symm (fun i => e (σ.symm i)) (twist σ e x)) = id := by
    funext s i
    simp [twist,inv_pair,he]
  simp [h]

def extend (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) where
  toFun := Fin.snoc (fun i => (σ i).castSucc) 4
  invFun := Fin.snoc (fun i => (σ.symm i).castSucc) 4
  left_inv i := by induction i using Fin.lastCases <;> first | rfl | simp
  right_inv i := by induction i using Fin.lastCases <;> first | rfl | simp

@[simp] theorem extend_cast (σ : Equiv.Perm (Fin 4)) (i) :
    extend σ i.castSucc = (σ i).castSucc := by simp [extend]
@[simp] theorem extend_last (σ : Equiv.Perm (Fin 4)) : extend σ 4 = 4 := by rfl

theorem admits_comp (π : Equiv.Perm (Fin 5)) (c : Code) (s : S5) :
    Admits (c ∘ π) (s ∘ π) ↔ Admits c s := by
  unfold Admits
  simp only [masked,Function.comp_apply]
  constructor <;> intro H
  · rcases H with z | ⟨i,j,hi,hj,u|⟨⟨a,b,ha,hb,ab⟩,d,f,hd,hf,fd⟩⟩
    · exact Or.inl (fun k => by simpa using z (π.symm k))
    · exact Or.inr ⟨π i,π j,hi,hj,Or.inl (fun k l hk hl => by
        simpa using u (π.symm k) (π.symm l) (by simpa using hk) (by simpa using hl))⟩
    · exact Or.inr ⟨π i,π j,hi,hj,Or.inr ⟨⟨π a,π b,ha,hb,ab⟩,π d,π f,hd,hf,fd⟩⟩
  · rcases H with z | ⟨i,j,hi,hj,u|⟨⟨a,b,ha,hb,ab⟩,d,f,hd,hf,fd⟩⟩
    · exact Or.inl (fun k => z (π k))
    · refine Or.inr ⟨π.symm i,π.symm j,by simpa using hi,by simpa using hj,Or.inl ?_⟩
      exact fun k l hk hl => u _ _ hk hl
    · refine Or.inr ⟨π.symm i,π.symm j,by simpa using hi,by simpa using hj,Or.inr ?_⟩
      exact ⟨⟨π.symm a,π.symm b,by simpa using ha,by simpa using hb,by simpa using ab⟩,
        π.symm d,π.symm f,by simpa using hd,by simpa using hf,by simpa using fd⟩

theorem patterns_relabel (σ : Equiv.Perm (Fin 4)) (c : Code) :
    Rel (patterns c) (patterns (c ∘ extend σ)) := by
  apply rel_of_iff σ (fun _ => 1) (by simp)
  intro s
  have hh : Fin.snoc (twist σ (fun _ => 1) s) (1 : SignType) =
      Fin.snoc s 1 ∘ extend σ := by
    funext j
    induction j using Fin.lastCases <;> first | rfl | simp [extend,twist,Function.comp_def]
  change Admits _ (Fin.snoc _ _) ↔ Admits _ (Fin.snoc _ _)
  rw [hh]
  exact admits_comp _ _ _

end LeapsInBounds.Proofs.AffineLineFourAll
