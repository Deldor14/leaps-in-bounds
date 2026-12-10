module

public import LeapsInBounds.Proofs.AffineLineFourAll.Forms
import Mathlib.Tactic
public import Mathlib.Data.Fin.VecNotation

/-! # The eight essential marked types on five columns

The first four levels are sorted and unused levels are removed. A value
of 5 marks a free coordinate. There are 96 such codes, 35 of which have
two distinct active directions and permit each pair of coordinates to
be separated. The witnesses below identify their eight sign systems.
The finite checks use the Lean kernel.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.AffineLineFourAll

set_option synthInstance.maxSize 1024

def representatives : Fin 8 → Code :=
  ![![0,0,1,1,2],![0,0,1,2,1],![0,0,1,2,3],![0,0,1,3,2],![0,1,2,3,0],![0,1,2,3,4],![0,1,2,3,5],![0,1,2,5,3]]

private noncomputable def perm (f : Fin 4 → Fin 4) (h : Function.Bijective f) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective f h

private theorem recognized (c : Code) (k : Fin 8) (f : Fin 4 → Fin 4) (e : S4)
    (hf : Function.Bijective f) (he : ∀ i,e i≠0)
    (h : ∀ a b d z : SignType, let s : S4 := ![a,b,d,z]
      Admits c (Fin.snoc (fun i => e i*s (f i)) 1) ↔ Admits (representatives k) (Fin.snoc s 1)) :
    ∃ k,Rel (patterns (representatives k)) (patterns c) := by
  refine ⟨k,rel_of_iff (perm f hf) e he (fun s => ?_)⟩
  have heq : ![s 0,s 1,s 2,s 3] = s := by funext i; fin_cases i <;> rfl
  change Admits c (Fin.snoc (fun i => e i*s (f i)) 1) ↔ Admits (representatives k) (Fin.snoc s 1)
  simpa only [heq] using h (s 0) (s 1) (s 2) (s 3)

private theorem impossible (c : Code) (i j : Fin 5) (hne : i ≠ j)
    (h : ∀ a b d e f : SignType, let s : S5 := ![a,b,d,e,f]
      Admits c s → s i = 0 → s j = 0) : ¬Rich c := by
  intro good
  obtain ⟨s,hs,hi,hj⟩ := good i j hne
  have heq : ![s 0,s 1,s 2,s 3,s 4] = s := by funext i; fin_cases i <;> rfl
  have hh := h (s 0) (s 1) (s 2) (s 3) (s 4)
  dsimp only at hh
  rw [heq] at hh
  exact hj (hh hs hi)

private instance (c : Code) : Decidable (Two c) := by unfold Two; infer_instance

private theorem entry0 (_rich : Rich ![0,0,0,0,0]) (_two : Two ![0,0,0,0,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,0,0,0]) := by
  exact ((by decide : ¬Two ![0,0,0,0,0]) _two).elim

private theorem entry1 (_rich : Rich ![0,0,0,0,1]) (_two : Two ![0,0,0,0,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,0,0,1]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry2 (_rich : Rich ![0,0,0,0,5]) (_two : Two ![0,0,0,0,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,0,0,5]) := by
  exact ((by decide : ¬Two ![0,0,0,0,5]) _two).elim

private theorem entry3 (_rich : Rich ![0,0,0,1,0]) (_two : Two ![0,0,0,1,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,0,1,0]) := by
  exact (impossible _ 0 3 (by decide) (by decide +kernel) _rich).elim

private theorem entry4 (_rich : Rich ![0,0,0,1,1]) (_two : Two ![0,0,0,1,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,0,1,1]) := by
  exact (impossible _ 3 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry5 (_rich : Rich ![0,0,0,1,2]) (_two : Two ![0,0,0,1,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,0,1,2]) := by
  exact (impossible _ 3 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry6 (_rich : Rich ![0,0,0,1,5]) (_two : Two ![0,0,0,1,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,0,1,5]) := by
  exact (impossible _ 0 3 (by decide) (by decide +kernel) _rich).elim

private theorem entry7 (_rich : Rich ![0,0,0,2,1]) (_two : Two ![0,0,0,2,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,0,2,1]) := by
  exact (impossible _ 3 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry8 (_rich : Rich ![0,0,0,5,0]) (_two : Two ![0,0,0,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,0,5,0]) := by
  exact ((by decide : ¬Two ![0,0,0,5,0]) _two).elim

private theorem entry9 (_rich : Rich ![0,0,0,5,1]) (_two : Two ![0,0,0,5,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,0,5,1]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry10 (_rich : Rich ![0,0,0,5,5]) (_two : Two ![0,0,0,5,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,0,5,5]) := by
  exact ((by decide : ¬Two ![0,0,0,5,5]) _two).elim

private theorem entry11 (_rich : Rich ![0,0,1,1,0]) (_two : Two ![0,0,1,1,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,1,0]) := by
  exact (impossible _ 2 3 (by decide) (by decide +kernel) _rich).elim

private theorem entry12 (_rich : Rich ![0,0,1,1,1]) (_two : Two ![0,0,1,1,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,1,1]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry13 (_rich : Rich ![0,0,1,1,2]) (_two : Two ![0,0,1,1,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,1,2]) := by
  apply recognized _ 0 ![0,1,2,3] ![1,1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry14 (_rich : Rich ![0,0,1,1,5]) (_two : Two ![0,0,1,1,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,1,5]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry15 (_rich : Rich ![0,0,1,2,0]) (_two : Two ![0,0,1,2,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,2,0]) := by
  exact (impossible _ 2 3 (by decide) (by decide +kernel) _rich).elim

private theorem entry16 (_rich : Rich ![0,0,1,2,1]) (_two : Two ![0,0,1,2,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,2,1]) := by
  apply recognized _ 1 ![0,1,2,3] ![1,1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry17 (_rich : Rich ![0,0,1,2,2]) (_two : Two ![0,0,1,2,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,2,2]) := by
  apply recognized _ 1 ![0,1,3,2] ![-1,-1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry18 (_rich : Rich ![0,0,1,2,3]) (_two : Two ![0,0,1,2,3]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,2,3]) := by
  apply recognized _ 2 ![0,1,2,3] ![1,1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry19 (_rich : Rich ![0,0,1,2,5]) (_two : Two ![0,0,1,2,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,2,5]) := by
  exact (impossible _ 2 3 (by decide) (by decide +kernel) _rich).elim

private theorem entry20 (_rich : Rich ![0,0,1,3,2]) (_two : Two ![0,0,1,3,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,3,2]) := by
  apply recognized _ 3 ![0,1,2,3] ![1,1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry21 (_rich : Rich ![0,0,1,5,0]) (_two : Two ![0,0,1,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,5,0]) := by
  exact (impossible _ 0 2 (by decide) (by decide +kernel) _rich).elim

private theorem entry22 (_rich : Rich ![0,0,1,5,1]) (_two : Two ![0,0,1,5,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,5,1]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry23 (_rich : Rich ![0,0,1,5,2]) (_two : Two ![0,0,1,5,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,5,2]) := by
  exact (impossible _ 2 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry24 (_rich : Rich ![0,0,1,5,5]) (_two : Two ![0,0,1,5,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,1,5,5]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry25 (_rich : Rich ![0,0,2,2,1]) (_two : Two ![0,0,2,2,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,2,2,1]) := by
  apply recognized _ 0 ![0,1,2,3] ![-1,-1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry26 (_rich : Rich ![0,0,2,3,1]) (_two : Two ![0,0,2,3,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,2,3,1]) := by
  apply recognized _ 2 ![0,1,3,2] ![-1,-1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry27 (_rich : Rich ![0,0,2,5,1]) (_two : Two ![0,0,2,5,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,2,5,1]) := by
  exact (impossible _ 2 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry28 (_rich : Rich ![0,0,5,5,0]) (_two : Two ![0,0,5,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,5,5,0]) := by
  exact ((by decide : ¬Two ![0,0,5,5,0]) _two).elim

private theorem entry29 (_rich : Rich ![0,0,5,5,1]) (_two : Two ![0,0,5,5,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,5,5,1]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry30 (_rich : Rich ![0,0,5,5,5]) (_two : Two ![0,0,5,5,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,0,5,5,5]) := by
  exact ((by decide : ¬Two ![0,0,5,5,5]) _two).elim

private theorem entry31 (_rich : Rich ![0,1,1,1,0]) (_two : Two ![0,1,1,1,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,1,0]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry32 (_rich : Rich ![0,1,1,1,1]) (_two : Two ![0,1,1,1,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,1,1]) := by
  exact (impossible _ 1 0 (by decide) (by decide +kernel) _rich).elim

private theorem entry33 (_rich : Rich ![0,1,1,1,2]) (_two : Two ![0,1,1,1,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,1,2]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry34 (_rich : Rich ![0,1,1,1,5]) (_two : Two ![0,1,1,1,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,1,5]) := by
  exact (impossible _ 1 0 (by decide) (by decide +kernel) _rich).elim

private theorem entry35 (_rich : Rich ![0,1,1,2,0]) (_two : Two ![0,1,1,2,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,2,0]) := by
  apply recognized _ 1 ![2,0,1,3] ![1,1,1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry36 (_rich : Rich ![0,1,1,2,1]) (_two : Two ![0,1,1,2,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,2,1]) := by
  exact (impossible _ 0 3 (by decide) (by decide +kernel) _rich).elim

private theorem entry37 (_rich : Rich ![0,1,1,2,2]) (_two : Two ![0,1,1,2,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,2,2]) := by
  apply recognized _ 1 ![3,0,1,2] ![-1,1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry38 (_rich : Rich ![0,1,1,2,3]) (_two : Two ![0,1,1,2,3]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,2,3]) := by
  apply recognized _ 3 ![2,0,1,3] ![-1,-1,-1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry39 (_rich : Rich ![0,1,1,2,5]) (_two : Two ![0,1,1,2,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,2,5]) := by
  exact (impossible _ 0 3 (by decide) (by decide +kernel) _rich).elim

private theorem entry40 (_rich : Rich ![0,1,1,3,2]) (_two : Two ![0,1,1,3,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,3,2]) := by
  apply recognized _ 2 ![2,0,1,3] ![-1,-1,-1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry41 (_rich : Rich ![0,1,1,5,0]) (_two : Two ![0,1,1,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,5,0]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry42 (_rich : Rich ![0,1,1,5,1]) (_two : Two ![0,1,1,5,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,5,1]) := by
  exact (impossible _ 1 0 (by decide) (by decide +kernel) _rich).elim

private theorem entry43 (_rich : Rich ![0,1,1,5,2]) (_two : Two ![0,1,1,5,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,5,2]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry44 (_rich : Rich ![0,1,1,5,5]) (_two : Two ![0,1,1,5,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,1,5,5]) := by
  exact (impossible _ 1 0 (by decide) (by decide +kernel) _rich).elim

private theorem entry45 (_rich : Rich ![0,1,2,2,0]) (_two : Two ![0,1,2,2,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,2,0]) := by
  apply recognized _ 1 ![2,3,0,1] ![1,1,-1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry46 (_rich : Rich ![0,1,2,2,1]) (_two : Two ![0,1,2,2,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,2,1]) := by
  apply recognized _ 1 ![3,2,0,1] ![1,1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry47 (_rich : Rich ![0,1,2,2,2]) (_two : Two ![0,1,2,2,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,2,2]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry48 (_rich : Rich ![0,1,2,2,3]) (_two : Two ![0,1,2,2,3]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,2,3]) := by
  apply recognized _ 2 ![3,2,0,1] ![-1,-1,-1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry49 (_rich : Rich ![0,1,2,2,5]) (_two : Two ![0,1,2,2,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,2,5]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry50 (_rich : Rich ![0,1,2,3,0]) (_two : Two ![0,1,2,3,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,3,0]) := by
  apply recognized _ 4 ![0,1,2,3] ![1,1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry51 (_rich : Rich ![0,1,2,3,1]) (_two : Two ![0,1,2,3,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,3,1]) := by
  apply recognized _ 4 ![1,0,3,2] ![1,1,-1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry52 (_rich : Rich ![0,1,2,3,2]) (_two : Two ![0,1,2,3,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,3,2]) := by
  apply recognized _ 4 ![2,1,0,3] ![1,1,1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry53 (_rich : Rich ![0,1,2,3,3]) (_two : Two ![0,1,2,3,3]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,3,3]) := by
  apply recognized _ 4 ![1,2,3,0] ![-1,-1,-1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry54 (_rich : Rich ![0,1,2,3,4]) (_two : Two ![0,1,2,3,4]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,3,4]) := by
  apply recognized _ 5 ![0,1,2,3] ![1,1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry55 (_rich : Rich ![0,1,2,3,5]) (_two : Two ![0,1,2,3,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,3,5]) := by
  apply recognized _ 6 ![0,1,2,3] ![-1,-1,-1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry56 (_rich : Rich ![0,1,2,4,3]) (_two : Two ![0,1,2,4,3]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,4,3]) := by
  apply recognized _ 5 ![1,2,3,0] ![1,1,1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry57 (_rich : Rich ![0,1,2,5,0]) (_two : Two ![0,1,2,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,5,0]) := by
  exact (impossible _ 1 2 (by decide) (by decide +kernel) _rich).elim

private theorem entry58 (_rich : Rich ![0,1,2,5,1]) (_two : Two ![0,1,2,5,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,5,1]) := by
  exact (impossible _ 0 2 (by decide) (by decide +kernel) _rich).elim

private theorem entry59 (_rich : Rich ![0,1,2,5,2]) (_two : Two ![0,1,2,5,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,5,2]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry60 (_rich : Rich ![0,1,2,5,3]) (_two : Two ![0,1,2,5,3]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,5,3]) := by
  apply recognized _ 7 ![0,1,2,3] ![1,1,1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry61 (_rich : Rich ![0,1,2,5,5]) (_two : Two ![0,1,2,5,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,2,5,5]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry62 (_rich : Rich ![0,1,3,3,2]) (_two : Two ![0,1,3,3,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,3,3,2]) := by
  apply recognized _ 2 ![2,3,0,1] ![1,1,-1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry63 (_rich : Rich ![0,1,3,4,2]) (_two : Two ![0,1,3,4,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,3,4,2]) := by
  apply recognized _ 5 ![1,0,3,2] ![-1,-1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry64 (_rich : Rich ![0,1,3,5,2]) (_two : Two ![0,1,3,5,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,3,5,2]) := by
  apply recognized _ 7 ![1,0,2,3] ![-1,-1,1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry65 (_rich : Rich ![0,1,5,5,0]) (_two : Two ![0,1,5,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,5,5,0]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry66 (_rich : Rich ![0,1,5,5,1]) (_two : Two ![0,1,5,5,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,5,5,1]) := by
  exact (impossible _ 1 0 (by decide) (by decide +kernel) _rich).elim

private theorem entry67 (_rich : Rich ![0,1,5,5,2]) (_two : Two ![0,1,5,5,2]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,5,5,2]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry68 (_rich : Rich ![0,1,5,5,5]) (_two : Two ![0,1,5,5,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,1,5,5,5]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry69 (_rich : Rich ![0,2,2,2,1]) (_two : Two ![0,2,2,2,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,2,2,2,1]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry70 (_rich : Rich ![0,2,2,3,1]) (_two : Two ![0,2,2,3,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,2,2,3,1]) := by
  apply recognized _ 2 ![3,0,1,2] ![1,-1,-1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry71 (_rich : Rich ![0,2,2,5,1]) (_two : Two ![0,2,2,5,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,2,2,5,1]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry72 (_rich : Rich ![0,2,3,3,1]) (_two : Two ![0,2,3,3,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,2,3,3,1]) := by
  apply recognized _ 3 ![2,3,0,1] ![1,1,-1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry73 (_rich : Rich ![0,2,3,4,1]) (_two : Two ![0,2,3,4,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,2,3,4,1]) := by
  apply recognized _ 5 ![0,3,2,1] ![-1,1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry74 (_rich : Rich ![0,2,3,5,1]) (_two : Two ![0,2,3,5,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,2,3,5,1]) := by
  apply recognized _ 7 ![0,2,1,3] ![-1,1,1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry75 (_rich : Rich ![0,2,5,5,1]) (_two : Two ![0,2,5,5,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,2,5,5,1]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry76 (_rich : Rich ![0,5,5,5,0]) (_two : Two ![0,5,5,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,5,5,5,0]) := by
  exact ((by decide : ¬Two ![0,5,5,5,0]) _two).elim

private theorem entry77 (_rich : Rich ![0,5,5,5,1]) (_two : Two ![0,5,5,5,1]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,5,5,5,1]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry78 (_rich : Rich ![0,5,5,5,5]) (_two : Two ![0,5,5,5,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![0,5,5,5,5]) := by
  exact ((by decide : ¬Two ![0,5,5,5,5]) _two).elim

private theorem entry79 (_rich : Rich ![1,1,1,1,0]) (_two : Two ![1,1,1,1,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,1,1,1,0]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry80 (_rich : Rich ![1,1,1,2,0]) (_two : Two ![1,1,1,2,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,1,1,2,0]) := by
  exact (impossible _ 3 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry81 (_rich : Rich ![1,1,1,5,0]) (_two : Two ![1,1,1,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,1,1,5,0]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry82 (_rich : Rich ![1,1,2,2,0]) (_two : Two ![1,1,2,2,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,1,2,2,0]) := by
  apply recognized _ 0 ![0,1,2,3] ![-1,-1,-1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry83 (_rich : Rich ![1,1,2,3,0]) (_two : Two ![1,1,2,3,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,1,2,3,0]) := by
  apply recognized _ 2 ![0,1,2,3] ![-1,-1,-1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry84 (_rich : Rich ![1,1,2,5,0]) (_two : Two ![1,1,2,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,1,2,5,0]) := by
  exact (impossible _ 2 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry85 (_rich : Rich ![1,1,5,5,0]) (_two : Two ![1,1,5,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,1,5,5,0]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry86 (_rich : Rich ![1,2,2,2,0]) (_two : Two ![1,2,2,2,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,2,2,2,0]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry87 (_rich : Rich ![1,2,2,3,0]) (_two : Two ![1,2,2,3,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,2,2,3,0]) := by
  apply recognized _ 3 ![2,0,1,3] ![1,1,1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry88 (_rich : Rich ![1,2,2,5,0]) (_two : Two ![1,2,2,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,2,2,5,0]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry89 (_rich : Rich ![1,2,3,3,0]) (_two : Two ![1,2,3,3,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,2,3,3,0]) := by
  apply recognized _ 2 ![3,2,0,1] ![1,1,1,1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry90 (_rich : Rich ![1,2,3,4,0]) (_two : Two ![1,2,3,4,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,2,3,4,0]) := by
  apply recognized _ 5 ![0,1,2,3] ![-1,-1,-1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry91 (_rich : Rich ![1,2,3,5,0]) (_two : Two ![1,2,3,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,2,3,5,0]) := by
  apply recognized _ 7 ![0,1,2,3] ![-1,-1,-1,-1] (by constructor <;> decide) (by decide)
  decide +kernel

private theorem entry92 (_rich : Rich ![1,2,5,5,0]) (_two : Two ![1,2,5,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,2,5,5,0]) := by
  exact (impossible _ 0 1 (by decide) (by decide +kernel) _rich).elim

private theorem entry93 (_rich : Rich ![1,5,5,5,0]) (_two : Two ![1,5,5,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![1,5,5,5,0]) := by
  exact (impossible _ 0 4 (by decide) (by decide +kernel) _rich).elim

private theorem entry94 (_rich : Rich ![5,5,5,5,0]) (_two : Two ![5,5,5,5,0]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![5,5,5,5,0]) := by
  exact ((by decide : ¬Two ![5,5,5,5,0]) _two).elim

private theorem entry95 (_rich : Rich ![5,5,5,5,5]) (_two : Two ![5,5,5,5,5]) :
    ∃ k,Rel (patterns (representatives k)) (patterns ![5,5,5,5,5]) := by
  exact ((by decide : ¬Two ![5,5,5,5,5]) _two).elim

private abbrev Levels := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6

private def codes : List Levels :=
  [(0,0,0,0,0),
   (0,0,0,0,1),
   (0,0,0,0,5),
   (0,0,0,1,0),
   (0,0,0,1,1),
   (0,0,0,1,2),
   (0,0,0,1,5),
   (0,0,0,2,1),
   (0,0,0,5,0),
   (0,0,0,5,1),
   (0,0,0,5,5),
   (0,0,1,1,0),
   (0,0,1,1,1),
   (0,0,1,1,2),
   (0,0,1,1,5),
   (0,0,1,2,0),
   (0,0,1,2,1),
   (0,0,1,2,2),
   (0,0,1,2,3),
   (0,0,1,2,5),
   (0,0,1,3,2),
   (0,0,1,5,0),
   (0,0,1,5,1),
   (0,0,1,5,2),
   (0,0,1,5,5),
   (0,0,2,2,1),
   (0,0,2,3,1),
   (0,0,2,5,1),
   (0,0,5,5,0),
   (0,0,5,5,1),
   (0,0,5,5,5),
   (0,1,1,1,0),
   (0,1,1,1,1),
   (0,1,1,1,2),
   (0,1,1,1,5),
   (0,1,1,2,0),
   (0,1,1,2,1),
   (0,1,1,2,2),
   (0,1,1,2,3),
   (0,1,1,2,5),
   (0,1,1,3,2),
   (0,1,1,5,0),
   (0,1,1,5,1),
   (0,1,1,5,2),
   (0,1,1,5,5),
   (0,1,2,2,0),
   (0,1,2,2,1),
   (0,1,2,2,2),
   (0,1,2,2,3),
   (0,1,2,2,5),
   (0,1,2,3,0),
   (0,1,2,3,1),
   (0,1,2,3,2),
   (0,1,2,3,3),
   (0,1,2,3,4),
   (0,1,2,3,5),
   (0,1,2,4,3),
   (0,1,2,5,0),
   (0,1,2,5,1),
   (0,1,2,5,2),
   (0,1,2,5,3),
   (0,1,2,5,5),
   (0,1,3,3,2),
   (0,1,3,4,2),
   (0,1,3,5,2),
   (0,1,5,5,0),
   (0,1,5,5,1),
   (0,1,5,5,2),
   (0,1,5,5,5),
   (0,2,2,2,1),
   (0,2,2,3,1),
   (0,2,2,5,1),
   (0,2,3,3,1),
   (0,2,3,4,1),
   (0,2,3,5,1),
   (0,2,5,5,1),
   (0,5,5,5,0),
   (0,5,5,5,1),
   (0,5,5,5,5),
   (1,1,1,1,0),
   (1,1,1,2,0),
   (1,1,1,5,0),
   (1,1,2,2,0),
   (1,1,2,3,0),
   (1,1,2,5,0),
   (1,1,5,5,0),
   (1,2,2,2,0),
   (1,2,2,3,0),
   (1,2,2,5,0),
   (1,2,3,3,0),
   (1,2,3,4,0),
   (1,2,3,5,0),
   (1,2,5,5,0),
   (1,5,5,5,0),
   (5,5,5,5,0),
   (5,5,5,5,5)]

private instance (c : Code) : Decidable (Dense c) := by unfold Dense; infer_instance

private theorem exhaustive (a b c d e : Fin 6) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d)
    (hd : Dense ![a,b,c,d,e]) : (a,b,c,d,e) ∈ codes := by
  revert a b c d e
  decide +kernel

theorem classify_sorted (q : Code) (sorted : Monotone (fun i : Fin 4 => q i.castSucc))
    (dense : Dense q) (rich : Rich q) (two : Two q) :
    ∃ k,Rel (patterns (representatives k)) (patterns q) := by
  have he : ![q 0,q 1,q 2,q 3,q 4] = q := by funext i; fin_cases i <;> rfl
  have h := exhaustive (q 0) (q 1) (q 2) (q 3) (q 4)
    (sorted (show (0:Fin 4) ≤ 1 by decide)) (sorted (show (1:Fin 4) ≤ 2 by decide))
    (sorted (show (2:Fin 4) ≤ 3 by decide)) (he ▸ dense)
  let f (z : Levels) : Code := ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
  have hw : q ∈ codes.map f := he ▸ List.mem_map.mpr ⟨_,h,rfl⟩
  generalize eh : codes.map f = ys at hw
  have all : ∀ v ∈ ys, Rich v → Two v → ∃ k,Rel (patterns (representatives k)) (patterns v) := by
    subst ys
    intro v hv
    simp only [codes,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact entry0
    · exact entry1
    · exact entry2
    · exact entry3
    · exact entry4
    · exact entry5
    · exact entry6
    · exact entry7
    · exact entry8
    · exact entry9
    · exact entry10
    · exact entry11
    · exact entry12
    · exact entry13
    · exact entry14
    · exact entry15
    · exact entry16
    · exact entry17
    · exact entry18
    · exact entry19
    · exact entry20
    · exact entry21
    · exact entry22
    · exact entry23
    · exact entry24
    · exact entry25
    · exact entry26
    · exact entry27
    · exact entry28
    · exact entry29
    · exact entry30
    · exact entry31
    · exact entry32
    · exact entry33
    · exact entry34
    · exact entry35
    · exact entry36
    · exact entry37
    · exact entry38
    · exact entry39
    · exact entry40
    · exact entry41
    · exact entry42
    · exact entry43
    · exact entry44
    · exact entry45
    · exact entry46
    · exact entry47
    · exact entry48
    · exact entry49
    · exact entry50
    · exact entry51
    · exact entry52
    · exact entry53
    · exact entry54
    · exact entry55
    · exact entry56
    · exact entry57
    · exact entry58
    · exact entry59
    · exact entry60
    · exact entry61
    · exact entry62
    · exact entry63
    · exact entry64
    · exact entry65
    · exact entry66
    · exact entry67
    · exact entry68
    · exact entry69
    · exact entry70
    · exact entry71
    · exact entry72
    · exact entry73
    · exact entry74
    · exact entry75
    · exact entry76
    · exact entry77
    · exact entry78
    · exact entry79
    · exact entry80
    · exact entry81
    · exact entry82
    · exact entry83
    · exact entry84
    · exact entry85
    · exact entry86
    · exact entry87
    · exact entry88
    · exact entry89
    · exact entry90
    · exact entry91
    · exact entry92
    · exact entry93
    · exact entry94
    · exact entry95
  exact all q hw rich two

end LeapsInBounds.Proofs.AffineLineFourAll
