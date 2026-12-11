module

public import LeapsInBounds.Proofs.CageMooreDiameter
public import LeapsInBounds.Proofs.DegreeDiameterThreeTrace
import all LeapsInBounds.Proofs.MooreBound
import all LeapsInBounds.Proofs.DegreeDiameterThreeAllDegrees
import Mathlib.Tactic

/-!
# The missing vertex of a girth-seven Moore ball

At excess one each vertex misses exactly one other vertex within three
steps. Symmetry gives an involution. Its sign in the walk polynomial is
opposite to the repeated vertex in the diameter problem.
-/

namespace LeapsInBounds.Proofs.CageSevenExcess

open Matrix SimpleGraph Finset Polynomial DegreeDiameterThreeTrace
open MooreBound (starts paths card_starts sum_card_paths mem_paths)

private abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
variable {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
private abbrev A := G.adjMatrix ℕ
private def near (i j : Fin n) : Prop := ∃ w : G.Walk i j, w.length ≤ 3
private noncomputable def missing : Mat n ℕ := by
  classical
  exact .of fun i j => if near G i j then 0 else 1

omit [DecidableRel G.Adj] in
private lemma symm_missing (i j : Fin n) : missing G i j = missing G j i := by
  classical
  have swap {u v : Fin n} : near G u v → near G v u := by
    rintro ⟨w,hw⟩
    exact ⟨w.reverse,by simpa using hw⟩
  simp [missing,show near G i j ↔ near G j i from ⟨swap,swap⟩]

private lemma row_le (reg : ∀ i, G.degree i = r+1) (girth : G.egirth = 7)
    (order : n = (r+1)*(r^2+r+1)+2) (i : Fin n) : ∑ j, missing G i j ≤ 1 := by
  classical
  have hc := sum_card_paths reg (v := i) (F := ∅) (by simp) (by simp) (D := 3)
    (by rw [girth]; decide)
  rw [← card_starts (by rw [girth]; decide)] at hc
  simp [sum_range_succ] at hc
  have sub : starts G i ∅ 3 ⊆ univ.filter (near G i) := by
    intro j hj
    simp only [starts,mem_image,mem_biUnion,mem_range,mem_paths] at hj
    obtain ⟨⟨u,w⟩,⟨k,hk,hl,-,-⟩,rfl⟩ := hj
    change w.length = k at hl
    exact mem_filter.mpr ⟨mem_univ _,w.reverse,by simp [hl]; omega⟩
  have hs := card_le_card sub
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (near G i)
  have miss : ∑ j, missing G i j = #(univ.filter fun j => ¬ near G i j) := by
    simp [missing,Finset.card_filter,ite_not]
  rw [miss]
  simp only [card_univ,Fintype.card_fin] at split
  have eq : (r+1)*(1+r+r^2) = (r+1)*(r^2+r+1) := by ring
  omega

private lemma base (reg : ∀ i, G.degree i = r+1) (girth : G.egirth = 7)
    (order : n = (r+1)*(r^2+r+1)+2) :
    A G^3 + A G^2 + missing G = (2*r) • A G + r • (1 : Mat n ℕ) + ones ℕ := by
  classical
  let L := A G^3 + A G^2 + missing G
  let R := (2*r) • A G + r • (1 : Mat n ℕ) + ones ℕ
  have low (i j : Fin n) : R i j ≤ L i j := by
    change (2*r)*A G i j + r*(1 : Mat n ℕ) i j + 1 ≤ (A G^3) i j + (A G^2) i j + missing G i j
    by_cases h : near G i j
    · simpa [missing,h] using cover_entry G reg i j h
    · have diff : i ≠ j := by rintro rfl; exact h ⟨.nil,by simp⟩
      have noedge : ¬ G.Adj i j := fun e => h ⟨.cons e .nil,by simp⟩
      simp [missing,h,A,noedge,Matrix.one_apply_ne diff]
  ext i j
  have rows := DegreeDiameterFiveTwo.row_count G (r := r) reg
  have r1 : ∑ j, A G i j = r+1 := by simpa using rows 1 i
  have upp : ∑ j, L i j ≤ ∑ j, R i j := by
    simp only [L,R,Matrix.add_apply,Finset.sum_add_distrib]
    change _ ≤ (∑ j, (2*r) * A G i j) + (∑ j, r*(1 : Mat n ℕ) i j) + (∑ j, 1)
    rw [← Finset.mul_sum,← Finset.mul_sum,rows 3 i,rows 2 i,r1]
    simp [Matrix.one_apply]
    have := row_le G reg girth order i
    nlinarith only [order,this]
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => low i j)).mp
    (le_antisymm (sum_le_sum fun j _ => low i j) upp) j (mem_univ j)).symm

private lemma row_eq (reg : ∀ i, G.degree i = r+1) (girth : G.egirth = 7)
    (order : n = (r+1)*(r^2+r+1)+2) (i : Fin n) : ∑ j, missing G i j = 1 := by
  have rows := DegreeDiameterFiveTwo.row_count G (r := r) reg
  have r1 : ∑ j, A G i j = r+1 := by simpa using rows 1 i
  have h := congrArg (fun M : Mat n ℕ => ∑ j, M i j) (base G reg girth order)
  simp only [Matrix.add_apply, Finset.sum_add_distrib] at h
  change _ = (∑ j, (2*r) * A G i j) + (∑ j, r*(1 : Mat n ℕ) i j) + (∑ j, 1) at h
  rw [← Finset.mul_sum,← Finset.mul_sum,rows 3 i,rows 2 i,r1] at h
  simp [Matrix.one_apply] at h
  nlinarith only [order,h]

private theorem equations (R : Type) [CommRing R] (reg : ∀ i, G.degree i = r+1)
    (girth : G.egirth = 7) (order : n = (r+1)*(r^2+r+1)+2) :
    let B := (Nat.castRingHom R).mapMatrix (A G)
    aeval B ((walkPoly R r)^2-1) = ((r+1)*(r^2+r+1)) • ones R ∧
    aeval B ((X-(r+1) • 1)*((walkPoly R r)^2-1)) = 0 := by
  let f := Nat.castRingHom R
  let B := f.mapMatrix (A G)
  let Q := f.mapMatrix (missing G)
  let U := ones (n := n) R
  have mapJ : f.mapMatrix (ones ℕ) = U := by ext i j; exact f.map_one
  have BQ : aeval B (walkPoly R r) = U - Q := by
    have h := congrArg f.mapMatrix (base G reg girth order)
    simp only [map_add,map_nsmul,map_one,map_pow,mapJ] at h
    change B^3+B^2+Q = (2*r) • B + r • (1 : Mat n R) + U at h
    simp only [walkPoly,map_sub,map_add,map_pow,aeval_X,map_nsmul,map_one]
    rw [eq_sub_of_add_eq h]
    abel
  obtain ⟨Q2,QU,UQ⟩ := permutation R (missing G) (symm_missing G) (row_eq G reg girth order)
  have U2 : U*U = n • U := by ext i j; simp [U,ones,Matrix.mul_apply]
  have BU : B*U = (r+1) • U := by
    have h : A G * ones ℕ = (r+1) • ones ℕ := by ext i j; simp [A,ones,reg]
    simpa only [map_mul,map_nsmul,mapJ] using congrArg f.mapMatrix h
  have square : aeval B ((walkPoly R r)^2-1) = ((r+1)*(r^2+r+1)) • U := by
    rw [map_sub,map_pow,map_one,BQ,pow_two,sub_mul,mul_sub,mul_sub,U2,UQ,QU,← pow_two,Q2]
    have hn (V : Mat n R) : n • V = ((r+1)*(r^2+r+1)) • V + (V+V) := by
      conv_lhs => congr; rw [order]
      rw [add_nsmul,two_nsmul]
    rw [hn]
    abel
  refine ⟨square,?_⟩
  rw [map_mul,map_sub,aeval_X,map_nsmul,map_one,square,sub_mul,Matrix.mul_smul,BU,
    Matrix.mul_smul,Matrix.smul_mul,one_mul,sub_self]

private theorem lower_of_no_regular {r : ℕ} (hr : 2 ≤ r)
    (exclude : ∀ (n : ℕ) [Nonempty (Fin n)] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n = (r+1)*(r^2+r+1)+2 → (∀ i, G.degree i = r+1) → G.egirth = 7 → False) :
    Cage.LowerBound (r+1) 7 ((r+1)*(r^2+r+1)+3) := by
  intro n hn G spec
  classical
  let m := (r+1)*(r^2+r+1)+1
  have moore : m = 1+(r+1)*∑ j ∈ range 3, (r+1-1)^j := by simp [m,sum_range_succ]; ring
  have lower := CageMooreDiameter.lower_of_diameter moore
    (DegreeDiameterThreeIrreducible.upper (d := r+1) (by omega)) (by omega)
  have order : n = (r+1)*(r^2+r+1)+2 := by
    by_contra h
    exact lower n (by dsimp [m]; omega) G spec
  have pos : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  have reg (i : Fin n) : G.degree i = r+1 := by
    rw [← spec.1 i, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact exclude n G order reg spec.2

/-- Excluding both orders 187 and 188 reaches the literature lower bound. -/
public theorem lower_six : Cage.LowerBound 6 7 189 := by
  apply lower_of_no_regular (r := 5) (by decide)
  intro n _ G _ order reg girth
  apply DegreeDiameterThreeAllDegrees.trace_test (p := 5) (by decide)
    4 2 0 3 _ DegreeDiameterThreeAllDegrees.certificate_6 G reg (equations G (ZMod 5) reg girth order)
  rw [order]
  simp only [nsmul_eq_mul]
  decide

end LeapsInBounds.Proofs.CageSevenExcess
