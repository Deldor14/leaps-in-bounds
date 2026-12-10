module

public import LeapsInBounds.Proofs.CageSmallExcessBipartite
public import LeapsInBounds.Proofs.CageRegularHeptagon
import all LeapsInBounds.Proofs.CageEvenTwo
import all LeapsInBounds.Proofs.CageEvenExcess
import all LeapsInBounds.Proofs.CageEvenLayers
import all LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import LeapsInBounds.Proofs.CageMooreDiameter
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
# Walk counts at excess two

For an even-girth regular graph at excess two, each vertex has a unique
antipode. Walk counts split into a radial function about the target and a
second radial function about its antipode. The two functions correct one
another at distance one. This gives a prime-power trace obstruction.
-/

namespace LeapsInBounds.Proofs.CageExcessTwoWalks

open Finset SimpleGraph Matrix DegreeDiameterDamerell

/-- The contribution from the previous distance values before the exceptional
neighbor at the antipode is taken into account. The degree is `q+1` and the
girth is `2(k+1)`. -/
public def radialStep (q k : ℕ) {R : Type*} [Ring R] (f : ℕ → R) (j : ℕ) : R :=
  if j = 0 then (q+1 : ℕ) • f 1
  else if j = k+2 then (q+1 : ℕ) • f (k+1)
  else if j = k+1 then (q+1 : ℕ) • f k
  else f (j-1) + q • f (j+1)

private def step {R : Type*} [Ring R] (q k : ℕ) (f g : ℕ → R) (j : ℕ) : R :=
  radialStep q k f j + if j=1 then g (k+2)-g k else 0

/-- The pair of radial walk functions, for the target and its antipode. -/
public def walks (R : Type*) [Ring R] (q k : ℕ) : ℕ → ℕ → R × R
  | 0,j => (if j=0 then 1 else 0,0)
  | t+1,j =>
    let f i := (walks R q k t i).1
    let g i := (walks R q k t i).2
    (step q k f g j, step q k g f j)

variable {n q k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma neighbor_sum {R : Type*} [CommRing R] (f : ℕ → R)
    (conn : G.Connected) (reg : ∀ i, G.degree i = q+1)
    (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    (v a : Fin n) (far : G.dist a v = k+2) (rad : ∀ w, w ≠ a → G.dist w v ≤ k+1)
    (flip : ∀ u w, G.Adj u w → G.dist u v ≠ G.dist w v) (u : Fin n) :
    ∑ w ∈ G.neighborFinset u, f (G.dist w v) =
      radialStep q k f (G.dist u v) + if G.dist u a = 1 then f (k+2)-f k else 0 := by
  classical
  let N := G.neighborFinset u
  let j := G.dist u v
  have nc : #N = q+1 := (G.card_neighborFinset_eq_degree u).trans (reg u)
  have bound (w : Fin n) : G.dist w v ≤ k+2 := by
    by_cases h : w = a
    · simp [h,far]
    · have := rad w h; omega
  have walk (w : Fin n) (hw : w ∈ N) :
      j+1 = G.dist w v ∨ G.dist w v+1 = j := by
    have e := (G.mem_neighborFinset u w).mp hw
    have ne := flip u w e
    have h := nbr_dist u v w e
    dsimp [j]; rcases h with h | h | h <;> omega
  have adjacent : G.dist u a = 1 → j = k+1 := by
    intro h
    have := walk a ((G.mem_neighborFinset u a).mpr (dist_eq_one_iff_adj.mp h))
    have := bound u
    dsimp [j] at *; omega
  change (∑ w ∈ N, f (G.dist w v)) = radialStep q k f j + _
  by_cases last : j = k+1
  · have each (w : Fin n) (hw : w ∈ N) :
        f (G.dist w v) = f k + if w=a then f (k+2)-f k else 0 := by
      by_cases eq : w=a
      · simp [eq,far]
      · have d := rad w eq
        have := walk w hw
        rw [show G.dist w v = k by omega]
        simp [eq]
    rw [sum_congr rfl each,sum_add_distrib,sum_const,nc]
    simp [radialStep,last,sum_ite_eq',N,dist_eq_one_iff_adj]
  rw [ite_eq_right (fun h => last (adjacent h)),add_zero]
  by_cases zero : j=0
  · have each (w : Fin n) (hw : w ∈ N) : G.dist w v = 1 := by have := walk w hw; omega
    simp [sum_congr rfl (fun w hw => congrArg f (each w hw)),nc,radialStep,zero]
  by_cases top : j=k+2
  · have each (w : Fin n) (hw : w ∈ N) : G.dist w v = k+1 := by
      have := walk w hw; have := bound w; omega
    simp [sum_congr rfl (fun w hw => congrArg f (each w hw)),nc,radialStep,top]
  have middle : j ≤ k := by have := bound u; change j ≤ k+2 at this; omega
  obtain ⟨b,ub,db,rest⟩ := CageEvenExcess.branches G conn girth
    (show G.dist u v = (j-1)+1 by change j = _; omega) (by omega)
  have bn : b ∈ N := (G.mem_neighborFinset u b).mpr ub
  have card : #(N.erase b) = q := by rw [card_erase_of_mem bn,nc]; omega
  have each (w : Fin n) (hw : w ∈ N.erase b) : G.dist w v = j+1 := by
    have := rest _ ((G.mem_neighborFinset u w).mp (mem_erase.mp hw).2) (mem_erase.mp hw).1
    omega
  rw [←add_sum_erase N (fun w => f (G.dist w v)) bn,db,
    sum_congr rfl (fun w hw => congrArg f (each w hw)),sum_const,card]
  simp [radialStep,zero,top,last]

/-- Every length has an explicit walk count at each pair of vertices of
the graph, with the same two radial functions for all pairs. -/
public theorem walk_count {R : Type*} [CommRing R] (hq : 3 ≤ q) (hk : 2 ≤ k)
    (reg : ∀ i, G.degree i = q+1) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    (ord : n = 2*(1+q*∑ j ∈ range k, q^j)+2) (v : Fin n) :
    ∃ a : Fin n, G.dist a v = k+2 ∧ ∀ t u,
      (G.adjMatrix R ^ t) u v = (walks R q k t (G.dist u v)).1 +
        (walks R q k t (G.dist u a)).2 := by
  have : Nonempty (Fin n) := ⟨v⟩
  have large : 2 ≤ ∑ j ∈ range k, q^j := by
    have sub : range 2 ⊆ range k := range_mono hk
    have bound := sum_le_sum_of_subset_of_nonneg (f := fun j => q^j) sub fun _ _ _ => Nat.zero_le _
    simp [sum_range_succ] at bound; omega
  have conn := CageEvenExcess.connected G (d := q) (k := k) hk reg girth (by
    rw [ord,add_mul,one_mul]; omega)
  obtain ⟨a,far,rad,flip⟩ := CageEvenTwo.layers_general G hq hk conn reg girth ord v
  obtain ⟨b,far',rad',flip'⟩ := CageEvenTwo.layers_general G hq hk conn reg girth ord a
  have bv : b = v := by
    by_contra h; have := rad' v (Ne.symm h)
    rw [dist_comm,far] at this; omega
  subst b
  refine ⟨a,far,?_⟩
  intro t
  induction t with
  | zero => intro u; simp [walks,Matrix.one_apply,conn.dist_eq_zero_iff]
  | succ t ih =>
    intro u
    let f i := (walks R q k t i).1
    let g i := (walks R q k t i).2
    rw [pow_succ',adjMatrix_mul_apply]
    simp only [ih,sum_add_distrib]
    rw [neighbor_sum G f conn reg girth v a far rad flip u,
        neighbor_sum G g conn reg girth a v far' rad' flip' u]
    change _ = step q k f g (G.dist u v) + step q k g f (G.dist u a)
    unfold step; abel

/-- One diagonal entry of the walk matrix at time `t`. -/
public def moment (R : Type*) [Ring R] (q k t : ℕ) : R :=
  (walks R q k t 0).1 + (walks R q k t (k+2)).2

/-- Frobenius tests arbitrary even girths, degrees and walk lengths. -/
public theorem trace_test (hq : 3 ≤ q) (hk : 2 ≤ k) (reg : ∀ i, G.degree i = q+1)
    (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞)) (ord : n = 2*(1+q*∑ j ∈ range k, q^j)+2)
    (p t : ℕ) [Fact (Nat.Prime p)] :
    (n : ZMod p)*moment (ZMod p) q k (t*p) = (n : ZMod p)*moment (ZMod p) q k t := by
  let A := G.adjMatrix (ZMod p)
  have diag (i : ℕ) (u : Fin n) : (A^i) u u = moment (ZMod p) q k i := by
    obtain ⟨a,far,count⟩ := walk_count (R := ZMod p) G hq hk reg girth ord u
    simpa [A,moment,dist_comm (u := u) (v := a),far] using count i u
  have tr (i : ℕ) : (A^i).trace = n*moment (ZMod p) q k i := by
    simp [Matrix.trace,Matrix.diag,diag,nsmul_eq_mul]
  have h := ZMod.trace_pow_card (p := p) (A^t)
  rwa [←pow_mul,tr,tr,ZMod.pow_card] at h

/-- The recurrence tabulated once per time step. -/
private def table (R : Type*) [Ring R] (q k : ℕ) : ℕ → List (R × R)
  | 0 => (List.range (k+3)).map fun j => (if j=0 then 1 else 0,0)
  | t+1 =>
    let prev := table R q k t
    let row i := prev[i]?.getD (0,0)
    let f i := (row i).1
    let g i := (row i).2
    (List.range (k+3)).map fun j => (step q k f g j, step q k g f j)

private lemma step_eq {R : Type*} [Ring R] (q k j : ℕ) (hj : j ≤ k+2)
    {f g f' g' : ℕ → R} (hf : ∀ i ≤ k+2, f i = f' i) (hg : ∀ i ≤ k+2, g i = g' i) :
    step q k f g j = step q k f' g' j := by
  simp only [step,radialStep]
  split_ifs <;> simp (disch := omega) only [hf,hg]

private lemma table_correct {R : Type*} [Ring R] (q k t j : ℕ) (hj : j ≤ k+2) :
    (table R q k t)[j]?.getD (0,0) = walks R q k t j := by
  induction t generalizing j with
  | zero => simp [table,walks,show j < k+3 by omega]
  | succ t ih =>
    simp only [table,List.getElem?_map,List.getElem?_range,show j < k+3 by omega,
      Option.map_some,Option.getD_some,walks]
    exact Prod.ext (step_eq q k j hj (fun i hi => congrArg Prod.fst (ih i hi))
      (fun i hi => congrArg Prod.snd (ih i hi))) (step_eq q k j hj
        (fun i hi => congrArg Prod.snd (ih i hi)) (fun i hi => congrArg Prod.fst (ih i hi)))

private def tabMoment (R : Type*) [Ring R] (q k t : ℕ) : R :=
  let row := table R q k t
  (row[0]?.getD (0,0)).1 + (row[k+2]?.getD (0,0)).2

private lemma moment_eq {R : Type*} [Ring R] (q k t : ℕ) :
    moment R q k t = tabMoment R q k t := by
  simp [moment,tabMoment,table_correct]

/-- At girth fourteen and degree five the excess-two trace at length 22
contradicts the trace at length two modulo eleven. -/
public theorem lower_five_fourteen : Cage.LowerBound 5 14 10926 := by
  apply CageMooreDiameter.round_odd (by decide : Odd 5) (by decide : Odd 10925)
  intro n hn G spec
  classical
  by_cases lo : n < 10922
  · exact MooreBound.lower_5_14 n lo G spec
  by_cases z : n = 10922
  · exact CageRegularHeptagon.no_moore (d := 5) (by decide) (z.trans (by decide)) G spec
  by_cases one : n = 10923
  · exact CageEvenExcess.no_excess_one (d := 5) (r := 7) (by decide) (by decide) (one.trans (by decide)) G spec
  have nval : n = 10924 := by omega
  have reg (i : Fin n) : G.degree i = 5 := by
    rw [←spec.1 i,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have check := trace_test G (q := 4) (k := 6) (by decide) (by decide) reg spec.2 (nval.trans (by decide)) 11 2
  rw [nval,moment_eq,moment_eq] at check
  exact (by decide +kernel : ¬ _) check

end LeapsInBounds.Proofs.CageExcessTwoWalks
