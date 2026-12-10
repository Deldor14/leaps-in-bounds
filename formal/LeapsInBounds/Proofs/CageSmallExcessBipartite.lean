module

public import LeapsInBounds.Proofs.CageExcessTwoSpectrum
import all LeapsInBounds.Proofs.CageEvenExcess
import all LeapsInBounds.Proofs.CageEvenLayers
import all LeapsInBounds.Proofs.DegreeDiameterMooreGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic

/-!
# Small excess in even girth

If the excess is at most the degree minus two, distance from a fixed
vertex changes parity across every edge. This gives the bipartiteness
and order-parity consequences of Theorem A of Biggs and Ito (1980).
-/

namespace LeapsInBounds.Proofs.CageSmallExcessBipartite

open Finset SimpleGraph DegreeDiameterDamerell CageEvenExcess
open MooreBound (starts)

variable {n q k e : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
private lemma short_flip (conn : G.Connected) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    {u v x : Fin n} (uv : G.Adj u v) (du : G.dist u x ≤ k) : G.dist u x ≠ G.dist v x := by
  intro eq
  by_cases ux : u = x
  · subst u; simp [dist_eq_one_iff_adj.mpr uv.symm] at eq
  have pos : 0 < G.dist u x := by by_contra! h; exact ux (conn.dist_eq_zero_iff.mp (by omega))
  obtain ⟨j,dj⟩ : ∃ j, G.dist u x = j+1 := ⟨G.dist u x-1,by omega⟩
  obtain ⟨a,ha,da,rest⟩ := branches G conn girth dj (by omega)
  by_cases va : v = a
  · subst v; omega
  · have := rest _ uv va; omega

private lemma outside_edge {u v : Fin n} (uv : G.Adj u v) (reg : ∀ i, G.degree i = q+1)
    (hk : 2 ≤ k) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    (ord : n = 2*(1+q*∑ j ∈ range k, q^j)+e) :
    #(outside (k := k) G u ∩ outside (k := k) G v) ≤ e := by
  classical
  let S := starts G u {v} k ∪ starts G v {u} k
  have size := CageEvenLayers.edge_tree_lower reg (show 2 ≤ k+1 by omega) girth uv
  simp only [Nat.add_sub_cancel] at size
  have sub : outside (k := k) G u ∩ outside (k := k) G v ⊆ Sᶜ := by
    intro w hw
    obtain ⟨hu,hv⟩ := mem_inter.mp hw
    have du := (mem_filter.mp hu).2
    have dv := (mem_filter.mp hv).2
    apply mem_compl.mpr; intro h
    rcases mem_union.mp h with l | r
    · obtain ⟨p,-,-,le⟩ := CageEvenLayers.side_path l; have := dist_le p; omega
    · obtain ⟨p,-,-,le⟩ := CageEvenLayers.side_path r; have := dist_le p; omega
  have cs := card_le_card sub
  have co := card_add_card_compl S
  change _ ≤ #S at size
  simp only [Fintype.card_fin] at co
  omega

private lemma nb_filter (v : Fin n) (S : Finset (Fin n)) :
    nb G v S = #(S.filter (G.Adj v)) := by simp [nb,A,adjMatrix_apply,sum_boole]

private lemma lower_overlap (conn : G.Connected) (reg : ∀ i, G.degree i = q+1)
    (hk : 2 ≤ k) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    {u v x a : Fin n} (uv : G.Adj u v) (xa : G.Adj x a)
    (xu : G.dist x u = k+1) (au : G.dist a u = k+1) (av : G.dist a v = k) :
    nb G x (outside (k := k) G u)ᶜ ≤
      nb G a (outside (k := k) G u ∩ outside (k := k) G v) := by
  have ends := endpoint_degrees G conn reg hk girth u x a (by omega) (by omega) xa
  have part := partition G x (outside (k := k) G u)
  rw [reg] at part
  suffices eq : nb G a (outside (k := k) G u) =
      nb G a (outside (k := k) G u ∩ outside (k := k) G v) by
    change q+1 ≤ nb G x _ + nb G a _ at ends; omega
  rw [nb_filter,nb_filter]
  congr 1; ext w
  simp only [mem_filter,mem_inter]
  constructor
  · rintro ⟨hu,aw⟩
    refine ⟨⟨hu,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,aw⟩
    have wu := (mem_filter.mp hu).2
    have tri := conn.dist_triangle (u := w) (v := v) (w := u)
    rw [dist_eq_one_iff_adj.mpr uv.symm] at tri
    have ne := short_flip G conn girth aw (show G.dist a v ≤ k by omega)
    omega
  · exact fun h => ⟨h.1.1,h.2⟩

private lemma three_count (conn : G.Connected) (hk : 2 ≤ k)
    (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞)) (X : Finset (Fin n)) {x a b : Fin n}
    (hx : x ∈ X) (xa : G.Adj x a) (xb : G.Adj x b) (ab : a ≠ b) :
    nb G x X+nb G a X+nb G b X ≤ #X+1 := by
  classical
  have wedge (w : Fin n) (wx : w ≠ x) (aw : G.Adj a w) (bw : G.Adj b w) : False := by
    have path : (Walk.cons xa.symm (Walk.cons xb Walk.nil)).IsPath := by simp [ab,xa.ne.symm,xb.ne]
    have dist := CageEvenLayers.geodesic _ path girth (by simp; omega)
    have two : G.dist a b = 2 := by simpa using dist
    have card := CageEvenLayers.unique_down conn (k := k+1) girth (j := 1) two (by omega)
    have xmem : x ∈ nbrIn (G := G) a b 1 := mem_nbrIn.mpr ⟨xa.symm,dist_eq_one_iff_adj.mpr xb⟩
    have wmem : w ∈ nbrIn (G := G) a b 1 := mem_nbrIn.mpr ⟨aw,dist_eq_one_iff_adj.mpr bw.symm⟩
    exact wx ((card_le_one.mp card.le) w wmem x xmem)
  have no_tri {a w : Fin n} (xa : G.Adj x a) (xw : G.Adj x w) (aw : G.Adj a w) : False := by
    have ne := short_flip G conn girth aw (x := x) (by rw [dist_eq_one_iff_adj.mpr xa.symm]; omega)
    exact ne ((dist_eq_one_iff_adj.mpr xa.symm).trans (dist_eq_one_iff_adj.mpr xw.symm).symm)
  have term (w : Fin n) : A G x w + A G a w + A G b w ≤ 1 + (if w=x then 1 else 0) := by
    by_cases wx : w = x
    · subst w; simp [A,adjMatrix_apply,xa.symm,xb.symm]
    · simp only [A,adjMatrix_apply,ite_eq_right wx,add_zero]
      split_ifs <;> first | decide | omega | exact False.elim (by first | apply wedge _ wx <;> assumption | apply no_tri xa <;> assumption | apply no_tri xb <;> assumption)
  have bound := sum_le_sum (s := X) (fun w _ => term w)
  simpa [nb,sum_add_distrib,hx] using bound

private lemma cover_degree (x : Fin n) (S T : Finset (Fin n)) :
    G.degree x ≤ nb G x (S ∩ T)+nb G x Sᶜ+nb G x Tᶜ := by
  have eq := partition G x S
  have split : nb G x (S ∩ T) + nb G x (S \ (S ∩ T)) = nb G x S := by
    simpa [add_comm,nb] using (sum_sdiff (inter_subset_left (s₂ := T)) (f := A G x))
  have sub : S \ (S ∩ T) ⊆ Tᶜ := by intro w; simp
  have le : nb G x (S \ (S ∩ T)) ≤ nb G x Tᶜ :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  omega

private lemma flip (conn : G.Connected) (reg : ∀ i, G.degree i = q+1)
    (hk : 2 ≤ k) (girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞))
    (ord : n = 2*(1+q*∑ j ∈ range k, q^j)+e) (small : e+2 ≤ q+1)
    {u v : Fin n} (uv : G.Adj u v) (x : Fin n) : G.dist u x ≠ G.dist v x := by
  classical
  intro eq
  let U := outside (k := k) G u
  let V := outside (k := k) G v
  let X := U ∩ V
  have cap : #X ≤ e := outside_edge G uv reg hk girth ord
  have uv' : G.dist x u = G.dist x v := dist_comm.trans (eq.trans dist_comm)
  have lo : k < G.dist x u := by
    by_contra! h
    exact short_flip G conn girth uv (dist_comm ▸ h) eq
  have hi : G.dist x u ≤ k+1 := by
    by_contra! h
    have sub : G.neighborFinset x ⊆ X := by
      intro w hw
      have xw := (G.mem_neighborFinset x w).mp hw
      have tu := conn.dist_triangle (u := x) (v := w) (w := u)
      have tv := conn.dist_triangle (u := x) (v := w) (w := v)
      rw [dist_eq_one_iff_adj.mpr xw] at tu tv
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    have bound := card_le_card sub
    rw [card_neighborFinset_eq_degree,reg] at bound
    omega
  have xu : G.dist x u = k+1 := by omega
  have xv : G.dist x v = k+1 := uv' ▸ xu
  obtain ⟨a,xa,au⟩ := exists_down conn xu
  obtain ⟨b,xb,bv⟩ := exists_down conn xv
  have liftSide {a u v : Fin n} (uv : G.Adj u v) (xa : G.Adj x a)
      (au : G.dist a u = k) (xv : G.dist x v = k+1) : G.dist a v = k+1 := by
    have ne := short_flip G conn girth uv (x := a) (by rw [dist_comm,au])
    have axv := conn.dist_triangle (u := x) (v := a) (w := v)
    have auv := conn.dist_triangle (u := a) (v := u) (w := v)
    rw [dist_eq_one_iff_adj.mpr xa] at axv
    rw [dist_eq_one_iff_adj.mpr uv] at auv
    rw [dist_comm (u := u) (v := a),dist_comm (u := v) (v := a)] at ne
    omega
  have av := liftSide uv xa au xv
  have bu := liftSide uv.symm xb bv xu
  have ab : a ≠ b := by rintro rfl; omega
  have hx : x ∈ X := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  have ax : nb G x Vᶜ ≤ nb G a X := by
    simpa [X,U,V,inter_comm] using lower_overlap G conn reg hk girth uv.symm xa xv av au
  have bx : nb G x Uᶜ ≤ nb G b X := lower_overlap G conn reg hk girth uv xb xu bu bv
  have sum := three_count G conn hk girth X hx xa xb ab
  have cover := cover_degree G x U V
  change G.degree x ≤ nb G x X + _ + _ at cover
  rw [reg] at cover
  omega

/-- The bipartiteness and even order conclusions of the small-excess theorem of
Biggs and Ito, for all regular degrees and even girths at least six. -/
public theorem bipartite_and_even {n d r e : ℕ} (hr : 3 ≤ r) (small : e+2 ≤ d)
    (ord : n = 2*(1+(d-1)*∑ j ∈ range (r-1), (d-1)^j)+e)
    (G : SimpleGraph (Fin n)) (regular : Cage.IsRegularOfGirth G d (2*r)) :
    G.IsBipartite ∧ Even n := by
  classical
  obtain ⟨q,rfl⟩ : ∃ q, d = q+1 := ⟨d-1,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, r = k+1 := ⟨r-1,by omega⟩
  simp only [Nat.add_sub_cancel] at ord
  have reg (i : Fin n) : G.degree i = q+1 := by
    rw [←regular.1 i,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  have girth : G.egirth = 2*((k+1 : ℕ) : ℕ∞) := by exact_mod_cast regular.2
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have large : 1+q ≤ ∑ j ∈ range k, q^j := by
    have sub : range 2 ⊆ range k := range_mono (by omega)
    have bigger := sum_le_sum_of_subset_of_nonneg (f := fun j => q^j) sub fun _ _ _ => Nat.zero_le _
    simpa [sum_range_succ] using bigger
  have conn := CageEvenExcess.connected G (d := q) (k := k) (by omega) reg girth (by
    rw [ord,add_mul,one_mul]; omega)
  let x : Fin n := ⟨0,hn⟩
  let S := univ.filter fun u => G.dist u x % 2 = 0
  have part : G.IsBipartiteWith (S : Set (Fin n)) (↑(Sᶜ) : Set (Fin n)) := by
    constructor
    · rw [coe_compl]; exact disjoint_compl_right
    · intro u v uv
      have ne := flip G conn reg (by omega) girth ord small uv x
      have step := nbr_dist u x v uv
      simp only [mem_coe,mem_compl, S,mem_filter,mem_univ,true_and]
      rcases step with h | h | h <;> omega
  have balanced := G.isBipartiteWith_sum_degrees_eq (s := S) (t := Sᶜ) part
  simp only [reg,sum_const,nsmul_eq_mul] at balanced
  have eq : #S = #(Sᶜ) := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q+1) balanced
  have cards := card_add_card_compl S
  simp only [Fintype.card_fin] at cards
  exact ⟨part.isBipartite,⟨#S,by omega⟩⟩

/-- At girth ten the Moore bound improves by four in every degree at least five. -/
public theorem lower_ten {q : ℕ} (hq : 4 ≤ q) :
    Cage.LowerBound (q+1) 10 (2*(1+q*∑ j ∈ range 4, q^j)+4) := by
  intro n hn G spec
  let m := 2*(1+q*∑ j ∈ range 4, q^j)
  change n < m+4 at hn
  by_cases lo : n < m+3
  · have bound := CageEvenTwoTrace.lower_of_excess_two (q := q) (by omega)
      (CageExcessTwoSpectrum.no_excess_two (by omega))
    exact bound n lo G spec
  have ord : n = m+3 := by omega
  have even := (bipartite_and_even (r := 5) (d := q+1) (e := 3) (by decide)
    (by omega) (by simpa [m] using ord) G spec).2
  obtain ⟨t,ht⟩ := even
  dsimp [m] at ord
  omega

/-- The order of a six-regular graph of girth ten is at least 1566. -/
public theorem lower_six_ten : Cage.LowerBound 6 10 1566 := lower_ten (q := 5) (by decide)

end LeapsInBounds.Proofs.CageSmallExcessBipartite
