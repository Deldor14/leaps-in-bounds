module

public import LeapsInBounds.Proofs.CageAntipodalTrace
import all LeapsInBounds.Proofs.CageAntipodalTrace
import all LeapsInBounds.Proofs.CageExcessTwoWalks
import Mathlib.Tactic

/-!
# Counting cycles formed by shortest antipodal paths

An antipodal geodesic extends by its image under the involution to a
simple cycle of twice its length. Every such cycle is counted once per
starting vertex in each direction.
-/

namespace LeapsInBounds.Proofs.CageAntipodalCycles

open Finset SimpleGraph Matrix

private abbrev Word {V : Type*} (G : SimpleGraph V) (s : V → V) (L : ℕ) :=
  {f : ZMod (2*L) → V // (∀ i, G.Adj (f i) (f (i+1))) ∧
    ∀ i, f (i+L) = s (f i)}

private def segment {V : Type*} (G : SimpleGraph V) {N : ℕ} (f : ZMod N → V)
    (edges : ∀ i, G.Adj (f i) (f (i+1))) (i : ZMod N) :
    (t : ℕ) → G.Walk (f i) (f (i+t))
  | 0 => Walk.nil.copy rfl (by simp)
  | t+1 => ((segment G f edges i t).concat (edges (i+t))).copy rfl (by push_cast; abel_nf)

private lemma segment_length {V : Type*} (G : SimpleGraph V) {N : ℕ} (f : ZMod N → V)
    (edges : ∀ i, G.Adj (f i) (f (i+1))) (i : ZMod N) (t : ℕ) :
    (segment G f edges i t).length=t := by
  induction t with
  | zero => simp [segment]
  | succ t ih => simp [segment,ih]

private lemma segment_get {V : Type*} (G : SimpleGraph V) {N : ℕ} (f : ZMod N → V)
    (edges : ∀ i, G.Adj (f i) (f (i+1))) (i : ZMod N) {t j : ℕ} (hj : j≤t) :
    (segment G f edges i t).getVert j = f (i+j) := by
  induction t with
  | zero =>
    obtain rfl : j=0 := by omega
    simp [segment]
  | succ t ih =>
    by_cases h : j≤t
    · simp [segment,Walk.concat_eq_append,Walk.getVert_append',segment_length,h,ih h]
    · obtain rfl : j=t+1 := by omega
      exact Walk.getVert_of_length_le _ (by rw [segment_length])

private lemma word_injective {V : Type*} (G : SimpleGraph V) {s : V → V} {L : ℕ}
    [NeZero L] (inv : Function.Involutive s) (dist : ∀ v, G.dist v (s v)=L)
    (w : Word G s L) : Function.Injective w.val := by
  intro i j eq
  let h := (j-i).val
  have bound : h < 2*L := ZMod.val_lt _
  have jval : j = i+(h : ZMod (2*L)) := by simp [h]
  have span (a : ZMod (2*L)) (t : ℕ) : G.dist (w.val a) (w.val (a+t)) ≤ t := by
    simpa [segment_length] using SimpleGraph.dist_le (segment G w.val w.property.1 a t)
  by_cases small : h ≤ L
  · have close := span j (L-h)
    have dest : j+((L-h : ℕ) : ZMod (2*L))=i+L := by
      rw [jval,Nat.cast_sub small]; abel
    rw [dest,w.property.2,←eq,dist] at close
    have hz : h=0 := by omega
    simpa [hz] using jval.symm
  · have le : L ≤ h := by omega
    have close := span i (h-L)
    have dest : i+((h-L : ℕ) : ZMod (2*L))+L=j := by
      rw [Nat.cast_sub le,jval]; abel
    have flip := w.property.2 (i+((h-L : ℕ) : ZMod (2*L)))
    rw [dest,←eq] at flip
    have opp := congrArg s flip
    rw [inv] at opp
    rw [←opp,dist] at close
    omega

private def sign {M : ℕ} (b : Bool) (x : ZMod M) := if b then -x else x

private def move {V : Type*} {G : SimpleGraph V} {s : V → V} {L : ℕ}
    (w : Word G s L) (b : Bool) (a : ZMod (2*L)) : Word G s L := by
  refine ⟨fun i => w.val (a+sign b i),?_,?_⟩
  · intro i
    cases b with
    | false => simpa [sign,add_assoc] using w.property.1 (a+i)
    | true =>
      have e := (w.property.1 (a+ -(i+1))).symm
      rw [show a+ -(i+1)+1 = a+ -i by abel] at e
      exact e
  · intro i
    have half : -(L : ZMod (2*L)) = L := by
      apply neg_eq_iff_add_eq_zero.mpr
      simpa [two_mul] using ZMod.natCast_self (2*L)
    cases b with
    | false => simpa [sign,add_assoc] using w.property.2 (a+i)
    | true => simpa [sign,half,add_assoc,add_comm,add_left_comm] using w.property.2 (a+ -i)

private lemma move_move {V : Type*} {G : SimpleGraph V} {s : V → V} {L : ℕ}
    (w : Word G s L) (b c : Bool) (a d : ZMod (2*L)) :
    move (move w b a) c d = move w (xor b c) (a+sign b d) := by
  apply Subtype.ext; funext i
  change w.val (a+sign b (d+sign c i)) = w.val (a+sign b d+sign (xor b c) i)
  apply congrArg w.val; cases b <;> cases c <;> simp [sign] <;> abel

private lemma word_dvd {V : Type*} [Fintype V] (G : SimpleGraph V) {s : V → V} {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (inv : Function.Involutive s) (dist : ∀ v, G.dist v (s v)=L) :
    4*L ∣ Nat.card (Word G s L) := by
  classical
  let W := Word G s L
  let : Fintype W := Fintype.ofFinite _
  let orb (w : W) := univ.image (fun e : Bool × ZMod (2*L) => move w e.1 e.2)
  have size (w : W) : #(orb w) = 4*L := by
    have inject : Function.Injective (fun e : Bool × ZMod (2*L) => move w e.1 e.2) := by
      rintro ⟨b,a⟩ ⟨c,d⟩ eq
      have atIndex (i : ZMod (2*L)) : a+sign b i = d+sign c i :=
        word_injective G inv dist w (congrArg (fun z : W => z.val i) eq)
      have same : a=d := by simpa [sign] using atIndex 0
      subst d
      have h := add_left_cancel (atIndex 1)
      have ne : (-1 : ZMod (2*L)) ≠ 1 := by
        intro e
        have two : ((2 : ℕ) : ZMod (2*L))=0 := by
          simpa [one_add_one_eq_two] using neg_eq_iff_add_eq_zero.mp e
        have le := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff ..).mp two)
        omega
      cases b <;> cases c <;> first | rfl | exact False.elim (ne h) | exact False.elim (ne h.symm)
    rw [Finset.card_image_of_injective _ inject]
    simp [Fintype.card_prod,ZMod.card]; omega
  have self (w : W) : w ∈ orb w := by
    apply mem_image.mpr
    refine ⟨(false,0),mem_univ _,?_⟩
    apply Subtype.ext; funext i; simp [move,sign]
  have sub {u w : W} (h : u ∈ orb w) : orb u ⊆ orb w := by
    obtain ⟨⟨b,a⟩,_,rfl⟩ := mem_image.mp h
    intro x hx
    obtain ⟨⟨c,d⟩,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(xor b c,a+sign b d),mem_univ _,(move_move w b c a d).symm⟩
  change 4*L ∣ Nat.card W
  rw [Nat.card_eq_fintype_card]
  change 4*L ∣ #(univ : Finset W)
  rw [card_eq_sum_card_image orb]
  apply Finset.dvd_sum
  intro o ho
  obtain ⟨w,_,rfl⟩ := mem_image.mp ho
  have eq : univ.filter (fun u => orb u = orb w) = orb w := by
    ext u; simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun e => e ▸ self u,fun h => eq_of_subset_of_card_le (sub h) (by rw [size,size])⟩
  rw [eq,size]

private lemma halves {L : ℕ} [NeZero L] (i : ZMod (2*L)) :
    ∃ t : ℕ, t<L ∧ (i=t ∨ i=(t : ZMod (2*L))+L) := by
  have bound := ZMod.val_lt i
  by_cases h : i.val<L
  · exact ⟨i.val,h,Or.inl (by simp)⟩
  · refine ⟨i.val-L,by omega,Or.inr ?_⟩
    rw [←Nat.cast_add,Nat.sub_add_cancel (by omega)]; simp

private def doubled {V : Type*} {G : SimpleGraph V} {s : V → V} {x : V} {L : ℕ}
    (p : G.Walk x (s x)) (i : ZMod (2*L)) : V :=
  if i.val<L then p.getVert i.val else s (p.getVert (i.val-L))

private lemma first_half {V : Type*} {G : SimpleGraph V} {s : V → V} {x : V} {L : ℕ} [NeZero L]
    (p : G.Walk x (s x)) {j : ℕ} (hj : j<L) :
    doubled (L := L) p (j : ZMod (2*L)) = p.getVert j := by
  simp [doubled,ZMod.val_natCast_of_lt (by omega : j<2*L),hj]

private lemma second_half {V : Type*} {G : SimpleGraph V} {s : V → V} {x : V} {L : ℕ} [NeZero L]
    (p : G.Walk x (s x)) {j : ℕ} (hj : j<L) :
    doubled (L := L) p ((j : ZMod (2*L))+L) = s (p.getVert j) := by
  rw [←Nat.cast_add]
  simp only [doubled,ZMod.val_natCast_of_lt (by omega : j+L<2*L),
    show ¬j+L<L by omega,ite_false,Nat.add_sub_cancel]

private lemma doubled_twist {V : Type*} {G : SimpleGraph V} {s : V → V} {x : V} {L : ℕ}
    [NeZero L] (inv : Function.Involutive s) (p : G.Walk x (s x)) (i : ZMod (2*L)) :
    doubled (L := L) p (i+L) = s (doubled (L := L) p i) := by
  obtain ⟨j,hj,rfl | rfl⟩ := halves i
  · rw [second_half p hj,first_half p hj]
  · have zero : (L : ZMod (2*L))+L=0 := by simpa [two_mul] using ZMod.natCast_self (2*L)
    rw [add_assoc,zero,add_zero,first_half p hj,second_half p hj,inv]

private lemma through_end {V : Type*} {G : SimpleGraph V} {s : V → V} {x : V} {L : ℕ}
    [NeZero L] (p : G.Walk x (s x)) (hp : p.length=L) {j : ℕ} (hj : j≤L) :
    doubled (L := L) p (j : ZMod (2*L)) = p.getVert j := by
  rcases hj.lt_or_eq with h | eq
  · exact first_half p h
  · subst j
    have endval := second_half p (show 0<L from Nat.pos_of_ne_zero (NeZero.ne L))
    simpa [Walk.getVert_of_length_le p hp.le] using endval

private def encode {V : Type*} {G : SimpleGraph V} {s : V → V} {x : V} {L : ℕ} [NeZero L]
    (inv : Function.Involutive s) (adj : ∀ i j,G.Adj i j → G.Adj (s i) (s j))
    (p : G.Walk x (s x)) (hp : p.length=L) : Word G s L := by
  refine ⟨doubled (L := L) p,?_,doubled_twist inv p⟩
  have edge (t : ℕ) (ht : t<L) : G.Adj (doubled (L := L) p (t : ZMod (2*L))) (doubled (L := L) p (t+1 : ℕ)) := by
    rw [first_half p ht,through_end p hp (by omega)]
    exact p.adj_getVert_succ (hp ▸ ht)
  intro i
  obtain ⟨t,ht,rfl | rfl⟩ := halves i
  · simpa using edge t ht
  · rw [show (t : ZMod (2*L))+L+1 = ((t+1 : ℕ) : ZMod (2*L))+L by push_cast; abel,
      doubled_twist inv p,doubled_twist inv p]
    exact adj _ _ (edge t ht)

private lemma card_routes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : V → V} {L : ℕ} [NeZero L] (inv : Function.Involutive s)
    (adj : ∀ i j,G.Adj i j → G.Adj (s i) (s j)) :
    Nat.card (Word G s L) = ∑ x, Fintype.card {p : G.Walk x (s x) // p.length=L} := by
  classical
  let Paths := Σ x, {p : G.Walk x (s x) // p.length=L}
  let toWord (z : Paths) := encode inv adj z.2.val z.2.property
  have first (z : Paths) {j : ℕ} (hj : j≤L) : (toWord z).val (j : ZMod (2*L)) = z.2.val.getVert j :=
    through_end z.2.val z.2.property hj
  have inj : Function.Injective toWord := by
    rintro ⟨x,⟨p,hp⟩⟩ ⟨y,⟨r,hr⟩⟩ eq
    have same (j : ℕ) (hj : j≤L) : p.getVert j = r.getVert j := by
      exact (first ⟨x,⟨p,hp⟩⟩ hj).symm.trans
        ((congrArg (fun w : Word G s L => w.val (j : ZMod (2*L))) eq).trans (first ⟨y,⟨r,hr⟩⟩ hj))
    obtain rfl : x=y := by simpa using same 0 (Nat.zero_le _)
    obtain rfl : p=r := Walk.ext_getVert_le_length (hp.trans hr.symm) fun j hj => same j (by omega)
    rfl
  have sur : Function.Surjective toWord := by
    intro w
    let x := w.val 0
    have last : w.val (0+(L : ZMod (2*L)))=s x := w.property.2 0
    let p : G.Walk x (s x) := (segment G w.val w.property.1 0 L).copy rfl last
    have hp : p.length=L := by simp [p,segment_length]
    let z : Paths := ⟨x,⟨p,hp⟩⟩
    refine ⟨z,Subtype.ext (funext fun i => ?_)⟩
    have agree (j : ℕ) (hj : j<L) : (toWord z).val (j : ZMod (2*L)) = w.val j := by
      rw [first z hj.le]
      simpa [p,z,Walk.getVert_copy] using segment_get G w.val w.property.1 0 hj.le
    obtain ⟨j,hj,rfl | rfl⟩ := halves i
    · exact agree j hj
    · rw [(toWord z).property.2,w.property.2,agree j hj]
  rw [←Nat.card_congr (Equiv.ofBijective toWord ⟨inj,sur⟩)]
  change Nat.card (Σ x, {p : G.Walk x (s x) // p.length=L}) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]

/-- For any finite graph with an isometric involution moving every
vertex by the same distance at least two, count its shortest paths
from each vertex to its image. This count is a multiple of four times
that distance. -/
public theorem antipodal_geodesics_dvd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s : V → V} {L : ℕ} (hL : 2≤L)
    (inv : Function.Involutive s) (adj : ∀ i j,G.Adj i j → G.Adj (s i) (s j))
    (dist : ∀ v, G.dist v (s v)=L) :
    4*L ∣ ∑ x, Fintype.card {p : G.Walk x (s x) // p.length=L} := by
  let : NeZero L := ⟨by omega⟩
  simpa only [card_routes G inv adj] using word_dvd G hL inv dist

private lemma shortest_count (q k : ℕ) :
    CageAntipodalTrace.oppositeMoment ℤ q k (k+2) = (q : ℤ)*(q+1) := by
  obtain ⟨g,f⟩ := CageAntipodalTrace.first_wave q k k le_rfl
  have boundary : (CageExcessTwoWalks.walks ℤ q k (k+1) (k+1)).1 = q+1 := by
    simp [CageExcessTwoWalks.walks,CageExcessTwoWalks.step,CageExcessTwoWalks.radialStep,
      f k le_rfl,g]
  have last : (CageExcessTwoWalks.walks ℤ q k (k+2) (k+2)).1 =
      ((q : ℤ)+1)*((q : ℤ)+1) := by
    change CageExcessTwoWalks.step q k (fun j => (CageExcessTwoWalks.walks ℤ q k (k+1) j).1)
      (fun j => (CageExcessTwoWalks.walks ℤ q k (k+1) j).2) (k+2) = _
    simp [CageExcessTwoWalks.step,CageExcessTwoWalks.radialStep,boundary]
  have first : (CageExcessTwoWalks.walks ℤ q k (k+2) 0).2 = -((q : ℤ)+1) := by
    change CageExcessTwoWalks.step q k (fun j => (CageExcessTwoWalks.walks ℤ q k (k+1) j).2)
      (fun j => (CageExcessTwoWalks.walks ℤ q k (k+1) j).1) 0 = _
    simp [CageExcessTwoWalks.step,CageExcessTwoWalks.radialStep,CageAntipodalTrace.first_correction]
  rw [CageAntipodalTrace.oppositeMoment,last,first]; ring

/-- Each unoriented doubled geodesic accounts for four times the
antipodal distance among the rooted, directed shortest paths. -/
public theorem divides {n q k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hq : 3≤q) (hk : 2≤k) (reg : ∀ i, G.degree i=q+1)
    (girth : G.egirth=2*((k+1 : ℕ) : ℕ∞)) (ord : n=2*(1+q*∑ j ∈ range k,q^j)+2) :
    4*(k+2) ∣ n*q*(q+1) := by
  classical
  obtain ⟨s,inv,unique,adj⟩ := CageAntipodalTrace.antipodes G hq hk reg girth ord
  have far (i : Fin n) : G.dist i (s i)=k+2 := (unique i (s i)).mpr (inv i).symm
  have preserve (i j : Fin n) (e : G.Adj i j) : G.Adj (s i) (s j) :=
    (adj i (s j)).mpr ((inv j).symm ▸ e)
  have div := antipodal_geodesics_dvd G (L := k+2) (by omega) inv preserve far
  have count (i : Fin n) :
      Fintype.card {p : G.Walk i (s i) // p.length=k+2} = q*(q+1) := by
    obtain ⟨a,dist,walk⟩ := CageExcessTwoWalks.walk_count (R := ℤ) G hq hk reg girth ord (s i)
    have eq : a=i := ((unique a (s i)).mp dist).trans (inv i)
    subst a
    have h := walk (k+2) i
    rw [adjMatrix_pow_apply_eq_card_walk] at h
    have result := shortest_count q k
    simp only [CageAntipodalTrace.oppositeMoment] at result
    rw [far,dist_self,result] at h
    exact_mod_cast h
  simpa [count,nsmul_eq_mul,Nat.mul_assoc] using div

/-- Biggs and Ito's lower bound for the four-regular girth-fourteen cage. -/
public theorem lower_four_fourteen : Cage.LowerBound 4 14 2189 := by
  intro n hn G spec
  classical
  by_cases lo : n < 2186
  · exact MooreBound.lower_4_14 n lo G spec
  by_cases z : n=2186
  · exact CageRegularHeptagon.no_moore (d := 4) (by decide) (z.trans (by decide)) G spec
  by_cases one : n=2187
  · exact CageEvenExcess.no_excess_one (d := 4) (r := 7) (by decide) (by decide) (one.trans (by decide)) G spec
  have val : n=2188 := by omega
  have reg (i : Fin n) : G.degree i=4 := by
    rw [←spec.1 i,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  have impossible := divides G (q := 3) (k := 6) (by decide) (by decide) reg spec.2 (val.trans (by decide))
  rw [val] at impossible
  exact (by decide : ¬ 4*(6+2) ∣ 2188*3*(3+1)) impossible

end LeapsInBounds.Proofs.CageAntipodalCycles
