module

public import LeapsInBounds.Proofs.MooreBound
import all LeapsInBounds.Proofs.MooreBound
public import LeapsInBounds.Proofs.DegreeDiameterMooreGraph
import Mathlib.Tactic

/-! Distance layers in a regular graph attaining the even-girth Moore bound. -/

public section
namespace LeapsInBounds.Proofs.CageEvenLayers

open SimpleGraph Finset
open MooreBound (starts paths card_starts sum_card_paths mem_paths eq_of_isPath)
open DegreeDiameterDamerell (nbrIn mem_nbrIn exists_down)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k : ℕ}

private lemma side_path {x u v : V} {h : ℕ} (hm : x ∈ starts G u {v} h) :
    ∃ p : G.Walk x u, p.IsPath ∧ v ∉ p.support ∧ p.length ≤ h := by
  simp only [starts, mem_image, mem_biUnion, mem_range, mem_paths] at hm
  obtain ⟨⟨w, p⟩, ⟨i, hi, hl, hp, hv⟩, rfl⟩ := hm
  exact ⟨p, hp, hv v (by simp), by dsimp at hl; omega⟩

/-- The two trees rooted at the ends of an edge contain at least the Moore order. -/
theorem edge_tree_lower (reg : ∀ w, G.degree w = d) (hk : 2 ≤ k)
    (hg : G.egirth = 2 * (k : ℕ∞)) {u v : V} (uv : G.Adj u v) :
    2 * (1 + (d - 1) * ∑ j ∈ range (k - 1), (d - 1) ^ j) ≤
      #(starts G u {v} (k-1) ∪ starts G v {u} (k-1)) := by
  have hg1 : (((k - 1) + 1 : ℕ) : ℕ∞) < G.egirth := by rw [hg]; norm_cast; omega
  have hg2 : ((2 * (k - 1) : ℕ) : ℕ∞) < G.egirth := by rw [hg]; norm_cast; omega
  have hu := sum_card_paths reg (v := u) (F := {v}) (by simpa using uv.symm)
    (by simpa using uv.ne) hg1
  have hv := sum_card_paths reg (v := v) (F := {u}) (by simpa using uv)
    (by simpa using uv.ne.symm) hg1
  rw [← card_starts hg2] at hu hv
  simp only [card_singleton] at hu hv
  have dis : Disjoint (starts G u {v} (k-1)) (starts G v {u} (k-1)) := by
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    obtain ⟨p, hp, hnv, pl⟩ := side_path h₁
    obtain ⟨q, hq, hnu, ql⟩ := side_path h₂
    have eq := eq_of_isPath (n := 2*k-1) (by rw [hg]; norm_cast; omega) hp
      (hq.concat hnu uv.symm) (by simp; omega)
    exact hnv (by rw [eq]; simp)
  rw [card_union_of_disjoint dis]
  omega

/-- At equality every vertex belongs to precisely one of the two rooted
trees of depth `k-1` based at the ends of a given edge. -/
theorem edge_cover (reg : ∀ w, G.degree w = d) (hk : 2 ≤ k)
    (hg : G.egirth = 2 * (k : ℕ∞))
    (ord : Fintype.card V = 2 * (1 + (d - 1) * ∑ j ∈ range (k - 1), (d - 1) ^ j))
    {u v : V} (uv : G.Adj u v) :
    starts G u {v} (k-1) ∪ starts G v {u} (k-1) = univ := by
  apply eq_univ_of_card
  have lo := edge_tree_lower reg hk hg uv
  have hi := card_le_univ (starts G u {v} (k-1) ∪ starts G v {u} (k-1))
  omega

omit [Fintype V] [DecidableRel G.Adj] in
private lemma geodesic {x u : V} (p : G.Walk x u) (hp : p.IsPath)
    (hg : G.egirth = 2 * (k : ℕ∞)) (short : p.length ≤ k) :
    G.dist x u = p.length := by
  apply le_antisymm (dist_le p)
  by_contra! h
  obtain ⟨w, hw⟩ := p.reachable.exists_walk_length_eq_dist
  have eq := eq_of_isPath (n := 2*k-1) (by rw [hg]; norm_cast; omega) hp
    (w.isPath_of_length_eq_dist hw) (by omega)
  have := congrArg Walk.length eq
  omega

/-- Equality in the even Moore bound implies connectedness. -/
theorem connected [Nonempty V] (reg : ∀ w, G.degree w = d) (hd : 0 < d) (hk : 2 ≤ k)
    (hg : G.egirth = 2 * (k : ℕ∞))
    (ord : Fintype.card V = 2 * (1 + (d - 1) * ∑ j ∈ range (k - 1), (d - 1) ^ j)) :
    G.Connected := by
  constructor
  intro x u
  obtain ⟨v, h⟩ := card_pos.mp ((reg u).symm ▸ hd : 0 < G.degree u)
  have uv : G.Adj u v := by simpa using h
  have m := Finset.mem_univ x
  rw [← edge_cover reg hk hg ord uv, mem_union] at m
  rcases m with m | m
  · obtain ⟨p, -⟩ := side_path m; exact p.reachable
  · obtain ⟨p, -⟩ := side_path m; exact (p.concat uv.symm).reachable

/-- The distances from any vertex to the two endpoints of an edge are
consecutive, with the larger distance at most `k`. -/
theorem edge_distances (reg : ∀ w, G.degree w = d) (hk : 2 ≤ k)
    (hg : G.egirth = 2 * (k : ℕ∞))
    (ord : Fintype.card V = 2 * (1 + (d - 1) * ∑ j ∈ range (k - 1), (d - 1) ^ j))
    {u v : V} (uv : G.Adj u v) (x : V) :
    (G.dist u x + 1 = G.dist v x ∧ G.dist v x ≤ k) ∨
    (G.dist v x + 1 = G.dist u x ∧ G.dist u x ≤ k) := by
  have from_side {y z : V} (yz : G.Adj y z) (m : x ∈ starts G y {z} (k-1)) :
      G.dist y x + 1 = G.dist z x ∧ G.dist z x ≤ k := by
    obtain ⟨p, hp, avoid, pl⟩ := side_path m
    have len : (p.concat yz).length = p.length + 1 := by simp
    rw [dist_comm (u := y), dist_comm (u := z), geodesic p hp hg (by omega),
        geodesic (p.concat yz) (hp.concat avoid yz) hg (by omega), len]
    exact ⟨rfl, by omega⟩
  have m := Finset.mem_univ x
  rw [← edge_cover reg hk hg ord uv, mem_union] at m
  exact m.imp (from_side uv) (from_side uv.symm)

/-- Below the last layer, two shortest paths from the same vertex cannot
choose different first edges. -/
theorem unique_down (conn : G.Connected) (hg : G.egirth = 2 * (k : ℕ∞))
    {u x : V} {j : ℕ} (dist : G.dist u x = j + 1) (hj : j + 1 < k) :
    #(nbrIn (G := G) u x j) = 1 := by
  apply Nat.le_antisymm
  · apply card_le_one.mpr
    intro w hw z hz
    obtain ⟨uw, dw⟩ := mem_nbrIn.mp hw
    obtain ⟨uz, dz⟩ := mem_nbrIn.mp hz
    obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist w x
    obtain ⟨q, hq⟩ := conn.exists_walk_length_eq_dist z x
    have pl : (Walk.cons uw p).length = G.dist u x := by simp; omega
    have ql : (Walk.cons uz q).length = G.dist u x := by simp; omega
    have eq := eq_of_isPath (n := 2*k-1) (by rw [hg]; norm_cast; omega)
      ((Walk.cons uw p).isPath_of_length_eq_dist pl) ((Walk.cons uz q).isPath_of_length_eq_dist ql)
      (by omega)
    simpa using congrArg Walk.snd eq
  · obtain ⟨w, uw, dw⟩ := exists_down conn dist
    exact card_pos.mpr ⟨w, mem_nbrIn.mpr ⟨uw, dw⟩⟩

end LeapsInBounds.Proofs.CageEvenLayers
