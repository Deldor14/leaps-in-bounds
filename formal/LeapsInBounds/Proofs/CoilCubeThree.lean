module

public import LeapsInBounds.Proofs.SnakeVertexCount
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# An induced cycle in the three-dimensional cube has at most six edges

The registry credits Kautz (1958) with this bound, also listed in Table 1 of
Allison and Paulusma, *New Bounds for the Snake-in-the-Box Problem*.
The closed neighbourhoods of 000 and 111 cover the cube. An induced cycle
cannot contain a whole such neighbourhood: its centre would have three
neighbours on the cycle, but only two indices are consecutive to its index.
-/

namespace LeapsInBounds.Proofs.CoilCubeThree

open Finset SnakeInTheBox

private abbrev Vertex := Fin 3 → Bool

private instance (u v : Vertex) : Decidable (Adj u v) :=
  inferInstanceAs (Decidable (hammingDist u v = 1))

private def centre (b : Bool) : Vertex := fun _ => b
private def neighbours (b : Bool) : Finset Vertex := univ.filter (Adj (centre b))
private def block (b : Bool) : Finset Vertex := insert (centre b) (neighbours b)

private theorem covers : block false ∪ block true = univ := by decide +kernel
private theorem block_size (b : Bool) : (block b).card = 4 := by cases b <;> decide +kernel
private theorem degree (b : Bool) : (neighbours b).card = 3 := by cases b <;> decide +kernel

/-- A set inducing maximum degree at most two misses a vertex in each block. -/
public theorem card_le_six_of_degree_le_two (S : Finset (Fin 3 → Bool))
    (hdeg : ∀ v ∈ S, (S.filter fun w => hammingDist v w = 1).card ≤ 2) : S.card ≤ 6 := by
  have partial_block (b : Bool) : (S ∩ block b).card ≤ 3 := by
    have missing : ¬ block b ⊆ S := by
      intro full
      have hc : centre b ∈ S := full (mem_insert_self _ _)
      have sub : neighbours b ⊆ S.filter (Adj (centre b)) := by
        intro x hx
        exact mem_filter.mpr ⟨full (mem_insert_of_mem hx), (mem_filter.mp hx).2⟩
      have h := (card_le_card sub).trans (hdeg _ hc)
      rw [degree] at h
      omega
    have strict : S ∩ block b ⊂ block b := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, ?_⟩
      intro eq
      exact missing (eq ▸ (inter_subset_left : S ∩ block b ⊆ S))
    have h := card_lt_card strict
    rw [block_size] at h
    omega
  calc
    S.card = ((S ∩ block false) ∪ (S ∩ block true)).card := by
      rw [← inter_union_distrib_left, covers, inter_univ]
    _ ≤ (S ∩ block false).card + (S ∩ block true).card := card_union_le _ _
    _ ≤ 6 := Nat.add_le_add (partial_block false) (partial_block true)

private def consecutive {m : ℕ} (i j : Fin m) : Prop :=
  (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val

private instance {m : ℕ} (i j : Fin m) : Decidable (consecutive i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The counting bound leaves only these two cycle lengths to exclude. -/
private theorem two_indices {m : ℕ} (hm : m = 7 ∨ m = 8) :
    ∀ i : Fin m, (univ.filter (consecutive i)).card ≤ 2 := by
  rcases hm with rfl | rfl <;> decide +kernel

public theorem upper : CoilUpperBound 3 6 := by
  intro m c hc
  by_contra! h
  have bound := SnakeVertexCount.coil_upper_3 m c hc
  have hm : m = 7 ∨ m = 8 := by omega
  have hdeg (v : Vertex) (hv : v ∈ univ.image c) :
      ((univ.image c).filter (Adj v)).card ≤ 2 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    rw [filter_image]
    have eq : (univ.filter fun j => Adj (c i) (c j)) = univ.filter (consecutive i) :=
      filter_congr fun j _ => hc.2.2 i j
    rw [eq]
    exact card_image_le.trans (two_indices hm i)
  have size := card_le_six_of_degree_le_two (univ.image c) hdeg
  rw [card_image_of_injective _ hc.2.1, card_univ, Fintype.card_fin] at size
  omega

end LeapsInBounds.Proofs.CoilCubeThree
