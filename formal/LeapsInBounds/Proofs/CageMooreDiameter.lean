module

public import LeapsInBounds.Statements.Cage
import all LeapsInBounds.Proofs.MooreBound
public import LeapsInBounds.Proofs.DegreeDiameterModFive

/-!
# Transferring a degree-diameter obstruction to an odd-girth cage

At the Moore order every vertex lies in the radius-`k` ball around every
other vertex. Thus a strict degree-diameter upper bound excludes equality
in the odd-girth Moore bound. For odd regular degree the order is even.
-/

namespace LeapsInBounds.Proofs.CageMooreDiameter

open Finset SimpleGraph
open MooreBound (starts paths card_starts sum_card_paths mem_paths)

/-- Any strict upper bound for the degree-diameter problem below the
Moore order also excludes this order for a cage of girth `2*k+1`. -/
public theorem lower_of_diameter {d k m u : ℕ}
    (moore : m = 1 + d * ∑ j ∈ range k, (d - 1) ^ j)
    (upper : DegreeDiameter.UpperBound d k u) (strict : u < m) :
    Cage.LowerBound d (2 * k + 1) (m + 1) := by
  intro n hn G hG
  classical
  have hn' : m ≤ n := by
    by_contra! h
    exact MooreBound.odd d k n (moore ▸ h) G hG
  have eq : n = m := by omega
  have hd (v : Fin n) : G.degree v = d := by
    rw [← hG.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have girth := G.three_le_egirth
  rw [hG.2] at girth
  have hg : 3 ≤ 2 * k + 1 := by exact_mod_cast girth
  suffices n ≤ u by omega
  apply upper n G
  refine ⟨fun v => (hG.1 v).le, ?_⟩
  intro a b
  have hc := sum_card_paths hd (v := b) (F := ∅) (by simp) (by simp) (D := k)
    (by rw [hG.2]; norm_cast; omega)
  rw [← card_starts (by rw [hG.2]; norm_cast; omega)] at hc
  simp only [card_empty, Nat.sub_zero] at hc
  have hf : starts G b ∅ k = univ := by
    apply Finset.eq_univ_of_card
    have hu := card_le_univ (starts G b ∅ k)
    simp only [Fintype.card_fin] at hu ⊢
    omega
  have ha : a ∈ starts G b ∅ k := hf ▸ mem_univ a
  simp only [starts, mem_image, mem_biUnion, mem_range, mem_paths] at ha
  obtain ⟨⟨w, p⟩, ⟨i, hi, hl, -, -⟩, rfl⟩ := ha
  change p.length = i at hl
  exact ⟨p, by omega⟩

/-- An odd lower bound rounds up when the regular degree is odd. -/
public theorem round_odd {d g n : ℕ} (hd : Odd d) (hn : Odd n)
    (h : Cage.LowerBound d g n) : Cage.LowerBound d g (n + 1) := by
  intro m hm G hG
  classical
  by_cases small : m < n
  · exact h m small G hG
  have eq : m = n := by omega
  have reg (v : Fin m) : G.degree v = d := by
    rw [← hG.1 v, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have parity := G.sum_degrees_eq_twice_card_edges
  simp [reg] at parity
  have oddProduct := (eq ▸ hn : Odd m).mul hd
  rcases oddProduct with ⟨z, hz⟩
  omega

public theorem lower_9_5 : Cage.LowerBound 9 5 84 :=
  round_odd (by decide) (by decide : Odd 83)
    (lower_of_diameter (k := 2) (m := 82) (by decide) DegreeDiameterModFive.upper_9_2 (by decide))

public theorem lower_19_5 : Cage.LowerBound 19 5 364 :=
  round_odd (by decide) (by decide : Odd 363)
    (lower_of_diameter (k := 2) (m := 362) (by decide) DegreeDiameterModFive.upper_19_2 (by decide))

end LeapsInBounds.Proofs.CageMooreDiameter
