module

public import LeapsInBounds.Proofs.CircleInCircleSix

/-! Any selection of disks from a packing is still a packing. In particular,
the six-disk lower bound is sharp for seven disks as well. -/

namespace LeapsInBounds.Proofs.CircleInCircleSeven

open CircleInCircle

/-- A lower bound for packing fewer unit disks also holds for more disks. -/
public theorem lower_mono {m n : ℕ} {a : ℝ} (hmn : m ≤ n) (h : LowerBound m a) :
    LowerBound n a := by
  intro R c hc
  let f := Fin.castLE hmn
  apply h R (c ∘ f)
  exact ⟨hc.1, fun i => hc.2.1 (f i), fun i j hij =>
    hc.2.2 (f i) (f j) ((Fin.castLE_injective hmn).ne hij)⟩

/-- Seven packed unit disks require a container of radius at least three. -/
public theorem lower_seven : RadicalLowerBound 7 [(3, 1)] 1 :=
  lower_mono (by decide : 6 ≤ 7) CircleInCircleSix.lower_six

end LeapsInBounds.Proofs.CircleInCircleSeven
