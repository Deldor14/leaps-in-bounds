module

public import LeapsInBounds.Proofs.AffineLineOne

namespace LeapsInBounds.Proofs.LineArrangementRestriction

open LineArrangement

/-- Restricting the class of arrangements preserves an upper bound on the number of types. -/
public theorem atMost_of_imp {n N : ℕ} {P Q : Arrangement n → Prop}
    (h : AtMost Q N) (hPQ : ∀ A, P A → Q A) : AtMost P N :=
  fun A hA => h A (fun i => hPQ (A i) (hA i))

public theorem general_of_upper {n N : ℕ} (h : UpperBound n N) : GeneralUpperBound n N :=
  atMost_of_imp h (fun _ _ => trivial)

public theorem general_one : GeneralUpperBound 1 1 := general_of_upper AffineLineOne.upper

end LeapsInBounds.Proofs.LineArrangementRestriction
