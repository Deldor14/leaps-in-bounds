module

public import LeapsInBounds.Proofs.BookRamseyGen.ModTraceMat
public import LeapsInBounds.Proofs.BookRamseyGen.ModTraceGraph

/-!
# Book Ramsey cells: the modular trace obstruction for a regular red degree

Let `G` be a `k`-regular graph on `N` vertices with no red `B_m` and no blue `B_n`. Put `lam = m - 1` and
`mu = 2 k - (N - 1 - n)`: adjacent vertices have at most `lam` common neighbours, and distinct non-adjacent
vertices at most `mu`. Assume `mu (N - 1 - k) = k (k - lam - 1) + 2`, so that the deficiency matrix `D` in
`A ^ 2 = k + lam A + mu (J - 1 - A) - D` has all row sums `2`.

Take integers `a`, `b` with `a (mu - lam) = 2 b` and put `C = a A + b`. Then
`C ^ 2 = κ + a ^ 2 mu J - e D` with `κ = a ^ 2 (k - mu) + b ^ 2` and `e = a ^ 2`. If the kernel checks `checkT`
and `checkCerts` pass for the bound `(N - 1) ^ 2 (κ + 2 e)` and an odd prime `q`, then `q` divides
`tr C - (a k + b) = b (N - 1) - a k` (`regular_modtrace`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen.ModTrace
open LeapsInBounds.BookRamsey

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Modular trace obstruction for a regular red degree with deficiency row sum `2`.** -/
theorem regular_modtrace [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {m n : ℕ}
    (k lam mu a b κ e Bd : ℤ) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (red : ¬ HasBook G m) (blue : ¬ HasBook Gᶜ n) (hreg : ∀ v, (G.degree v : ℤ) = k)
    (hlam : lam = m - 1) (hmu : mu = 2 * k - (Fintype.card V - 1 - n))
    (hs : mu * (Fintype.card V - 1 - k) = k * (k - lam - 1) + 2)
    (hab : a * (mu - lam) = 2 * b)
    (he : e = a ^ 2) (hκ : κ = a ^ 2 * (k - mu) + b ^ 2) (hκe : 0 ≤ κ + 2 * e)
    (hBd : Bd = ((Fintype.card V : ℤ) - 1) ^ 2 * (κ + 2 * e))
    (fs : List (List ℤ)) (certs : List (ℕ × ℕ × ℕ × List ℕ))
    (hT : checkT fs (Fintype.card V) = true) (hcert : checkCerts Bd q e κ fs certs = true) :
    (q : ℤ) ∣ b * (Fintype.card V - 1) - a * k := by
  obtain ⟨C, D, hC, hrow, hD, hsq, htr⟩ := exists_matrices G k lam mu a b hreg
    (fun u v huv => hlam ▸ red_codegree_le G red huv)
    (fun u v hne hn => hmu ▸ blue_codegree_le G blue hreg hne hn) hs hab
  rw [← hκ, ← he] at hsq
  have h := modtrace_matrix C D (a * k + b) κ (e * mu) e hq hq2 hC hrow hD (he ▸ sq_nonneg a) hκe hsq
    fs certs hT (hBd ▸ hcert)
  rw [htr] at h
  have e1 : b * (Fintype.card V : ℤ) - (a * k + b) = b * (Fintype.card V - 1) - a * k := by ring
  rwa [e1] at h

end LeapsInBounds.Proofs.BookRamseyGen.ModTrace
