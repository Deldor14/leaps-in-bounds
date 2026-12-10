module

public import LeapsInBounds.Proofs.BookRamseyGen.PageRows
public import LeapsInBounds.Proofs.BookRamseyGen.PhiRows

/-!
# Book Ramsey cells: the leaf test of a step list

`leafCov pars vals hv h` reads a rule from the leaf's list `h` and runs it on the classes of `hv`: the counting check
(`triCheck`), the weighted triangle inequality for one parameter (`phiCheck`), verified pair-state removals with a
cut (`pageCheck`) or the summed rooted inequalities (`sumCheck`).
`leafCov_sound` turns a passing test into `NoHist`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen

variable [Cell]
set_option linter.concreteInstances false

/-- The rule of a leaf, with its data. -/
inductive LeafC where
  | tri
  | phi (β : ℤ)
  | page (ms : List (ℤ × Mul7)) (pars : List (ℤ × ℤ × ℤ)) (rs : List Rem)
  | sum (ms : List (ℤ × Mul7)) (tab : CTab)

/-- The check of one rule on the classes `cls`. -/
def leafCheck (c : LeafC) (cls : List (ℤ × ℤ)) : Bool :=
  match c with
  | .tri => triCheck 6 cls
  | .phi β => phiCheck [β] cls
  | .page ms pars rs => decide (cls.map Prod.fst).Nodup && pageCheck cls ms pars rs
  | .sum ms tab => decide (cls.map Prod.fst).Nodup && sumCheck cls ms tab

theorem leafCheck_sound (vals hv : List ℕ) (c : LeafC) (h : leafCheck c (clsOf vals hv) = true) :
    NoHist vals hv := by
  cases c with
  | tri => exact noHist_of_tri vals hv 6 h
  | phi β => exact noHist_of_phi vals hv [β] h
  | page ms pars rs =>
    simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact noHist_of_page vals hv ms pars rs h.1 h.2
  | sum ms tab =>
    simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact noHist_of_sum vals hv ms tab h.1 h.2


/-! ## The rule from the leaf's step list -/

/-- A signed number: `2z` for `z ≥ 0`, `-2z - 1` for `z < 0`. -/
def zzN (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n + 1) / 2 : ℕ) : ℤ)

/-- `k` blocks of length `w`. -/
def blocksN (w : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | k + 1, l => l.take w :: blocksN w k (l.drop w)

/-- A multiplier `[d, α, β, p, q, r, t, u]`, the seven multipliers signed. -/
def mulN : List ℕ → ℤ × Mul7
  | [d, a, b, p, q, r, t, u] => (d, ⟨zzN a, zzN b, zzN p, zzN q, zzN r, zzN t, zzN u⟩)
  | _ => (0, ⟨0, 0, 0, 0, 0, 0, 0⟩)

/-- A page removal `[i, j, a, c, red]`. -/
def remN : List ℕ → Rem
  | [i, j, a, c, r] => ⟨i, j, a, c, .page (r == 1)⟩
  | _ => ⟨0, 0, 0, 0, .page false⟩

/-- The rule named by a leaf's list `1000 r + 200 :: data`: `r = 1` tri, `2` phi `[β]`, `4` page cut `[root, π, θ, k, removals]` with the parameter `pars[π]`, `5` sum `[k, multipliers]`. -/
def leafDec (pars : List (ℤ × ℤ × ℤ)) : List ℕ → LeafC
  | c :: t =>
    match c / 1000 with
    | 1 => .tri
    | 2 => .phi (zzN (t.headD 0))
    | 4 => .page [] [pars.getD (t.getD 1 0) (0, 0, 0)] ((blocksN 5 (t.getD 3 0) (t.drop 4)).map remN)
    | 5 => .sum ((blocksN 8 (t.headD 0) t.tail).map mulN) []
    | _ => .tri
  | [] => .tri

/-- The leaf test: the rule of the leaf's list on the classes of `hv`. -/
def leafCov (pars : List (ℤ × ℤ × ℤ)) (vals hv h : List ℕ) : Bool :=
  leafCheck (leafDec pars h) (clsOf vals hv)

theorem leafCov_sound (pars : List (ℤ × ℤ × ℤ)) (vals : List ℕ) :
    ∀ hv h, leafCov pars vals hv h = true → NoHist vals hv :=
  fun hv _ hc => leafCheck_sound vals hv _ hc

end LeapsInBounds.Proofs.BookRamseyGen
