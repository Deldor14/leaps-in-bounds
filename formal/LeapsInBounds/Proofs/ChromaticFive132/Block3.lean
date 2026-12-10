module

public import LeapsInBounds.Proofs.ChromaticFive132.Simplex

/-! # Exact covering certificates for the five-dimensional fundamental cube

Each simplex lists its six lattice vertices, barycentric forms, and an
integer point within 8800 of every vertex. The common simplex lemma
then covers its entire convex hull by the six balls.
-/

namespace LeapsInBounds.Proofs.ChromaticFive132

public theorem simplex45 (a b c d e : ℝ)
    (h0 : 0 ≤ b - c + d - e) (h1 : 0 ≤ c - d) (h2 : 0 ≤ a - b + c - d) (h3 : 0 ≤ d) (h4 : 0 ≤ -a - c + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0]]
    ![![0, 1, -1, 1, -1, 0], ![0, 0, 1, -1, 0, 0], ![1, -1, 1, -1, 0, 0], ![0, 0, 0, 1, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-396, 6386, 2790, 4360, -2738]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex46 (a b c d e : ℝ)
    (h0 : 0 ≤ a + b - e - 1) (h1 : 0 ≤ -a + 1) (h2 : 0 ≤ -b + 1) (h3 : 0 ≤ a + c - 1) (h4 : 0 ≤ -d + 1) (h5 : 0 ≤ -a - c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 1], ![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1]]
    ![![1, 1, 0, 0, -1, -1], ![-1, 0, 0, 0, 0, 1], ![0, -1, 0, 0, 0, 1], ![1, 0, 1, 0, 0, -1], ![0, 0, 0, -1, 0, 1], ![-1, 0, -1, 1, 1, 0]] ![2580, 11340, 7677, 5857, 4172]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex47 (a b c d e : ℝ)
    (h0 : 0 ≤ b - c - e) (h1 : 0 ≤ c) (h2 : 0 ≤ a - b + c) (h3 : 0 ≤ -a - c + 1) (h4 : 0 ≤ -d + 1) (h5 : 0 ≤ d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 1], ![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1]]
    ![![0, 1, -1, 0, -1, 0], ![0, 0, 1, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, -1, 0, 1], ![0, 0, 0, 1, 1, -1]] ![2580, 10195, 7510, 5035, 4951]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex48 (a b c d e : ℝ)
    (h0 : 0 ≤ a + b + d - e - 1) (h1 : 0 ≤ -b + c - d + 1) (h2 : 0 ≤ -a - c + 1) (h3 : 0 ≤ -d + 1) (h4 : 0 ≤ b + d - 1) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, -1, 1, 1]]
    ![![1, 1, 0, 1, -1, -1], ![0, -1, 1, -1, 0, 1], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1], ![0, -1, 0, 0, 1, 0]] ![4454, 10629, 4992, 4465, 3847]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex49 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ c) (h2 : 0 ≤ -a - c + 1) (h3 : 0 ≤ b) (h4 : 0 ≤ -b - d + 1) (h5 : 0 ≤ d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, -1, 1, 1]]
    ![![1, 0, 0, 0, -1, 0], ![0, 0, 1, 0, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, -1, 0, -1, 0, 1], ![0, 0, 0, 1, 1, -1]] ![4454, 8711, 2410, 4895, 3843]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex50 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ c) (h2 : 0 ≤ -a + b - c) (h3 : 0 ≤ -b + 1) (h4 : 0 ≤ -d + 1) (h5 : 0 ≤ d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 1], ![-1, 0, 1, 0, 0], ![0, -1, 1, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1]]
    ![![1, 0, 0, 0, -1, 0], ![0, 0, 1, 0, 0, 0], ![-1, 1, -1, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![0, 0, 0, -1, 0, 1], ![0, 0, 0, 1, 1, -1]] ![2580, 7167, 10701, 4112, 5061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex51 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ -a + 1) (h2 : 0 ≤ c - d) (h3 : 0 ≤ a + d - 1) (h4 : 0 ≤ -a + b - c + 1) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![-1, 0, 0, 0, 0, 1], ![0, 0, 1, -1, 0, 0], ![1, 0, 0, 1, 0, -1], ![-1, 1, -1, 0, 0, 1], ![0, -1, 0, 0, 1, 0]] ![1478, 11408, 2276, 8288, -412]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex52 (a b c d e : ℝ)
    (h0 : 0 ≤ -d - e + 1) (h1 : 0 ≤ d) (h2 : 0 ≤ a + c - 1) (h3 : 0 ≤ b - c + d) (h4 : 0 ≤ -a - d + 1) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0]]
    ![![0, 0, 0, -1, -1, 1], ![0, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, -1], ![0, 1, -1, 1, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, -1, 0, 0, 1, 0]] ![1478, 6867, 1613, 5028, -3745]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex53 (a b c d e : ℝ)
    (h0 : 0 ≤ -d - e + 1) (h1 : 0 ≤ b + d - 1) (h2 : 0 ≤ a + d - 1) (h3 : 0 ≤ -b + c - d + 1) (h4 : 0 ≤ -a - c + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0]]
    ![![0, 0, 0, -1, -1, 1], ![0, 1, 0, 1, 0, -1], ![1, 0, 0, 1, 0, -1], ![0, -1, 1, -1, 0, 1], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-396, 8288, 4711, 4436, 3389]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex54 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ -a + b) (h2 : 0 ≤ a - b + c) (h3 : 0 ≤ -a - d + 1) (h4 : 0 ≤ -c + d) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![-1, 1, 0, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, 0, -1, 1, 0, 0], ![0, 0, 0, 0, 1, 0]] ![-396, 6386, 4433, 3070, 1993]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex55 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ c) (h2 : 0 ≤ -a - d + 1) (h3 : 0 ≤ -c + d) (h4 : 0 ≤ b) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![0, 0, 1, 0, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, 0, -1, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![1478, 6271, 1526, 4600, 3169]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex56 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ c) (h2 : 0 ≤ -a - d + 1) (h3 : 0 ≤ b - c + d - 1) (h4 : 0 ≤ -b + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, 0], ![0, -1, 1, 0, 0], ![0, -1, 1, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![0, 0, 1, 0, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, 1, -1, 1, 0, -1], ![0, -1, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-396, 4727, 9817, 3817, 4388]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex57 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - d - e) (h1 : 0 ≤ d) (h2 : 0 ≤ -a - c + 1) (h3 : 0 ≤ b - c + d) (h4 : 0 ≤ c - d) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0]]
    ![![1, 0, 1, -1, -1, 0], ![0, 0, 0, 1, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 1, -1, 1, 0, 0], ![0, 0, 1, -1, 0, 0], ![0, -1, 0, 0, 1, 0]] ![1478, 6271, 1526, 4600, -3340]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex58 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ c) (h2 : 0 ≤ -a + b - c) (h3 : 0 ≤ -b + c - d + 1) (h4 : 0 ≤ -c + d) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, 0], ![0, -1, 1, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![0, 0, 1, 0, 0, 0], ![-1, 1, -1, 0, 0, 0], ![0, -1, 1, -1, 0, 1], ![0, 0, -1, 1, 0, 0], ![0, 0, 0, 0, 1, 0]] ![-396, 4727, 6182, 2564, 2054]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex59 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ a + c - 1) (h2 : 0 ≤ -d + 1) (h3 : 0 ≤ b - c + d - 1) (h4 : 0 ≤ -a + 1) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 1], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1], ![0, 0, 1, 0, 0], ![0, 1, -1, 1, 1]]
    ![![0, 0, 0, 0, -1, 1], ![1, 0, 1, 0, 0, -1], ![0, 0, 0, -1, 0, 1], ![0, 1, -1, 1, 0, -1], ![-1, 0, 0, 0, 0, 1], ![0, -1, 0, 0, 1, 0]] ![4454, 11225, 6412, 5353, 4298]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

end LeapsInBounds.Proofs.ChromaticFive132
