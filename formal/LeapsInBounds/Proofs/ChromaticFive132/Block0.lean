module

public import LeapsInBounds.Proofs.ChromaticFive132.Simplex

/-! # Exact covering certificates for the five-dimensional fundamental cube

Each simplex lists its six lattice vertices, barycentric forms, and an
integer point within 8800 of every vertex. The common simplex lemma
then covers its entire convex hull by the six balls.
-/

namespace LeapsInBounds.Proofs.ChromaticFive132

public theorem simplex0 (a b c d e : ℝ)
    (h0 : 0 ≤ c - d - e + 1) (h1 : 0 ≤ -c + d) (h2 : 0 ≤ a) (h3 : 0 ≤ c) (h4 : 0 ≤ -a + b - c) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![1, -1, 1, 0, 0], ![1, 0, 0, 0, 0]]
    ![![0, 0, 1, -1, -1, 1], ![0, 0, -1, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![-1, 1, -1, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![4454, 4977, 5498, 866, 555]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex1 (a b c d e : ℝ)
    (h0 : 0 ≤ -d - e + 1) (h1 : 0 ≤ d) (h2 : 0 ≤ b) (h3 : 0 ≤ a - b + c - 1) (h4 : 0 ≤ -c + 1) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, -1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 2, -1, 1, -1], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, -1]]
    ![![0, 0, 0, -1, -1, 1], ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, -1, 1, 0, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, 0, 1, 0]] ![2260, 10396, -3359, 5241, -5061]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex2 (a b c d e : ℝ)
    (h0 : 0 ≤ -d - e + 1) (h1 : 0 ≤ d) (h2 : 0 ≤ a + c - 1) (h3 : 0 ≤ -a + b - c + 1) (h4 : 0 ≤ -c + 1) (h5 : 0 ≤ -b + c + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, -1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, -1]]
    ![![0, 0, 0, -1, -1, 1], ![0, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, -1], ![-1, 1, -1, 0, 0, 1], ![0, 0, -1, 0, 0, 1], ![0, -1, 1, 0, 1, -1]] ![2260, 7368, -168, 4318, -4951]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex3 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - d - e) (h1 : 0 ≤ -c + d) (h2 : 0 ≤ -a + 1) (h3 : 0 ≤ a + c - 1) (h4 : 0 ≤ -a + b - c + 1) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0]]
    ![![1, 0, 1, -1, -1, 0], ![0, 0, -1, 1, 0, 0], ![-1, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, -1], ![-1, 1, -1, 0, 0, 1], ![0, -1, 0, 0, 1, 0]] ![1478, 11408, 2276, 8288, 429]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex4 (a b c d e : ℝ)
    (h0 : 0 ≤ -d - e + 1) (h1 : 0 ≤ b - c + d - 1) (h2 : 0 ≤ c) (h3 : 0 ≤ a - b + c) (h4 : 0 ≤ -a - c + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 0, 0, 1, 1], ![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0]]
    ![![0, 0, 0, -1, -1, 1], ![0, 1, -1, 1, 0, -1], ![0, 0, 1, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-396, 8288, 6703, 5122, 4668]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex5 (a b c d e : ℝ)
    (h0 : 0 ≤ -d - e + 1) (h1 : 0 ≤ a + d - 1) (h2 : 0 ≤ c) (h3 : 0 ≤ -a - c + 1) (h4 : 0 ≤ b) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0]]
    ![![0, 0, 0, -1, -1, 1], ![1, 0, 0, 1, 0, -1], ![0, 0, 1, 0, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![1478, 6804, 1603, 4982, 3560]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex6 (a b c d e : ℝ)
    (h0 : 0 ≤ -d - e + 1) (h1 : 0 ≤ a + d - 1) (h2 : 0 ≤ c) (h3 : 0 ≤ -a + b - c) (h4 : 0 ≤ -b + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 0, 0, 1, 1], ![-1, 0, 1, 0, 0], ![0, -1, 1, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0]]
    ![![0, 0, 0, -1, -1, 1], ![1, 0, 0, 1, 0, -1], ![0, 0, 1, 0, 0, 0], ![-1, 1, -1, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-396, 5260, 9895, 4199, 4779]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex7 (a b c d e : ℝ)
    (h0 : 0 ≤ -d - e + 1) (h1 : 0 ≤ b + d - 1) (h2 : 0 ≤ -b + 1) (h3 : 0 ≤ a + c - 1) (h4 : 0 ≤ -c + 1) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, -1], ![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1]]
    ![![0, 0, 0, -1, -1, 1], ![0, 1, 0, 1, 0, -1], ![0, -1, 0, 0, 0, 1], ![1, 0, 1, 0, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, 0, 1, 0]] ![386, 8852, 4932, 4458, -3843]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex8 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - d - e) (h1 : 0 ≤ -a + b - c + d) (h2 : 0 ≤ a - b + c) (h3 : 0 ≤ -a - c + 1) (h4 : 0 ≤ a) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, -1], ![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1]]
    ![![1, 0, 1, -1, -1, 0], ![-1, 1, -1, 1, 0, 0], ![1, -1, 1, 0, 0, 0], ![-1, 0, -1, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 1, 0]] ![386, 6338, 4565, 2653, -2133]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex9 (a b c d e : ℝ)
    (h0 : 0 ≤ c - d - e) (h1 : 0 ≤ b - c + d) (h2 : 0 ≤ a - b + c - 1) (h3 : 0 ≤ -c + 1) (h4 : 0 ≤ -a + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, -1], ![-2, 1, 0, 1, 0], ![-2, 2, -1, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1]]
    ![![0, 0, 1, -1, -1, 0], ![0, 1, -1, 1, 0, 0], ![1, -1, 1, 0, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-2590, 12769, 1343, 7242, -2443]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex10 (a b c d e : ℝ)
    (h0 : 0 ≤ c - d - e) (h1 : 0 ≤ a + d - 1) (h2 : 0 ≤ -c + 1) (h3 : 0 ≤ -a + 1) (h4 : 0 ≤ b) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 2, -1, 1, -1], ![-2, 2, -1, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 2, -1, 1, -1]]
    ![![0, 0, 1, -1, -1, 0], ![1, 0, 0, 1, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![-716, 12654, -3557, 6229, -4603]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex11 (a b c d e : ℝ)
    (h0 : 0 ≤ c - d - e) (h1 : 0 ≤ a + d - 1) (h2 : 0 ≤ -c + 1) (h3 : 0 ≤ -a + b) (h4 : 0 ≤ -b + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, -1], ![-2, 1, 0, 1, 0], ![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1]]
    ![![0, 0, 1, -1, -1, 0], ![1, 0, 0, 1, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 1, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-2590, 11110, 4734, 5446, -3384]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex12 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - d - e) (h1 : 0 ≤ d) (h2 : 0 ≤ -a - c + 1) (h3 : 0 ≤ b) (h4 : 0 ≤ a) (h5 : 0 ≤ -a - b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, -1], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, -1]]
    ![![1, 0, 1, -1, -1, 0], ![0, 0, 0, 1, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![-1, -1, 0, 0, 1, 0]] ![2260, 6223, -335, 3496, -4172]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex13 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - d - e) (h1 : 0 ≤ d) (h2 : 0 ≤ -a + b - c) (h3 : 0 ≤ -b + 1) (h4 : 0 ≤ a) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, -1], ![-1, 0, 1, 0, 0], ![0, -1, 1, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1]]
    ![![1, 0, 1, -1, -1, 0], ![0, 0, 0, 1, 0, 0], ![-1, 1, -1, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 1, 0]] ![386, 4679, 6313, 2147, -2072]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex14 (a b c d e : ℝ)
    (h0 : 0 ≤ c - d - e) (h1 : 0 ≤ a + d - 1) (h2 : 0 ≤ -a + b - c + 1) (h3 : 0 ≤ a - b) (h4 : 0 ≤ -a + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, -1], ![-2, 1, 0, 1, 0], ![-1, 0, 0, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1]]
    ![![0, 0, 1, -1, -1, 0], ![1, 0, 0, 1, 0, -1], ![-1, 1, -1, 0, 0, 1], ![1, -1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-2590, 11110, 3091, 6736, -2382]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

end LeapsInBounds.Proofs.ChromaticFive132
