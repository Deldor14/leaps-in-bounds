module

public import LeapsInBounds.Proofs.ChromaticFive132.Simplex

/-! # Exact covering certificates for the five-dimensional fundamental cube

Each simplex lists its six lattice vertices, barycentric forms, and an
integer point within 8800 of every vertex. The common simplex lemma
then covers its entire convex hull by the six balls.
-/

namespace LeapsInBounds.Proofs.ChromaticFive132

public theorem simplex105 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - e) (h1 : 0 ≤ -a + b - c) (h2 : 0 ≤ -b + 1) (h3 : 0 ≤ -d + 1) (h4 : 0 ≤ a + d - 1) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![0, -1, 1, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1], ![0, 0, 1, 0, 0]]
    ![![1, 0, 1, 0, -1, 0], ![-1, 1, -1, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![0, 0, 0, -1, 0, 1], ![1, 0, 0, 1, 0, -1], ![-1, 0, 0, 0, 1, 0]] ![3360, 7119, 10833, 3695, 4733]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex106 (a b c d e : ℝ)
    (h0 : 0 ≤ c - d - e + 1) (h1 : 0 ≤ b - c + d - 1) (h2 : 0 ≤ -b + 1) (h3 : 0 ≤ a) (h4 : 0 ≤ d + e - 1) (h5 : 0 ≤ -a - d + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![0, -1, 1, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![1, -1, 1, 0, 0]]
    ![![0, 0, 1, -1, -1, 1], ![0, 1, -1, 1, 0, -1], ![0, -1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, -1], ![-1, 0, 0, -1, 0, 1]] ![3360, 5044, 10529, 2205, 3210]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex107 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ a) (h2 : 0 ≤ c - d) (h3 : 0 ≤ -a + b - c + d) (h4 : 0 ≤ a - b + c + e - 1) (h5 : 0 ≤ -a - c + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0], ![-1, 1, -1, 1, 0, 0], ![1, -1, 1, 0, 1, -1], ![-1, 0, -1, 0, 0, 1]] ![5234, 6588, 3881, 1699, -628]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex108 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ b - c + d) (h2 : 0 ≤ c - d) (h3 : 0 ≤ a - b + c - d) (h4 : 0 ≤ d + e - 1) (h5 : 0 ≤ -a - c + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![0, 1, -1, 1, 0, 0], ![0, 0, 1, -1, 0, 0], ![1, -1, 1, -1, 0, 0], ![0, 0, 0, 1, 1, -1], ![-1, 0, -1, 0, 0, 1]] ![5234, 6588, 2238, 2988, -1562]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex109 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - e) (h1 : 0 ≤ -a - c + 1) (h2 : 0 ≤ -d + 1) (h3 : 0 ≤ b - c + d - 1) (h4 : 0 ≤ c) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1], ![0, 0, 1, 0, 0], ![0, 1, -1, 1, 1]]
    ![![1, 0, 1, 0, -1, 0], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, -1, 0, 1], ![0, 1, -1, 1, 0, -1], ![0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![4454, 10629, 6325, 4925, 4704]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex110 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ -a + 1) (h2 : 0 ≤ c - d) (h3 : 0 ≤ b - c + d) (h4 : 0 ≤ -b + c + e - 1) (h5 : 0 ≤ -c + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 2, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 1, 0, 1, 0], ![-1, 2, -1, 1, 0], ![0, 1, -1, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![-1, 0, 0, 0, 0, 1], ![0, 0, 1, -1, 0, 0], ![0, 1, -1, 1, 0, 0], ![0, -1, 1, 0, 1, -1], ![0, 0, -1, 0, 0, 1]] ![2260, 13019, 659, 8377, -802]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex111 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ -a + 1) (h2 : 0 ≤ b) (h3 : 0 ≤ -b + c - d) (h4 : 0 ≤ d + e - 1) (h5 : 0 ≤ -c + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 2, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 2, -1, 1, -1], ![-1, 2, -1, 1, 0], ![0, 1, -1, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![-1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, -1, 1, -1, 0, 0], ![0, 0, 0, 1, 1, -1], ![0, 0, -1, 0, 0, 1]] ![2260, 13019, -2976, 7125, -3136]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex112 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - e - 1) (h1 : 0 ≤ -a + b - c + 1) (h2 : 0 ≤ -c + 1) (h3 : 0 ≤ -b + c - d) (h4 : 0 ≤ d) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, -1], ![-1, 0, 1, 0, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, -1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1]]
    ![![1, 0, 1, 0, -1, -1], ![-1, 1, -1, 0, 0, 1], ![0, 0, -1, 0, 0, 1], ![0, -1, 1, -1, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0]] ![-2590, 9208, 821, 4684, -5057]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex113 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - d - e) (h1 : 0 ≤ -a + b - c + d) (h2 : 0 ≤ -c + d) (h3 : 0 ≤ -b + c - d + 1) (h4 : 0 ≤ d + e - 1) (h5 : 0 ≤ -d + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0]]
    ![![1, 0, 1, -1, -1, 0], ![-1, 1, -1, 1, 0, 0], ![0, 0, -1, 1, 0, 0], ![0, -1, 1, -1, 0, 1], ![0, 0, 0, 1, 1, -1], ![0, 0, 0, -1, 0, 1]] ![386, 11475, 5315, 6342, 1636]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex114 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ -a + b) (h2 : 0 ≤ -b + 1) (h3 : 0 ≤ c - d) (h4 : 0 ≤ d + e - 1) (h5 : 0 ≤ -c + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![-1, 1, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![0, 0, 1, -1, 0, 0], ![0, 0, 0, 1, 1, -1], ![0, 0, -1, 0, 0, 1]] ![386, 11475, 5315, 6342, -1917]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex115 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ b) (h2 : 0 ≤ a) (h3 : 0 ≤ -b + c - d) (h4 : 0 ≤ d + e - 1) (h5 : 0 ≤ -a - c + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, -1], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, -1, 1, -1, 0, 0], ![0, 0, 0, 1, 1, -1], ![-1, 0, -1, 0, 0, 1]] ![5234, 6588, 246, 2302, -2841]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex116 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -b + c - d + 1) (h2 : 0 ≤ -c + d) (h3 : 0 ≤ a) (h4 : 0 ≤ -b + c + e) (h5 : 0 ≤ -a + b - c) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![1, -1, 1, 0, 0]]
    ![![0, 1, 0, 0, -1, 0], ![0, -1, 1, -1, 0, 1], ![0, 0, -1, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, -1, 1, 0, 1, 0], ![-1, 1, -1, 0, 0, 0]] ![3360, 5044, 6236, 726, 453]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex117 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a - b + c - d) (h2 : 0 ≤ -c + d) (h3 : 0 ≤ -a + 1) (h4 : 0 ≤ a - b + c + e - 1) (h5 : 0 ≤ -a + b - c + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0]]
    ![![0, 1, 0, 0, -1, 0], ![1, -1, 1, -1, 0, 0], ![0, 0, -1, 1, 0, 0], ![-1, 0, 0, 0, 0, 1], ![1, -1, 1, 0, 1, -1], ![-1, 1, -1, 0, 0, 1]] ![386, 11475, 3014, 8148, 327]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex118 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -b + 1) (h2 : 0 ≤ a) (h3 : 0 ≤ c - d) (h4 : 0 ≤ -b + d + e) (h5 : 0 ≤ -a + b - c) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 0], ![1, -1, 1, 0, 0]]
    ![![0, 1, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0], ![0, -1, 0, 1, 1, 0], ![-1, 1, -1, 0, 0, 0]] ![3360, 5044, 6236, 726, -388]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex119 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a - b) (h2 : 0 ≤ -a + 1) (h3 : 0 ≤ c - d) (h4 : 0 ≤ a - b + d + e - 1) (h5 : 0 ≤ -a + b - c + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0]]
    ![![0, 1, 0, 0, -1, 0], ![1, -1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 1], ![0, 0, 1, -1, 0, 0], ![1, -1, 0, 1, 1, -1], ![-1, 1, -1, 0, 0, 1]] ![386, 11475, 3014, 8148, -514]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

end LeapsInBounds.Proofs.ChromaticFive132
