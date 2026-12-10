module

public import LeapsInBounds.Proofs.ChromaticFive132.Simplex

/-! # Exact covering certificates for the five-dimensional fundamental cube

Each simplex lists its six lattice vertices, barycentric forms, and an
integer point within 8800 of every vertex. The common simplex lemma
then covers its entire convex hull by the six balls.
-/

namespace LeapsInBounds.Proofs.ChromaticFive132

public theorem simplex90 (a b c d e : ℝ)
    (h0 : 0 ≤ a + d - 1) (h1 : 0 ≤ -d - e + 1) (h2 : 0 ≤ -a + b) (h3 : 0 ≤ -b + 1) (h4 : 0 ≤ c - d) (h5 : 0 ≤ -c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 0, 1, 0]]
    ![![1, 0, 0, 1, 0, -1], ![0, 0, 0, -1, -1, 1], ![-1, 1, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![0, 0, 1, -1, 0, 0], ![0, 0, -1, 1, 1, 0]] ![-395, 10975, 5104, 6365, -1991]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex91 (a b c d e : ℝ)
    (h0 : 0 ≤ d) (h1 : 0 ≤ -d - e + 1) (h2 : 0 ≤ b) (h3 : 0 ≤ a) (h4 : 0 ≤ -b + c - d) (h5 : 0 ≤ -a - c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, -1], ![1, 0, 0, 0, 0]]
    ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, -1, -1, 1], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, -1, 1, -1, 0, 0], ![-1, 0, -1, 1, 1, 0]] ![4453, 6088, 35, 2325, -2915]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex92 (a b c d e : ℝ)
    (h0 : 0 ≤ c) (h1 : 0 ≤ b - c - e) (h2 : 0 ≤ -b + c - d + 1) (h3 : 0 ≤ -c + d) (h4 : 0 ≤ a) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![0, -1, 1, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![1, -1, 1, 0, 0]]
    ![![0, 0, 1, 0, 0, 0], ![0, 1, -1, 0, -1, 0], ![0, -1, 1, -1, 0, 1], ![0, 0, -1, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 1, 0]] ![2579, 4544, 6683, 976, 802]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex93 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - 1) (h1 : 0 ≤ -a + b - c - e + 1) (h2 : 0 ≤ a - b + c - d) (h3 : 0 ≤ -c + d) (h4 : 0 ≤ -a + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-1, 0, 0, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![0, 0, 0, 1, 0]]
    ![![1, 0, 1, 0, 0, -1], ![-1, 1, -1, 0, -1, 1], ![1, -1, 1, -1, 0, 0], ![0, 0, -1, 1, 0, 0], ![-1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-395, 10975, 3461, 7654, 628]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex94 (a b c d e : ℝ)
    (h0 : 0 ≤ d) (h1 : 0 ≤ b - d - e) (h2 : 0 ≤ -b + 1) (h3 : 0 ≤ a) (h4 : 0 ≤ c - d) (h5 : 0 ≤ -a - c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![0, -1, 1, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![1, -1, 1, 0, 0]]
    ![![0, 0, 0, 1, 0, 0], ![0, 1, 0, -1, -1, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0], ![-1, 0, -1, 1, 1, 0]] ![2579, 4544, 6683, 976, -816]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex95 (a b c d e : ℝ)
    (h0 : 0 ≤ a + d - 1) (h1 : 0 ≤ -a + b - d - e + 1) (h2 : 0 ≤ a - b) (h3 : 0 ≤ -a + 1) (h4 : 0 ≤ c - d) (h5 : 0 ≤ -c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-1, 0, 0, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 0, 1, 0]]
    ![![1, 0, 0, 1, 0, -1], ![-1, 1, 0, -1, -1, 1], ![1, -1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 1], ![0, 0, 1, -1, 0, 0], ![0, 0, -1, 1, 1, 0]] ![-395, 10975, 3461, 7654, -989]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex96 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - e) (h1 : 0 ≤ -a - c + 1) (h2 : 0 ≤ -d + 1) (h3 : 0 ≤ b + d - 1) (h4 : 0 ≤ a + d - 1) (h5 : 0 ≤ -a - b - d + e + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, -1, 1, 1], ![0, 1, 0, 0, 0]]
    ![![1, 0, 1, 0, -1, 0], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1], ![1, 0, 0, 1, 0, -1], ![-1, -1, 0, -1, 1, 1]] ![5234, 10032, 4385, 4171, 3517]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex97 (a b c d e : ℝ)
    (h0 : 0 ≤ c - d - e + 1) (h1 : 0 ≤ -c + d) (h2 : 0 ≤ a) (h3 : 0 ≤ -a + b) (h4 : 0 ≤ a - b + d + e - 1) (h5 : 0 ≤ -a - d + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]]
    ![![0, 0, 1, -1, -1, 1], ![0, 0, -1, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0], ![1, -1, 0, 1, 1, -1], ![-1, 0, 0, -1, 0, 1]] ![5234, 6588, 3881, 1699, 989]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex98 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - e) (h1 : 0 ≤ -a - c + 1) (h2 : 0 ≤ b) (h3 : 0 ≤ -b - d + 1) (h4 : 0 ≤ a + d - 1) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, -1, 1, 1], ![0, 1, 0, 0, 0]]
    ![![1, 0, 1, 0, -1, 0], ![-1, 0, -1, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, -1, 0, -1, 0, 1], ![1, 0, 0, 1, 0, -1], ![-1, 0, 0, 0, 1, 0]] ![5234, 8663, 2541, 4478, 3514]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex99 (a b c d e : ℝ)
    (h0 : 0 ≤ c - d - e + 1) (h1 : 0 ≤ -c + d) (h2 : 0 ≤ b) (h3 : 0 ≤ a - b) (h4 : 0 ≤ d + e - 1) (h5 : 0 ≤ -a - d + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]]
    ![![0, 0, 1, -1, -1, 1], ![0, 0, -1, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0], ![0, 0, 0, 1, 1, -1], ![-1, 0, 0, -1, 0, 1]] ![5234, 6588, 2238, 2988, 1991]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex100 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - e - 1) (h1 : 0 ≤ -c + 1) (h2 : 0 ≤ -a - d + 1) (h3 : 0 ≤ d) (h4 : 0 ≤ b) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 2, -1, 1, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, -1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 2, -1, 1, -1]]
    ![![1, 0, 1, 0, -1, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, -1, 0, 1], ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![-716, 12121, -3635, 5847, -4993]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex101 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - e - 1) (h1 : 0 ≤ -c + 1) (h2 : 0 ≤ -a - d + 1) (h3 : 0 ≤ b + d - 1) (h4 : 0 ≤ -b + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, -1], ![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, -1], ![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1]]
    ![![1, 0, 1, 0, -1, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1], ![0, -1, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-2590, 10577, 4656, 5064, -3775]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex102 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - d - e) (h1 : 0 ≤ -c + d) (h2 : 0 ≤ -a + 1) (h3 : 0 ≤ b) (h4 : 0 ≤ -b + d + e - 1) (h5 : 0 ≤ -d + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 2, -1, 1, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![-1, 2, -1, 1, 0], ![0, 1, -1, 1, 0]]
    ![![1, 0, 1, -1, -1, 0], ![0, 0, -1, 1, 0, 0], ![-1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, -1, 0, 1, 1, -1], ![0, 0, 0, -1, 0, 1]] ![2260, 13019, 659, 8377, 816]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex103 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - e - 1) (h1 : 0 ≤ b - c + d) (h2 : 0 ≤ -a - d + 1) (h3 : 0 ≤ -b - d + 1) (h4 : 0 ≤ d) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, -1], ![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1]]
    ![![1, 0, 1, 0, -1, -1], ![0, 1, -1, 1, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, -1, 0, -1, 0, 1], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0]] ![-2590, 9208, 2813, 5371, -3778]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex104 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - d - e) (h1 : 0 ≤ b - c + d - 1) (h2 : 0 ≤ -a + 1) (h3 : 0 ≤ -b + 1) (h4 : 0 ≤ d + e - 1) (h5 : 0 ≤ -d + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-1, 0, 0, 1, 1], ![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0]]
    ![![1, 0, 1, -1, -1, 0], ![0, 1, -1, 1, 0, -1], ![-1, 0, 0, 0, 0, 1], ![0, -1, 0, 0, 0, 1], ![0, 0, 0, 1, 1, -1], ![0, 0, 0, -1, 0, 1]] ![386, 11475, 7307, 7028, 2915]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

end LeapsInBounds.Proofs.ChromaticFive132
