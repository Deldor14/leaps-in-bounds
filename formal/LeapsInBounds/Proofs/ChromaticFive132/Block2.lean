module

public import LeapsInBounds.Proofs.ChromaticFive132.Simplex

/-! # Exact covering certificates for the five-dimensional fundamental cube

Each simplex lists its six lattice vertices, barycentric forms, and an
integer point within 8800 of every vertex. The common simplex lemma
then covers its entire convex hull by the six balls.
-/

namespace LeapsInBounds.Proofs.ChromaticFive132

public theorem simplex30 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ a + c - 1) (h2 : 0 ≤ -a + b - c + 1) (h3 : 0 ≤ -c + 1) (h4 : 0 ≤ -b + c - d) (h5 : 0 ≤ d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, -1], ![0, 1, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![1, 0, 1, 0, 0, -1], ![-1, 1, -1, 0, 0, 1], ![0, 0, -1, 0, 0, 1], ![0, -1, 1, -1, 0, 0], ![0, 0, 0, 1, 1, -1]] ![5234, 9275, 639, 4231, -4668]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex31 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ a) (h2 : 0 ≤ c - d) (h3 : 0 ≤ d) (h4 : 0 ≤ -a + b - c) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 0], ![1, -1, 1, 0, 0], ![1, 0, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0], ![0, 0, 0, 1, 0, 0], ![-1, 1, -1, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![4454, 4977, 5498, 866, -287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex32 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ b) (h2 : 0 ≤ a - b + c - 1) (h3 : 0 ≤ -d + 1) (h4 : 0 ≤ -c + d) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![-1, 2, -1, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, -1, 1, 1], ![0, 1, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![0, 1, 0, 0, 0, 0], ![1, -1, 1, 0, 0, -1], ![0, 0, 0, -1, 0, 1], ![0, 0, -1, 1, 0, 0], ![-1, 0, 0, 0, 1, 0]] ![5234, 12836, 1160, 6789, 1743]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex33 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ a + c - 1) (h2 : 0 ≤ -d + 1) (h3 : 0 ≤ -a + b - c + d) (h4 : 0 ≤ -c + d) (h5 : 0 ≤ -b + c - d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, -1, 1, 1], ![0, 1, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![1, 0, 1, 0, 0, -1], ![0, 0, 0, -1, 0, 1], ![-1, 1, -1, 1, 0, 0], ![0, 0, -1, 1, 0, 0], ![0, -1, 1, -1, 1, 0]] ![5234, 11177, 4552, 4993, 2738]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex34 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ a + c - 1) (h2 : 0 ≤ -a + b - c + 1) (h3 : 0 ≤ a - b + c - d) (h4 : 0 ≤ -c + d) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, -1, 1, 1], ![0, 1, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![1, 0, 1, 0, 0, -1], ![-1, 1, -1, 0, 0, 1], ![1, -1, 1, -1, 0, 0], ![0, 0, -1, 1, 0, 0], ![-1, 0, 0, 0, 1, 0]] ![5234, 11177, 2909, 6283, 1804]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex35 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ -a - d + 1) (h2 : 0 ≤ d) (h3 : 0 ≤ b) (h4 : 0 ≤ a - b + c - 1) (h5 : 0 ≤ -a - c + e + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, -1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 2, -1, 1, -1], ![0, 1, -1, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![-1, 0, 0, -1, 0, 1], ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, -1, 1, 0, 0, -1], ![-1, 0, -1, 0, 1, 1]] ![1478, 10444, -3491, 5658, -4733]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex36 (a b c d e : ℝ)
    (h0 : 0 ≤ b - c - e + 1) (h1 : 0 ≤ -b + c - d) (h2 : 0 ≤ d) (h3 : 0 ≤ a + c - 1) (h4 : 0 ≤ -a + b - c + 1) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, -1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0]]
    ![![0, 1, -1, 0, -1, 1], ![0, -1, 1, -1, 0, 0], ![0, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, -1], ![-1, 1, -1, 0, 0, 1], ![0, -1, 0, 0, 1, 0]] ![1478, 6867, 279, 4568, -4602]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex37 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ -a - d + 1) (h2 : 0 ≤ b + d - 1) (h3 : 0 ≤ -b + 1) (h4 : 0 ≤ a + c - 1) (h5 : 0 ≤ -a - c + e + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, -1], ![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 0, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![-1, 0, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1], ![0, -1, 0, 0, 0, 1], ![1, 0, 1, 0, 0, -1], ![-1, 0, -1, 0, 1, 1]] ![-396, 8900, 4801, 4875, -3514]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex38 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ c - d) (h2 : 0 ≤ -a + b - c + d) (h3 : 0 ≤ a - b + c) (h4 : 0 ≤ -a - c + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, -1], ![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![0, 0, 1, -1, 0, 0], ![-1, 1, -1, 1, 0, 0], ![1, -1, 1, 0, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-396, 6386, 4433, 3070, -1804]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex39 (a b c d e : ℝ)
    (h0 : 0 ≤ a + b - e) (h1 : 0 ≤ -b + c - d) (h2 : 0 ≤ d) (h3 : 0 ≤ -a - c + 1) (h4 : 0 ≤ b) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, -1], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0]]
    ![![1, 1, 0, 0, -1, 0], ![0, -1, 1, -1, 0, 0], ![0, 0, 0, 1, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![1478, 6271, 192, 4140, -4196]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex40 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ c - d) (h2 : 0 ≤ d) (h3 : 0 ≤ -a + b - c) (h4 : 0 ≤ -b + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, -1], ![-1, 0, 1, 0, 0], ![0, -1, 1, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0]]
    ![![1, 0, 0, 0, -1, 0], ![0, 0, 1, -1, 0, 0], ![0, 0, 0, 1, 0, 0], ![-1, 1, -1, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-396, 4727, 6182, 2564, -1743]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex41 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ -a + 1) (h2 : 0 ≤ b) (h3 : 0 ≤ a - b + c - 1) (h4 : 0 ≤ -d + 1) (h5 : 0 ≤ -a - c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![-1, 2, -1, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, -1, 1, 1]]
    ![![1, 0, 0, 0, -1, 0], ![-1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![1, -1, 1, 0, 0, -1], ![0, 0, 0, -1, 0, 1], ![-1, 0, -1, 1, 1, 0]] ![4454, 12884, 1029, 7206, 2072]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex42 (a b c d e : ℝ)
    (h0 : 0 ≤ b - c + d - e) (h1 : 0 ≤ -b + c - d + 1) (h2 : 0 ≤ a + c - 1) (h3 : 0 ≤ -d + 1) (h4 : 0 ≤ -a + b - c + d) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, -1, 1, 1]]
    ![![0, 1, -1, 1, -1, 0], ![0, -1, 1, -1, 0, 1], ![1, 0, 1, 0, 0, -1], ![0, 0, 0, -1, 0, 1], ![-1, 1, -1, 1, 0, 0], ![0, -1, 0, 0, 1, 0]] ![4454, 11225, 5079, 4893, 3442]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex43 (a b c d e : ℝ)
    (h0 : 0 ≤ a - e) (h1 : 0 ≤ -a + 1) (h2 : 0 ≤ a + c - 1) (h3 : 0 ≤ -a + b - c + 1) (h4 : 0 ≤ a - b + c - d) (h5 : 0 ≤ -a - c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, -1, 1, 1]]
    ![![1, 0, 0, 0, -1, 0], ![-1, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, -1], ![-1, 1, -1, 0, 0, 1], ![1, -1, 1, -1, 0, 0], ![-1, 0, -1, 1, 1, 0]] ![4454, 11225, 2777, 6700, 2133]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex44 (a b c d e : ℝ)
    (h0 : 0 ≤ a + b + d - e - 1) (h1 : 0 ≤ -a - d + 1) (h2 : 0 ≤ -b - d + 1) (h3 : 0 ≤ d) (h4 : 0 ≤ a + c - 1) (h5 : 0 ≤ -a - c + e + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 0, 1, 0]]
    ![![1, 1, 0, 1, -1, -1], ![-1, 0, 0, -1, 0, 1], ![0, -1, 0, -1, 0, 1], ![0, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, -1], ![-1, 0, -1, 0, 1, 1]] ![-396, 7531, 2957, 5182, -3517]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

end LeapsInBounds.Proofs.ChromaticFive132
