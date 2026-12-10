module

public import LeapsInBounds.Proofs.ChromaticFive132.Simplex

/-! # Exact covering certificates for the five-dimensional fundamental cube

Each simplex lists its six lattice vertices, barycentric forms, and an
integer point within 8800 of every vertex. The common simplex lemma
then covers its entire convex hull by the six balls.
-/

namespace LeapsInBounds.Proofs.ChromaticFive132

public theorem simplex75 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a - b + c) (h2 : 0 ≤ -a - d + 1) (h3 : 0 ≤ -c + d) (h4 : 0 ≤ a) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0]]
    ![![0, 1, 0, 0, -1, 0], ![1, -1, 1, 0, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, 0, -1, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 1, 0]] ![3360, 6155, 5066, 1065, 412]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex76 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a - b + c - 1) (h2 : 0 ≤ -d + 1) (h3 : 0 ≤ -c + d) (h4 : 0 ≤ -a + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-2, 2, -1, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0]]
    ![![0, 1, 0, 0, -1, 0], ![1, -1, 1, 0, 0, -1], ![0, 0, 0, -1, 0, 1], ![0, 0, -1, 1, 0, 0], ![-1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![386, 12586, 1844, 8487, 287]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex77 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a - b + c) (h2 : 0 ≤ -a - c + 1) (h3 : 0 ≤ a) (h4 : 0 ≤ c - d) (h5 : 0 ≤ -a - c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 0]]
    ![![0, 1, 0, 0, -1, 0], ![1, -1, 1, 0, 0, 0], ![-1, 0, -1, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0], ![-1, 0, -1, 1, 1, 0]] ![3360, 6155, 5066, 1065, -429]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex78 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a - b + c - 1) (h2 : 0 ≤ -c + 1) (h3 : 0 ≤ -a + 1) (h4 : 0 ≤ c - d) (h5 : 0 ≤ -c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-2, 2, -1, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 1, 0, 1, 0]]
    ![![0, 1, 0, 0, -1, 0], ![1, -1, 1, 0, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, 0, 0, 1], ![0, 0, 1, -1, 0, 0], ![0, 0, -1, 1, 1, 0]] ![386, 12586, 1844, 8487, -555]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex79 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a - b + c - 1) (h2 : 0 ≤ -c + 1) (h3 : 0 ≤ -a - d + 1) (h4 : 0 ≤ d) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, -1], ![-2, 2, -1, 1, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, -1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1]]
    ![![0, 1, 0, 0, -1, 0], ![1, -1, 1, 0, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, -1, 0, 1], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0]] ![-2590, 12237, -2370, 5607, -5168]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex80 (a b c d e : ℝ)
    (h0 : 0 ≤ a - b + c) (h1 : 0 ≤ -a + b - d - e + 1) (h2 : 0 ≤ -c + d) (h3 : 0 ≤ a) (h4 : 0 ≤ -a + b) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![1, 0, 0, 0, 0]]
    ![![1, -1, 1, 0, 0, 0], ![-1, 1, 0, -1, -1, 1], ![0, 0, -1, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![4453, 6088, 4328, 1205, 514]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex81 (a b c d e : ℝ)
    (h0 : 0 ≤ c) (h1 : 0 ≤ -d - e + 1) (h2 : 0 ≤ -c + d) (h3 : 0 ≤ b) (h4 : 0 ≤ a - b) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0], ![1, 0, 0, 0, 0]]
    ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, -1, 1], ![0, 0, -1, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0], ![-1, 0, 0, 0, 1, 0]] ![4453, 6088, 2027, 3011, 1917]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex82 (a b c d e : ℝ)
    (h0 : 0 ≤ a - b + c - 1) (h1 : 0 ≤ b - d - e + 1) (h2 : 0 ≤ -c + d) (h3 : 0 ≤ -a + 1) (h4 : 0 ≤ b) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 2, -1, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![0, 1, -1, 1, 0]]
    ![![1, -1, 1, 0, 0, -1], ![0, 1, 0, -1, -1, 1], ![0, 0, -1, 1, 0, 0], ![-1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![1478, 12519, 1106, 8627, 388]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex83 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - 1) (h1 : 0 ≤ -d - e + 1) (h2 : 0 ≤ b - c + d - 1) (h3 : 0 ≤ -a + 1) (h4 : 0 ≤ -b + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-1, 0, 0, 1, 0], ![-1, 0, 0, 1, 1], ![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![0, 0, 0, 1, 0]]
    ![![1, 0, 1, 0, 0, -1], ![0, 0, 0, -1, -1, 1], ![0, 1, -1, 1, 0, -1], ![-1, 0, 0, 0, 0, 1], ![0, -1, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-395, 10975, 7096, 7051, 2841]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex84 (a b c d e : ℝ)
    (h0 : 0 ≤ c) (h1 : 0 ≤ -d - e + 1) (h2 : 0 ≤ b - c + d - 1) (h3 : 0 ≤ -b + 1) (h4 : 0 ≤ a) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![0, -1, 1, 0, 0], ![0, -1, 1, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![1, -1, 1, 0, 0]]
    ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, -1, 1], ![0, 1, -1, 1, 0, -1], ![0, -1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 1, 0]] ![2579, 4544, 10318, 2228, 3136]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex85 (a b c d e : ℝ)
    (h0 : 0 ≤ a - b + c) (h1 : 0 ≤ -a + b - c - e + 1) (h2 : 0 ≤ a) (h3 : 0 ≤ c - d) (h4 : 0 ≤ -a + b - c + d) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 0], ![1, 0, 0, 0, 0]]
    ![![1, -1, 1, 0, 0, 0], ![-1, 1, -1, 0, -1, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0], ![-1, 1, -1, 1, 0, 0], ![0, -1, 0, 0, 1, 0]] ![4453, 6088, 4328, 1205, -327]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex86 (a b c d e : ℝ)
    (h0 : 0 ≤ d) (h1 : 0 ≤ -d - e + 1) (h2 : 0 ≤ b - c + d) (h3 : 0 ≤ c - d) (h4 : 0 ≤ a - b + c - d) (h5 : 0 ≤ -a - c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0], ![1, 0, 0, 0, 0]]
    ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, -1, -1, 1], ![0, 1, -1, 1, 0, 0], ![0, 0, 1, -1, 0, 0], ![1, -1, 1, -1, 0, 0], ![-1, 0, -1, 1, 1, 0]] ![4453, 6088, 2027, 3011, -1636]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex87 (a b c d e : ℝ)
    (h0 : 0 ≤ a - b + c - 1) (h1 : 0 ≤ b - c - e + 1) (h2 : 0 ≤ -a + 1) (h3 : 0 ≤ c - d) (h4 : 0 ≤ b - c + d) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 2, -1, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 1, 0, 1, 0], ![0, 1, -1, 1, 0]]
    ![![1, -1, 1, 0, 0, -1], ![0, 1, -1, 0, -1, 1], ![-1, 0, 0, 0, 0, 1], ![0, 0, 1, -1, 0, 0], ![0, 1, -1, 1, 0, 0], ![0, -1, 0, 0, 1, 0]] ![1478, 12519, 1106, 8627, -453]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex88 (a b c d e : ℝ)
    (h0 : 0 ≤ a + d - 1) (h1 : 0 ≤ -d - e + 1) (h2 : 0 ≤ -a + 1) (h3 : 0 ≤ b) (h4 : 0 ≤ -b + c - d) (h5 : 0 ≤ -c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 2, -1, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 2, -1, 1, -1], ![0, 1, -1, 1, 0]]
    ![![1, 0, 0, 1, 0, -1], ![0, 0, 0, -1, -1, 1], ![-1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0], ![0, -1, 1, -1, 0, 0], ![0, 0, -1, 1, 1, 0]] ![1478, 12519, -3187, 7148, -3210]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex89 (a b c d e : ℝ)
    (h0 : 0 ≤ a + c - 1) (h1 : 0 ≤ -d - e + 1) (h2 : 0 ≤ -a + b - c + d) (h3 : 0 ≤ -c + d) (h4 : 0 ≤ -b + c - d + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, 0], ![-1, 0, 0, 1, 0], ![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![0, 0, 0, 1, 0]]
    ![![1, 0, 1, 0, 0, -1], ![0, 0, 0, -1, -1, 1], ![-1, 1, -1, 1, 0, 0], ![0, 0, -1, 1, 0, 0], ![0, -1, 1, -1, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-395, 10975, 5104, 6365, 1562]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

end LeapsInBounds.Proofs.ChromaticFive132
