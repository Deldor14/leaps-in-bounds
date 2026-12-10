module

public import LeapsInBounds.Proofs.ChromaticFive132.Simplex

/-! # Exact covering certificates for the five-dimensional fundamental cube

Each simplex lists its six lattice vertices, barycentric forms, and an
integer point within 8800 of every vertex. The common simplex lemma
then covers its entire convex hull by the six balls.
-/

namespace LeapsInBounds.Proofs.ChromaticFive132

public theorem simplex15 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ -d + 1) (h2 : 0 ≤ b - c + d - 1) (h3 : 0 ≤ c) (h4 : 0 ≤ a - b + c) (h5 : 0 ≤ -a - c + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1], ![0, 0, 1, 0, 0], ![0, 1, -1, 1, 1], ![1, 0, 0, 0, 1]]
    ![![0, 0, 0, 0, -1, 1], ![0, 0, 0, -1, 0, 1], ![0, 1, -1, 1, 0, -1], ![0, 0, 1, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![-1, 0, -1, 0, 1, 0]] ![7428, 8355, 6521, 4669, 5057]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex16 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ -d + 1) (h2 : 0 ≤ a + d - 1) (h3 : 0 ≤ c) (h4 : 0 ≤ -a + b - c) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1], ![0, 0, 1, 0, 0], ![1, -1, 1, 0, 1], ![1, 0, 0, 0, 1]]
    ![![0, 0, 0, 0, -1, 1], ![0, 0, 0, -1, 0, 1], ![1, 0, 0, 1, 0, -1], ![0, 0, 1, 0, 0, 0], ![-1, 1, -1, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![7428, 5326, 9712, 3746, 5168]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex17 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ c - d) (h2 : 0 ≤ b - c + d) (h3 : 0 ≤ a - b + c - 1) (h4 : 0 ≤ -c + 1) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 1, 0, 1, 0], ![-1, 2, -1, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![0, 0, 1, -1, 0, 0], ![0, 1, -1, 1, 0, 0], ![1, -1, 1, 0, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, 0, 1, 0]] ![5234, 12836, 1160, 6789, -2054]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex18 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ c - d) (h2 : 0 ≤ a + d - 1) (h3 : 0 ≤ -c + 1) (h4 : 0 ≤ -a + b) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![0, 0, 1, -1, 0, 0], ![1, 0, 0, 1, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 1, 0, 0, 0, 0], ![0, -1, 0, 0, 1, 0]] ![5234, 11177, 4552, 4993, -2995]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex19 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ c - d) (h2 : 0 ≤ a + d - 1) (h3 : 0 ≤ -a + b - c + 1) (h4 : 0 ≤ a - b) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![0, 0, 1, -1, 0, 0], ![1, 0, 0, 1, 0, -1], ![-1, 1, -1, 0, 0, 1], ![1, -1, 0, 0, 0, 0], ![-1, 0, 0, 0, 1, 0]] ![5234, 11177, 2909, 6283, -1993]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex20 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ -d + 1) (h2 : 0 ≤ b + d - 1) (h3 : 0 ≤ a + d - 1) (h4 : 0 ≤ -b + c - d + 1) (h5 : 0 ≤ -a - c + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, -1, 1, 1], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 1]]
    ![![0, 0, 0, 0, -1, 1], ![0, 0, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1], ![1, 0, 0, 1, 0, -1], ![0, -1, 1, -1, 0, 1], ![-1, 0, -1, 0, 1, 0]] ![7428, 8355, 4529, 3982, 3778]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex21 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ a) (h2 : 0 ≤ -a + b) (h3 : 0 ≤ a - b + c) (h4 : 0 ≤ -a - d + 1) (h5 : 0 ≤ -c + d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 1]]
    ![![0, 0, 0, 0, -1, 1], ![1, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0], ![1, -1, 1, 0, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, 0, -1, 1, 1, -1]] ![7428, 6453, 4251, 2617, 2382]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex22 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ a) (h2 : 0 ≤ c) (h3 : 0 ≤ -a - d + 1) (h4 : 0 ≤ b - c + d - 1) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![1, -1, 1, 0, 0], ![1, -1, 1, 0, 1], ![1, 0, 0, 0, 1]]
    ![![0, 0, 0, 0, -1, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, 1, -1, 1, 0, -1], ![0, -1, 0, 0, 1, 0]] ![7428, 4794, 9634, 3363, 4777]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex23 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ a) (h2 : 0 ≤ c) (h3 : 0 ≤ -a + b - c) (h4 : 0 ≤ -b + c - d + 1) (h5 : 0 ≤ -c + d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![1, -1, 1, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 1]]
    ![![0, 0, 0, 0, -1, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![-1, 1, -1, 0, 0, 0], ![0, -1, 1, -1, 0, 1], ![0, 0, -1, 1, 1, -1]] ![7428, 4794, 5999, 2111, 2443]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex24 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ b) (h2 : 0 ≤ -b - d + 1) (h3 : 0 ≤ a + d - 1) (h4 : 0 ≤ c) (h5 : 0 ≤ -a - c + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, -1, 1, 1], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 1]]
    ![![0, 0, 0, 0, -1, 1], ![0, 1, 0, 0, 0, 0], ![0, -1, 0, -1, 0, 1], ![1, 0, 0, 1, 0, -1], ![0, 0, 1, 0, 0, 0], ![-1, 0, -1, 0, 1, 0]] ![7428, 6986, 2686, 4289, 3775]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex25 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ b) (h2 : 0 ≤ -b + c - d) (h3 : 0 ≤ a + d - 1) (h4 : 0 ≤ -c + 1) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 2, -1, 1, -1], ![-1, 2, -1, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![0, 1, 0, 0, 0, 0], ![0, -1, 1, -1, 0, 0], ![1, 0, 0, 1, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, 0, 1, 0]] ![5234, 12836, -2475, 5536, -4388]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex26 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ b) (h2 : 0 ≤ a - b) (h3 : 0 ≤ c) (h4 : 0 ≤ -a - d + 1) (h5 : 0 ≤ -c + d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 1]]
    ![![0, 0, 0, 0, -1, 1], ![0, 1, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, 0, -1, 1, 1, -1]] ![7428, 6453, 2608, 3907, 3384]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex27 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ b) (h2 : 0 ≤ a - b + c - 1) (h3 : 0 ≤ -c + 1) (h4 : 0 ≤ -a - d + 1) (h5 : 0 ≤ d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 2, -1, 1, -1], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, -1], ![0, 1, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![0, 1, 0, 0, 0, 0], ![1, -1, 1, 0, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, -1, 0, 1], ![0, 0, 0, 1, 1, -1]] ![5234, 12303, -2553, 5154, -4779]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex28 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ a + c - 1) (h2 : 0 ≤ -c + 1) (h3 : 0 ≤ -a - d + 1) (h4 : 0 ≤ b + d - 1) (h5 : 0 ≤ -b + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![1, 0, 1, 0, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1], ![0, -1, 0, 0, 1, 0]] ![5234, 10644, 4474, 4611, -3386]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex29 (a b c d e : ℝ)
    (h0 : 0 ≤ -e + 1) (h1 : 0 ≤ a + c - 1) (h2 : 0 ≤ b - c + d) (h3 : 0 ≤ -a - d + 1) (h4 : 0 ≤ -b - d + 1) (h5 : 0 ≤ d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 1, -1, 1, 0], ![0, 1, 0, 0, 0]]
    ![![0, 0, 0, 0, -1, 1], ![1, 0, 1, 0, 0, -1], ![0, 1, -1, 1, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, -1, 0, -1, 0, 1], ![0, 0, 0, 1, 1, -1]] ![5234, 9275, 2631, 4917, -3389]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

end LeapsInBounds.Proofs.ChromaticFive132
