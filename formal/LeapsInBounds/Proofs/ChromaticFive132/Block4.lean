module

public import LeapsInBounds.Proofs.ChromaticFive132.Simplex

/-! # Exact covering certificates for the five-dimensional fundamental cube

Each simplex lists its six lattice vertices, barycentric forms, and an
integer point within 8800 of every vertex. The common simplex lemma
then covers its entire convex hull by the six balls.
-/

namespace LeapsInBounds.Proofs.ChromaticFive132

public theorem simplex60 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -c + 1) (h2 : 0 ≤ -b + c - d) (h3 : 0 ≤ d) (h4 : 0 ≤ a + c - 1) (h5 : 0 ≤ -a - c + e + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, -1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 1, 0, -1]]
    ![![0, 1, 0, 0, -1, 0], ![0, 0, -1, 0, 0, 1], ![0, -1, 1, -1, 0, 0], ![0, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, -1], ![-1, 0, -1, 0, 1, 1]] ![386, 6934, 1017, 4428, -4704]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex61 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a) (h2 : 0 ≤ -b + c - d) (h3 : 0 ≤ d) (h4 : 0 ≤ -a - c + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, -1], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 1, 0, -1]]
    ![![0, 1, 0, 0, -1, 0], ![1, 0, 0, 0, 0, 0], ![0, -1, 1, -1, 0, 0], ![0, 0, 0, 1, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![386, 6338, 930, 4000, -4298]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex62 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -c + d) (h2 : 0 ≤ -b + c - d + 1) (h3 : 0 ≤ a + c - 1) (h4 : 0 ≤ -d + 1) (h5 : 0 ≤ -a - c + d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0]]
    ![![0, 1, 0, 0, -1, 0], ![0, 0, -1, 1, 0, 0], ![0, -1, 1, -1, 0, 1], ![1, 0, 1, 0, 0, -1], ![0, 0, 0, -1, 0, 1], ![-1, 0, -1, 1, 1, 0]] ![3360, 11292, 5816, 4753, 3340]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex63 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a + d - 1) (h2 : 0 ≤ -b + c - d + 1) (h3 : 0 ≤ -a - c + 1) (h4 : 0 ≤ -d + 1) (h5 : 0 ≤ d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0]]
    ![![0, 1, 0, 0, -1, 0], ![1, 0, 0, 1, 0, -1], ![0, -1, 1, -1, 0, 1], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, -1, 0, 1], ![0, 0, 0, 1, 1, -1]] ![3360, 10696, 5729, 4325, 3745]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex64 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -b - d + 1) (h2 : 0 ≤ d) (h3 : 0 ≤ a + c - 1) (h4 : 0 ≤ b - c + d) (h5 : 0 ≤ -a - b - d + e + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1]]
    ![![0, 1, 0, 0, -1, 0], ![0, -1, 0, -1, 0, 1], ![0, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, -1], ![0, 1, -1, 1, 0, 0], ![-1, -1, 0, -1, 1, 1]] ![386, 6934, 2350, 4888, -3847]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex65 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a - b + c - d) (h2 : 0 ≤ d) (h3 : 0 ≤ -a - c + 1) (h4 : 0 ≤ b - c + d) (h5 : 0 ≤ -b + c - d + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, -1], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1]]
    ![![0, 1, 0, 0, -1, 0], ![1, -1, 1, -1, 0, 0], ![0, 0, 0, 1, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 1, -1, 1, 0, 0], ![0, -1, 1, -1, 1, 0]] ![386, 6338, 2263, 4460, -3442]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex66 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -b + 1) (h2 : 0 ≤ a + c - 1) (h3 : 0 ≤ -d + 1) (h4 : 0 ≤ b - c + d - 1) (h5 : 0 ≤ -a - b + e + 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1], ![0, 0, 1, 0, 0]]
    ![![0, 1, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, 1, 0, 0, -1], ![0, 0, 0, -1, 0, 1], ![0, 1, -1, 1, 0, -1], ![-1, -1, 0, 0, 1, 1]] ![3360, 11292, 7150, 5213, 4196]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex67 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a - b + c) (h2 : 0 ≤ -a - c + 1) (h3 : 0 ≤ -d + 1) (h4 : 0 ≤ b - c + d - 1) (h5 : 0 ≤ -b + c + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![-1, 1, -1, 1, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1], ![0, 0, 1, 0, 0]]
    ![![0, 1, 0, 0, -1, 0], ![1, -1, 1, 0, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, -1, 0, 1], ![0, 1, -1, 1, 0, -1], ![0, -1, 1, 0, 1, 0]] ![3360, 10696, 7063, 4785, 4602]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex68 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -b - d + 1) (h2 : 0 ≤ a + d - 1) (h3 : 0 ≤ c) (h4 : 0 ≤ -a - c + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, -1, 1, 1], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0]]
    ![![0, 1, 0, 0, -1, 0], ![0, -1, 0, -1, 0, 1], ![1, 0, 0, 1, 0, -1], ![0, 0, 1, 0, 0, 0], ![-1, 0, -1, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-396, 6919, 2868, 4742, 3386]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex69 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -b + c - d) (h2 : 0 ≤ a + d - 1) (h3 : 0 ≤ -c + 1) (h4 : 0 ≤ -a + 1) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-2, 1, 0, 1, -1], ![-2, 2, -1, 1, -1], ![-2, 2, -1, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1]]
    ![![0, 1, 0, 0, -1, 0], ![0, -1, 1, -1, 0, 0], ![1, 0, 0, 1, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]] ![-2590, 12769, -2292, 5990, -4777]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex70 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -b + 1) (h2 : 0 ≤ -d + 1) (h3 : 0 ≤ a + d - 1) (h4 : 0 ≤ c) (h5 : 0 ≤ -a - c + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, -1, 1, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 1], ![0, 0, 1, 0, 0], ![1, -1, 1, 0, 1]]
    ![![0, 1, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 1], ![0, 0, 0, -1, 0, 1], ![1, 0, 0, 1, 0, -1], ![0, 0, 1, 0, 0, 0], ![-1, 0, -1, 0, 1, 0]] ![5554, 5442, 10977, 3506, 4993]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex71 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -b + 1) (h2 : 0 ≤ c - d) (h3 : 0 ≤ a + d - 1) (h4 : 0 ≤ -c + 1) (h5 : 0 ≤ -a + e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![-1, 1, 0, 1, 0], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0]]
    ![![0, 1, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 1], ![0, 0, 1, -1, 0, 0], ![1, 0, 0, 1, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, 0, 1, 0]] ![3360, 11292, 5816, 4753, -3169]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex72 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -b + 1) (h2 : 0 ≤ a) (h3 : 0 ≤ c) (h4 : 0 ≤ -a - d + 1) (h5 : 0 ≤ -c + d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![0, -1, 1, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![1, -1, 1, 0, 0], ![1, -1, 1, 0, 1]]
    ![![0, 1, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, 0, -1, 1, 1, -1]] ![5554, 4909, 10899, 3124, 4603]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex73 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ -b + 1) (h2 : 0 ≤ a + c - 1) (h3 : 0 ≤ -c + 1) (h4 : 0 ≤ -a - d + 1) (h5 : 0 ≤ d + e - 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 1, 0, 0], ![-1, 1, 0, 0, 0], ![-1, 1, 0, 1, -1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 0]]
    ![![0, 1, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, 1, 0, 0, -1], ![0, 0, -1, 0, 0, 1], ![-1, 0, 0, -1, 0, 1], ![0, 0, 0, 1, 1, -1]] ![3360, 10759, 5739, 4371, -3560]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

public theorem simplex74 (a b c d e : ℝ)
    (h0 : 0 ≤ b - e) (h1 : 0 ≤ a - b) (h2 : 0 ≤ c) (h3 : 0 ≤ -a - d + 1) (h4 : 0 ≤ -c + d) (h5 : 0 ≤ e) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  apply checked_simplex ![![-1, 0, 0, 1, 0], ![-1, 1, -1, 1, 0], ![-1, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0]]
    ![![0, 1, 0, 0, -1, 0], ![1, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![-1, 0, 0, -1, 0, 1], ![0, 0, -1, 1, 0, 0], ![0, 0, 0, 0, 1, 0]] ![-396, 6386, 2790, 4360, 2995]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![a,b,c,d,e]
  intro j
  fin_cases j <;> norm_num [affine] <;> linarith

end LeapsInBounds.Proofs.ChromaticFive132
