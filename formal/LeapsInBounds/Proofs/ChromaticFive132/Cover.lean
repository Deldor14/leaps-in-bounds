module

public import LeapsInBounds.Proofs.ChromaticFive132.Simplex

import LeapsInBounds.Proofs.ChromaticFive132.Block0
import LeapsInBounds.Proofs.ChromaticFive132.Block1
import LeapsInBounds.Proofs.ChromaticFive132.Block2
import LeapsInBounds.Proofs.ChromaticFive132.Block3
import LeapsInBounds.Proofs.ChromaticFive132.Block4
import LeapsInBounds.Proofs.ChromaticFive132.Block5
import LeapsInBounds.Proofs.ChromaticFive132.Block6
import LeapsInBounds.Proofs.ChromaticFive132.Block7

/-! # Exact covering certificates for the five-dimensional fundamental cube

Each simplex lists its six lattice vertices, barycentric forms, and an
integer point within 8800 of every vertex. The common simplex lemma
then covers its entire convex hull by the six balls.
-/

namespace LeapsInBounds.Proofs.ChromaticFive132

private theorem cube_cover (a b c d e : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    ∃ i : Site, dist (cubePoint a b c d e) (center i) ≤ 8800 := by
  rcases le_total 0 (c - d) with h0 | h0
  · rcases le_total 0 (b - e) with h1 | h1
    · rcases le_total 0 (a + d - 1) with h2 | h2
      · rcases le_total 0 (c - d - e) with h3 | h3
        · rcases le_total 0 (a - b + c - 1) with h4 | h4
          · rcases le_total 0 (b - c + d) with h5 | h5
            · apply simplex9 <;> linarith
            · apply simplex69 <;> linarith
          · rcases le_total 0 (a - b) with h5 | h5
            · apply simplex14 <;> linarith
            · apply simplex11 <;> linarith
        · rcases le_total 0 (a - b) with h4 | h4
          · rcases le_total 0 (a - b + d + e - 1) with h5 | h5
            · rcases le_total 0 (a - b + c - 1) with h6 | h6
              · apply simplex78 <;> linarith
              · apply simplex119 <;> linarith
            · apply simplex95 <;> linarith
          · rcases le_total 0 (d + e - 1) with h5 | h5
            · rcases le_total 0 (a - e) with h6 | h6
              · apply simplex114 <;> linarith
              · apply simplex71 <;> linarith
            · apply simplex90 <;> linarith
      · rcases le_total 0 (a + c - 1) with h3 | h3
        · rcases le_total 0 (b + d - 1) with h4 | h4
          · rcases le_total 0 (a - e) with h5 | h5
            · rcases le_total 0 (a + c - e - 1) with h6 | h6
              · apply simplex101 <;> linarith
              · apply simplex37 <;> linarith
            · rcases le_total 0 (d + e - 1) with h6 | h6
              · apply simplex73 <;> linarith
              · apply simplex7 <;> linarith
          · rcases le_total 0 (b - c + d) with h5 | h5
            · rcases le_total 0 (a + c - e - 1) with h6 | h6
              · apply simplex103 <;> linarith
              · rcases le_total 0 (a + b + d - e - 1) with h7 | h7
                · apply simplex44 <;> linarith
                · apply simplex64 <;> linarith
            · rcases le_total 0 (a - b + c - 1) with h6 | h6
              · apply simplex79 <;> linarith
              · rcases le_total 0 (a + c - e - 1) with h7 | h7
                · apply simplex112 <;> linarith
                · apply simplex60 <;> linarith
        · rcases le_total 0 (a - b + c) with h4 | h4
          · rcases le_total 0 (a - b + c - d) with h5 | h5
            · rcases le_total 0 (b - c + d - e) with h6 | h6
              · apply simplex45 <;> linarith
              · rcases le_total 0 (b - c + d) with h7 | h7
                · apply simplex65 <;> linarith
                · apply simplex61 <;> linarith
            · rcases le_total 0 (a - e) with h6 | h6
              · apply simplex38 <;> linarith
              · rcases le_total 0 (a + c - d - e) with h7 | h7
                · apply simplex8 <;> linarith
                · apply simplex77 <;> linarith
          · rcases le_total 0 (a + c - d - e) with h5 | h5
            · rcases le_total 0 (a - e) with h6 | h6
              · apply simplex40 <;> linarith
              · apply simplex13 <;> linarith
            · rcases le_total 0 (b - d - e) with h6 | h6
              · apply simplex94 <;> linarith
              · apply simplex118 <;> linarith
    · rcases le_total 0 (b - c + d) with h2 | h2
      · rcases le_total 0 (a + d - 1) with h3 | h3
        · rcases le_total 0 (a - b + c - 1) with h4 | h4
          · rcases le_total 0 (b - c - e + 1) with h5 | h5
            · apply simplex87 <;> linarith
            · rcases le_total 0 (a - e) with h6 | h6
              · apply simplex110 <;> linarith
              · apply simplex17 <;> linarith
          · rcases le_total 0 (a - b) with h5 | h5
            · rcases le_total 0 (a - e) with h6 | h6
              · apply simplex51 <;> linarith
              · apply simplex19 <;> linarith
            · apply simplex18 <;> linarith
        · rcases le_total 0 (a + c - 1) with h4 | h4
          · rcases le_total 0 (d + e - 1) with h5 | h5
            · rcases le_total 0 (b + d - 1) with h6 | h6
              · apply simplex28 <;> linarith
              · apply simplex29 <;> linarith
            · apply simplex52 <;> linarith
          · rcases le_total 0 (a - b + c - d) with h5 | h5
            · rcases le_total 0 (d + e - 1) with h6 | h6
              · apply simplex108 <;> linarith
              · rcases le_total 0 (a + c - d - e) with h7 | h7
                · apply simplex57 <;> linarith
                · apply simplex86 <;> linarith
            · rcases le_total 0 (a - b + c) with h6 | h6
              · rcases le_total 0 (a - b + c + e - 1) with h7 | h7
                · apply simplex107 <;> linarith
                · apply simplex85 <;> linarith
              · apply simplex31 <;> linarith
      · rcases le_total 0 (a - b + c - 1) with h3 | h3
        · rcases le_total 0 (a + d - 1) with h4 | h4
          · rcases le_total 0 (d + e - 1) with h5 | h5
            · rcases le_total 0 (a - e) with h6 | h6
              · apply simplex111 <;> linarith
              · apply simplex25 <;> linarith
            · rcases le_total 0 (c - d - e) with h6 | h6
              · apply simplex10 <;> linarith
              · apply simplex88 <;> linarith
          · rcases le_total 0 (a - e) with h5 | h5
            · rcases le_total 0 (a + c - e - 1) with h6 | h6
              · apply simplex100 <;> linarith
              · apply simplex35 <;> linarith
            · rcases le_total 0 (d + e - 1) with h6 | h6
              · apply simplex27 <;> linarith
              · apply simplex1 <;> linarith
        · rcases le_total 0 (a + c - 1) with h4 | h4
          · rcases le_total 0 (d + e - 1) with h5 | h5
            · apply simplex30 <;> linarith
            · rcases le_total 0 (b - c - e + 1) with h6 | h6
              · apply simplex36 <;> linarith
              · apply simplex2 <;> linarith
          · rcases le_total 0 (a + c - d - e) with h5 | h5
            · rcases le_total 0 (a + b - e) with h6 | h6
              · apply simplex39 <;> linarith
              · apply simplex12 <;> linarith
            · rcases le_total 0 (d + e - 1) with h6 | h6
              · apply simplex115 <;> linarith
              · apply simplex91 <;> linarith
  · rcases le_total 0 (b - e) with h1 | h1
    · rcases le_total 0 (b - c + d - 1) with h2 | h2
      · rcases le_total 0 (a - b + c) with h3 | h3
        · rcases le_total 0 (a + c - 1) with h4 | h4
          · rcases le_total 0 (a + c - d - e) with h5 | h5
            · rcases le_total 0 (d + e - 1) with h6 | h6
              · apply simplex104 <;> linarith
              · apply simplex83 <;> linarith
            · rcases le_total 0 (a + b - e - 1) with h6 | h6
              · apply simplex46 <;> linarith
              · apply simplex66 <;> linarith
          · rcases le_total 0 (d + e - 1) with h5 | h5
            · rcases le_total 0 (b - c - e) with h6 | h6
              · apply simplex47 <;> linarith
              · apply simplex67 <;> linarith
            · apply simplex4 <;> linarith
        · rcases le_total 0 (a + d - 1) with h4 | h4
          · rcases le_total 0 (a - e) with h5 | h5
            · rcases le_total 0 (d + e - 1) with h6 | h6
              · apply simplex50 <;> linarith
              · apply simplex6 <;> linarith
            · rcases le_total 0 (a + c - e) with h6 | h6
              · apply simplex105 <;> linarith
              · apply simplex70 <;> linarith
          · rcases le_total 0 (d + e - 1) with h5 | h5
            · rcases le_total 0 (c - d - e + 1) with h6 | h6
              · apply simplex106 <;> linarith
              · apply simplex72 <;> linarith
            · rcases le_total 0 (a - e) with h6 | h6
              · apply simplex56 <;> linarith
              · apply simplex84 <;> linarith
      · rcases le_total 0 (a + d - 1) with h3 | h3
        · rcases le_total 0 (a + c - 1) with h4 | h4
          · rcases le_total 0 (a - b + c - d) with h5 | h5
            · rcases le_total 0 (a - b + c - 1) with h6 | h6
              · apply simplex76 <;> linarith
              · rcases le_total 0 (a - b + c + e - 1) with h7 | h7
                · apply simplex117 <;> linarith
                · apply simplex93 <;> linarith
            · rcases le_total 0 (d + e - 1) with h6 | h6
              · rcases le_total 0 (a + c - d - e) with h7 | h7
                · apply simplex113 <;> linarith
                · apply simplex62 <;> linarith
              · apply simplex89 <;> linarith
          · rcases le_total 0 (d + e - 1) with h5 | h5
            · apply simplex63 <;> linarith
            · rcases le_total 0 (b + d - 1) with h6 | h6
              · apply simplex53 <;> linarith
              · apply simplex68 <;> linarith
        · rcases le_total 0 (a - b + c) with h4 | h4
          · rcases le_total 0 (a - b) with h5 | h5
            · apply simplex74 <;> linarith
            · rcases le_total 0 (a - e) with h6 | h6
              · apply simplex54 <;> linarith
              · apply simplex75 <;> linarith
          · rcases le_total 0 (b - c - e) with h5 | h5
            · rcases le_total 0 (a - e) with h6 | h6
              · apply simplex58 <;> linarith
              · apply simplex92 <;> linarith
            · apply simplex116 <;> linarith
    · rcases le_total 0 (a + d - 1) with h2 | h2
      · rcases le_total 0 (a + c - 1) with h3 | h3
        · rcases le_total 0 (a - b + c - 1) with h4 | h4
          · rcases le_total 0 (a + c - d - e) with h5 | h5
            · rcases le_total 0 (b - d - e + 1) with h6 | h6
              · apply simplex82 <;> linarith
              · apply simplex102 <;> linarith
            · rcases le_total 0 (a - e) with h6 | h6
              · apply simplex41 <;> linarith
              · apply simplex32 <;> linarith
          · rcases le_total 0 (a - b + c - d) with h5 | h5
            · rcases le_total 0 (a - e) with h6 | h6
              · rcases le_total 0 (a + c - d - e) with h7 | h7
                · apply simplex3 <;> linarith
                · apply simplex43 <;> linarith
              · apply simplex34 <;> linarith
            · rcases le_total 0 (b - c + d - e) with h6 | h6
              · rcases le_total 0 (b - c + d - 1) with h7 | h7
                · apply simplex59 <;> linarith
                · apply simplex42 <;> linarith
              · apply simplex33 <;> linarith
        · rcases le_total 0 (b + d - 1) with h4 | h4
          · rcases le_total 0 (b - c + d - 1) with h5 | h5
            · rcases le_total 0 (a - b + c) with h6 | h6
              · rcases le_total 0 (a + c - e) with h7 | h7
                · apply simplex109 <;> linarith
                · apply simplex15 <;> linarith
              · apply simplex16 <;> linarith
            · rcases le_total 0 (a + c - e) with h6 | h6
              · rcases le_total 0 (a + b + d - e - 1) with h7 | h7
                · apply simplex48 <;> linarith
                · apply simplex96 <;> linarith
              · apply simplex20 <;> linarith
          · rcases le_total 0 (a - e) with h5 | h5
            · rcases le_total 0 (d + e - 1) with h6 | h6
              · apply simplex49 <;> linarith
              · apply simplex5 <;> linarith
            · rcases le_total 0 (a + c - e) with h6 | h6
              · apply simplex98 <;> linarith
              · apply simplex24 <;> linarith
      · rcases le_total 0 (c - d - e + 1) with h3 | h3
        · rcases le_total 0 (a - b) with h4 | h4
          · rcases le_total 0 (d + e - 1) with h5 | h5
            · apply simplex99 <;> linarith
            · rcases le_total 0 (a - e) with h6 | h6
              · apply simplex55 <;> linarith
              · apply simplex81 <;> linarith
          · rcases le_total 0 (a - b + d + e - 1) with h5 | h5
            · apply simplex97 <;> linarith
            · rcases le_total 0 (a - b + c) with h6 | h6
              · apply simplex80 <;> linarith
              · apply simplex0 <;> linarith
        · rcases le_total 0 (a - b + c) with h4 | h4
          · rcases le_total 0 (a - b) with h5 | h5
            · apply simplex26 <;> linarith
            · apply simplex21 <;> linarith
          · rcases le_total 0 (b - c + d - 1) with h5 | h5
            · apply simplex22 <;> linarith
            · apply simplex23 <;> linarith

public theorem covering (p : E) : ∃ i : Site, dist p (center i) ≤ 8800 := by
  let k : Site := fun j => ⌊cubeCoord p j⌋
  let x (j : Fin 5) := cubeCoord p j - (k j : ℝ)
  have lo (j) : 0 ≤ x j := sub_nonneg.mpr (Int.floor_le _)
  have hi (j) : x j ≤ 1 := (Int.fract_lt_one (cubeCoord p j)).le
  obtain ⟨i,h⟩ := cube_cover (x 0) (x 1) (x 2) (x 3) (x 4)
    (lo _) (hi _) (lo _) (hi _) (lo _) (hi _) (lo _) (hi _) (lo _) (hi _)
  have shift : cubePoint (x 0) (x 1) (x 2) (x 3) (x 4) + center (cubeSite k) = p := by
    calc
      _ = cubePoint (cubeCoord p 0) (cubeCoord p 1) (cubeCoord p 2) (cubeCoord p 3) (cubeCoord p 4) := by
        ext j
        fin_cases j <;> simp [x,center,basis,cubeSite,cubePoint] <;> ring
      _ = p := cube_inverse p
  refine ⟨i+cubeSite k,?_⟩
  rw [center_add,← shift,dist_add_right]
  exact h

end LeapsInBounds.Proofs.ChromaticFive132
