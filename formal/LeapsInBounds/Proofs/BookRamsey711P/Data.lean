module

public import LeapsInBounds.Proofs.BookRamseyGen.Merged
public import LeapsInBounds.Proofs.BookRamsey711P.Cell

/-! # R(B_7, B_11) <= 37: certificate data

Parametric merged leaves (multipliers are integer polynomials in the class sizes), and single certificates.
Generated from the certificate data. -/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711P
open LeapsInBounds.Proofs.BookRamseyGen

/-- Parametric leaf 0: 61 histograms with 3 degree classes, 31 rows. -/
def monos0 : List (List ℕ) := [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [2, 0]]

def prows0 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 2 0 0 1, [(0, -3415655), (1, -222)]),
    (.page 0 2 0 1 1, [(0, 3415655), (1, 222)]),
    (.page 0 2 1 0 0, [(0, -173863), (1, -666)]),
    (.page 0 2 1 0 1, [(0, -2635325), (1, 7474)]),
    (.page 0 2 1 1 1, [(0, 5092680), (1, -12691)]),
    (.page 2 2 0 0 1, [(0, 3608684), (1, 16909)]),
    (.page 2 2 0 1 1, [(0, -2295813), (1, -10767)]),
    (.page 2 2 1 0 0, [(0, -846042), (1, -3071)]),
    (.page 2 2 1 0 1, [(0, 2134271), (1, 9953)]),
    (.page 2 2 1 1 1, [(0, -2924184), (1, -14652)]),
    (.rho 2, [(0, 6845000)]),
    (.triples 0 1 2, [(0, 135531), (1, 5106)]),
    (.wedge 0 0 0 2 1, [(0, 3588149), (1, 888)]),
    (.wedge 0 0 1 2 1, [(0, -3933137)]),
    (.wedge 0 1 0 2 1, [(1, 5772)]),
    (.wedge 0 2 0 2 1, [(0, -2497056), (1, -44992), (2, 251)]),
    (.wedge 0 2 1 2 1, [(0, 2476521), (2, 3116)]),
    (.wedge 1 0 0 2 1, [(0, 3407441), (1, 444)]),
    (.wedge 1 0 1 2 1, [(0, -3422500)]),
    (.wedge 1 2 0 2 1, [(0, -2980313), (1, -12987)]),
    (.wedge 1 2 1 2 1, [(0, 2924184), (1, 14652)]),
    (.wedge 2 0 0 1 0, [(0, 135531), (1, 5106)]),
    (.wedge 2 0 0 1 1, [(0, 143745), (1, 4884)]),
    (.wedge 2 0 0 2 1, [(0, 4228841), (2, 2864)]),
    (.wedge 2 0 1 1 0, [(0, 309394)]),
    (.wedge 2 0 1 1 1, [(0, -635216), (1, -8621)]),
    (.wedge 2 0 1 2 1, [(0, -4645017), (1, 27343), (2, -3116)]),
    (.wedge 2 1 0 2 1, [(0, 846042), (1, 3071)]),
    (.wedge 2 1 1 2 0, [(0, -628371), (1, -3885)]),
    (.wedge 2 2 0 2 1, [(0, -2761273), (1, -13838)]),
    (.wedge 2 2 1 2 1, [(0, 2924184), (1, 14652)])]

theorem no070 : NoHist vals [0, 0, 1, 4, 32, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 4, 32, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 4, 32, 0, 0]) (by decide +kernel)

theorem no071 : NoHist vals [0, 0, 1, 6, 30, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 6, 30, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 6, 30, 0, 0]) (by decide +kernel)

theorem no072 : NoHist vals [0, 0, 1, 8, 28, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 8, 28, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 8, 28, 0, 0]) (by decide +kernel)

theorem no073 : NoHist vals [0, 0, 1, 10, 26, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 10, 26, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 10, 26, 0, 0]) (by decide +kernel)

theorem no075 : NoHist vals [0, 0, 1, 12, 24, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 12, 24, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 12, 24, 0, 0]) (by decide +kernel)

theorem no077 : NoHist vals [0, 0, 1, 14, 22, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 14, 22, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 14, 22, 0, 0]) (by decide +kernel)

theorem no079 : NoHist vals [0, 0, 1, 16, 20, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 16, 20, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 16, 20, 0, 0]) (by decide +kernel)

theorem no082 : NoHist vals [0, 0, 1, 18, 18, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 18, 18, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 18, 18, 0, 0]) (by decide +kernel)

theorem no085 : NoHist vals [0, 0, 1, 20, 16, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 20, 16, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 20, 16, 0, 0]) (by decide +kernel)

theorem no088 : NoHist vals [0, 0, 1, 22, 14, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 22, 14, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 22, 14, 0, 0]) (by decide +kernel)

theorem no092 : NoHist vals [0, 0, 1, 24, 12, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 24, 12, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 24, 12, 0, 0]) (by decide +kernel)

theorem no097 : NoHist vals [0, 0, 1, 26, 10, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 26, 10, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 26, 10, 0, 0]) (by decide +kernel)

theorem no102 : NoHist vals [0, 0, 1, 28, 8, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 28, 8, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 28, 8, 0, 0]) (by decide +kernel)

theorem no107 : NoHist vals [0, 0, 1, 30, 6, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 30, 6, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 30, 6, 0, 0]) (by decide +kernel)

theorem no114 : NoHist vals [0, 0, 1, 32, 4, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 32, 4, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 32, 4, 0, 0]) (by decide +kernel)

theorem no120 : NoHist vals [0, 0, 1, 34, 2, 0, 0] :=
  noHist_of_mcert vals [0, 0, 1, 34, 2, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 1, 34, 2, 0, 0]) (by decide +kernel)

theorem no123 : NoHist vals [0, 0, 2, 8, 27, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 8, 27, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 8, 27, 0, 0]) (by decide +kernel)

theorem no124 : NoHist vals [0, 0, 2, 10, 25, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 10, 25, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 10, 25, 0, 0]) (by decide +kernel)

theorem no125 : NoHist vals [0, 0, 2, 12, 23, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 12, 23, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 12, 23, 0, 0]) (by decide +kernel)

theorem no126 : NoHist vals [0, 0, 2, 14, 21, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 14, 21, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 14, 21, 0, 0]) (by decide +kernel)

theorem no128 : NoHist vals [0, 0, 2, 16, 19, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 16, 19, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 16, 19, 0, 0]) (by decide +kernel)

theorem no130 : NoHist vals [0, 0, 2, 18, 17, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 18, 17, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 18, 17, 0, 0]) (by decide +kernel)

theorem no132 : NoHist vals [0, 0, 2, 20, 15, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 20, 15, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 20, 15, 0, 0]) (by decide +kernel)

theorem no135 : NoHist vals [0, 0, 2, 22, 13, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 22, 13, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 22, 13, 0, 0]) (by decide +kernel)

theorem no138 : NoHist vals [0, 0, 2, 24, 11, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 24, 11, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 24, 11, 0, 0]) (by decide +kernel)

theorem no141 : NoHist vals [0, 0, 2, 26, 9, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 26, 9, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 26, 9, 0, 0]) (by decide +kernel)

theorem no145 : NoHist vals [0, 0, 2, 28, 7, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 28, 7, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 28, 7, 0, 0]) (by decide +kernel)

theorem no150 : NoHist vals [0, 0, 2, 30, 5, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 30, 5, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 30, 5, 0, 0]) (by decide +kernel)

theorem no155 : NoHist vals [0, 0, 2, 32, 3, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 32, 3, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 32, 3, 0, 0]) (by decide +kernel)

theorem no158 : NoHist vals [0, 0, 2, 34, 1, 0, 0] :=
  noHist_of_mcert vals [0, 0, 2, 34, 1, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 2, 34, 1, 0, 0]) (by decide +kernel)

theorem no159 : NoHist vals [0, 0, 3, 12, 22, 0, 0] :=
  noHist_of_mcert vals [0, 0, 3, 12, 22, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 3, 12, 22, 0, 0]) (by decide +kernel)

theorem no160 : NoHist vals [0, 0, 3, 14, 20, 0, 0] :=
  noHist_of_mcert vals [0, 0, 3, 14, 20, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 3, 14, 20, 0, 0]) (by decide +kernel)

theorem no161 : NoHist vals [0, 0, 3, 16, 18, 0, 0] :=
  noHist_of_mcert vals [0, 0, 3, 16, 18, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 3, 16, 18, 0, 0]) (by decide +kernel)

theorem no162 : NoHist vals [0, 0, 3, 18, 16, 0, 0] :=
  noHist_of_mcert vals [0, 0, 3, 18, 16, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 3, 18, 16, 0, 0]) (by decide +kernel)

theorem no164 : NoHist vals [0, 0, 3, 20, 14, 0, 0] :=
  noHist_of_mcert vals [0, 0, 3, 20, 14, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 3, 20, 14, 0, 0]) (by decide +kernel)

theorem no166 : NoHist vals [0, 0, 3, 22, 12, 0, 0] :=
  noHist_of_mcert vals [0, 0, 3, 22, 12, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 3, 22, 12, 0, 0]) (by decide +kernel)

theorem no168 : NoHist vals [0, 0, 3, 24, 10, 0, 0] :=
  noHist_of_mcert vals [0, 0, 3, 24, 10, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 3, 24, 10, 0, 0]) (by decide +kernel)

theorem no171 : NoHist vals [0, 0, 3, 26, 8, 0, 0] :=
  noHist_of_mcert vals [0, 0, 3, 26, 8, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 3, 26, 8, 0, 0]) (by decide +kernel)

theorem no174 : NoHist vals [0, 0, 3, 28, 6, 0, 0] :=
  noHist_of_mcert vals [0, 0, 3, 28, 6, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 3, 28, 6, 0, 0]) (by decide +kernel)

theorem no177 : NoHist vals [0, 0, 3, 30, 4, 0, 0] :=
  noHist_of_mcert vals [0, 0, 3, 30, 4, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 3, 30, 4, 0, 0]) (by decide +kernel)

theorem no181 : NoHist vals [0, 0, 3, 32, 2, 0, 0] :=
  noHist_of_mcert vals [0, 0, 3, 32, 2, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 3, 32, 2, 0, 0]) (by decide +kernel)

theorem no184 : NoHist vals [0, 0, 4, 16, 17, 0, 0] :=
  noHist_of_mcert vals [0, 0, 4, 16, 17, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 4, 16, 17, 0, 0]) (by decide +kernel)

theorem no185 : NoHist vals [0, 0, 4, 18, 15, 0, 0] :=
  noHist_of_mcert vals [0, 0, 4, 18, 15, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 4, 18, 15, 0, 0]) (by decide +kernel)

theorem no186 : NoHist vals [0, 0, 4, 20, 13, 0, 0] :=
  noHist_of_mcert vals [0, 0, 4, 20, 13, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 4, 20, 13, 0, 0]) (by decide +kernel)

theorem no187 : NoHist vals [0, 0, 4, 22, 11, 0, 0] :=
  noHist_of_mcert vals [0, 0, 4, 22, 11, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 4, 22, 11, 0, 0]) (by decide +kernel)

theorem no189 : NoHist vals [0, 0, 4, 24, 9, 0, 0] :=
  noHist_of_mcert vals [0, 0, 4, 24, 9, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 4, 24, 9, 0, 0]) (by decide +kernel)

theorem no191 : NoHist vals [0, 0, 4, 26, 7, 0, 0] :=
  noHist_of_mcert vals [0, 0, 4, 26, 7, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 4, 26, 7, 0, 0]) (by decide +kernel)

theorem no193 : NoHist vals [0, 0, 4, 28, 5, 0, 0] :=
  noHist_of_mcert vals [0, 0, 4, 28, 5, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 4, 28, 5, 0, 0]) (by decide +kernel)

theorem no196 : NoHist vals [0, 0, 4, 30, 3, 0, 0] :=
  noHist_of_mcert vals [0, 0, 4, 30, 3, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 4, 30, 3, 0, 0]) (by decide +kernel)

theorem no198 : NoHist vals [0, 0, 4, 32, 1, 0, 0] :=
  noHist_of_mcert vals [0, 0, 4, 32, 1, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 4, 32, 1, 0, 0]) (by decide +kernel)

theorem no199 : NoHist vals [0, 0, 5, 20, 12, 0, 0] :=
  noHist_of_mcert vals [0, 0, 5, 20, 12, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 5, 20, 12, 0, 0]) (by decide +kernel)

theorem no200 : NoHist vals [0, 0, 5, 22, 10, 0, 0] :=
  noHist_of_mcert vals [0, 0, 5, 22, 10, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 5, 22, 10, 0, 0]) (by decide +kernel)

theorem no201 : NoHist vals [0, 0, 5, 24, 8, 0, 0] :=
  noHist_of_mcert vals [0, 0, 5, 24, 8, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 5, 24, 8, 0, 0]) (by decide +kernel)

theorem no202 : NoHist vals [0, 0, 5, 26, 6, 0, 0] :=
  noHist_of_mcert vals [0, 0, 5, 26, 6, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 5, 26, 6, 0, 0]) (by decide +kernel)

theorem no204 : NoHist vals [0, 0, 5, 28, 4, 0, 0] :=
  noHist_of_mcert vals [0, 0, 5, 28, 4, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 5, 28, 4, 0, 0]) (by decide +kernel)

theorem no206 : NoHist vals [0, 0, 5, 30, 2, 0, 0] :=
  noHist_of_mcert vals [0, 0, 5, 30, 2, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 5, 30, 2, 0, 0]) (by decide +kernel)

theorem no209 : NoHist vals [0, 0, 6, 24, 7, 0, 0] :=
  noHist_of_mcert vals [0, 0, 6, 24, 7, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 6, 24, 7, 0, 0]) (by decide +kernel)

theorem no210 : NoHist vals [0, 0, 6, 26, 5, 0, 0] :=
  noHist_of_mcert vals [0, 0, 6, 26, 5, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 6, 26, 5, 0, 0]) (by decide +kernel)

theorem no211 : NoHist vals [0, 0, 6, 28, 3, 0, 0] :=
  noHist_of_mcert vals [0, 0, 6, 28, 3, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 6, 28, 3, 0, 0]) (by decide +kernel)

theorem no212 : NoHist vals [0, 0, 6, 30, 1, 0, 0] :=
  noHist_of_mcert vals [0, 0, 6, 30, 1, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 6, 30, 1, 0, 0]) (by decide +kernel)

theorem no213 : NoHist vals [0, 0, 7, 28, 2, 0, 0] :=
  noHist_of_mcert vals [0, 0, 7, 28, 2, 0, 0] vals_nodup vals_len (c := evalParam monos0 prows0 [0, 0, 7, 28, 2, 0, 0]) (by decide +kernel)

/-- Parametric leaf 1: 60 histograms with 4 degree classes, 81 rows. -/
def monos1 : List (List ℕ) := [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 2, 0], [1, 0, 0], [1, 0, 1], [1, 1, 0], [2, 0, 0]]

def prows1 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 3 0 0 0, [(0, 113)]),
    (.page 0 3 0 0 1, [(0, -1903)]),
    (.page 0 3 0 1 1, [(0, 1600)]),
    (.page 0 3 1 0 0, [(0, 1111)]),
    (.page 0 3 1 0 1, [(0, -1192)]),
    (.page 0 3 1 1 0, [(0, -164)]),
    (.page 0 3 1 1 1, [(0, 1149)]),
    (.page 1 3 0 0 0, [(0, 64)]),
    (.page 1 3 0 0 1, [(0, -744)]),
    (.page 1 3 0 1 1, [(0, 483)]),
    (.page 1 3 1 0 0, [(0, 754)]),
    (.page 1 3 1 1 0, [(0, -531)]),
    (.page 1 3 1 1 1, [(0, 6)]),
    (.page 2 3 0 0 1, [(0, 642)]),
    (.page 2 3 0 1 0, [(0, 55)]),
    (.page 2 3 0 1 1, [(0, -402)]),
    (.page 2 3 1 0 0, [(0, -231)]),
    (.page 2 3 1 0 1, [(0, 366)]),
    (.page 2 3 1 1 1, [(0, -502)]),
    (.page 3 3 0 0 1, [(0, 1217)]),
    (.page 3 3 0 1 1, [(0, -562)]),
    (.rho 3, [(0, 1779)]),
    (.triples 1 1 1, [(0, 1)]),
    (.triples 1 1 2, [(0, 3)]),
    (.triples 1 1 3, [(0, 6)]),
    (.triples 1 2 2, [(0, 2)]),
    (.triples 2 2 2, [(0, 1)]),
    (.wedge 0 0 0 3 1, [(0, 1192)]),
    (.wedge 0 1 0 3 0, [(0, -121)]),
    (.wedge 0 1 0 3 1, [(0, 7)]),
    (.wedge 0 2 0 3 1, [(0, -1174)]),
    (.wedge 0 2 1 3 1, [(0, 1146)]),
    (.wedge 0 3 1 3 1, [(0, 726)]),
    (.wedge 1 0 0 3 0, [(0, -56)]),
    (.wedge 1 0 0 3 1, [(0, 1185)]),
    (.wedge 1 0 1 3 1, [(0, -1154)]),
    (.wedge 1 1 0 1 0, [(0, 1)]),
    (.wedge 1 1 0 1 1, [(0, 2)]),
    (.wedge 1 1 0 2 1, [(0, 3)]),
    (.wedge 1 1 0 3 0, [(0, -64)]),
    (.wedge 1 1 0 3 1, [(0, 6)]),
    (.wedge 1 1 1 1 1, [(0, 1)]),
    (.wedge 1 1 1 2 1, [(0, 3)]),
    (.wedge 1 2 0 2 0, [(0, -1)]),
    (.wedge 1 2 0 2 1, [(0, 1)]),
    (.wedge 1 2 0 3 1, [(0, -1133)]),
    (.wedge 1 2 1 2 1, [(0, 2)]),
    (.wedge 1 2 1 3 0, [(0, -36)]),
    (.wedge 1 2 1 3 1, [(0, 1151)]),
    (.wedge 1 3 0 3 1, [(0, -1227)]),
    (.wedge 1 3 1 3 1, [(0, 1837)]),
    (.wedge 2 0 0 3 1, [(0, 2000)]),
    (.wedge 2 0 1 3 1, [(0, -1759)]),
    (.wedge 2 1 0 1 0, [(0, 3)]),
    (.wedge 2 1 0 1 1, [(0, 3)]),
    (.wedge 2 1 0 2 0, [(0, 3)]),
    (.wedge 2 1 0 2 1, [(0, 3)]),
    (.wedge 2 1 0 3 0, [(0, -64)]),
    (.wedge 2 1 0 3 1, [(0, 695)]),
    (.wedge 2 1 1 3 0, [(0, -19)]),
    (.wedge 2 1 1 3 1, [(0, -726)]),
    (.wedge 2 2 0 2 0, [(0, 1)]),
    (.wedge 2 2 0 2 1, [(0, 2)]),
    (.wedge 2 2 0 3 1, [(0, -412)]),
    (.wedge 2 2 1 2 1, [(0, 1)]),
    (.wedge 2 2 1 3 0, [(0, -55)]),
    (.wedge 2 2 1 3 1, [(0, 457)]),
    (.wedge 2 3 1 3 1, [(0, 562)]),
    (.wedge 3 0 0 1 1, [(0, 85)]),
    (.wedge 3 0 0 2 1, [(0, 159)]),
    (.wedge 3 0 0 3 1, [(0, 1903)]),
    (.wedge 3 0 1 1 0, [(0, -319)]),
    (.wedge 3 0 1 2 0, [(0, -580)]),
    (.wedge 3 1 0 1 0, [(0, 6)]),
    (.wedge 3 1 0 1 1, [(0, 59)]),
    (.wedge 3 1 0 2 1, [(0, 280)]),
    (.wedge 3 1 0 3 1, [(0, 744)]),
    (.wedge 3 1 1 2 0, [(0, -200)]),
    (.wedge 3 1 1 2 1, [(0, 71)]),
    (.wedge 3 1 1 3 0, [(0, -744)]),
    (.wedge 3 2 1 2 1, [(0, 45)])]

theorem no074 : NoHist vals [0, 0, 1, 11, 24, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 11, 24, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 11, 24, 1, 0]) (by decide +kernel)

theorem no076 : NoHist vals [0, 0, 1, 13, 22, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 13, 22, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 13, 22, 1, 0]) (by decide +kernel)

theorem no078 : NoHist vals [0, 0, 1, 15, 20, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 15, 20, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 15, 20, 1, 0]) (by decide +kernel)

theorem no080 : NoHist vals [0, 0, 1, 17, 18, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 17, 18, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 17, 18, 1, 0]) (by decide +kernel)

theorem no081 : NoHist vals [0, 0, 1, 18, 16, 2, 0] :=
  noHist_of_mcert vals [0, 0, 1, 18, 16, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 18, 16, 2, 0]) (by decide +kernel)

theorem no083 : NoHist vals [0, 0, 1, 19, 16, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 19, 16, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 19, 16, 1, 0]) (by decide +kernel)

theorem no084 : NoHist vals [0, 0, 1, 20, 14, 2, 0] :=
  noHist_of_mcert vals [0, 0, 1, 20, 14, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 20, 14, 2, 0]) (by decide +kernel)

theorem no086 : NoHist vals [0, 0, 1, 21, 14, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 21, 14, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 21, 14, 1, 0]) (by decide +kernel)

theorem no087 : NoHist vals [0, 0, 1, 22, 12, 2, 0] :=
  noHist_of_mcert vals [0, 0, 1, 22, 12, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 22, 12, 2, 0]) (by decide +kernel)

theorem no089 : NoHist vals [0, 0, 1, 23, 12, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 23, 12, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 23, 12, 1, 0]) (by decide +kernel)

theorem no090 : NoHist vals [0, 0, 1, 24, 10, 2, 0] :=
  noHist_of_mcert vals [0, 0, 1, 24, 10, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 24, 10, 2, 0]) (by decide +kernel)

theorem no093 : NoHist vals [0, 0, 1, 25, 8, 3, 0] :=
  noHist_of_mcert vals [0, 0, 1, 25, 8, 3, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 25, 8, 3, 0]) (by decide +kernel)

theorem no094 : NoHist vals [0, 0, 1, 25, 10, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 25, 10, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 25, 10, 1, 0]) (by decide +kernel)

theorem no095 : NoHist vals [0, 0, 1, 26, 8, 2, 0] :=
  noHist_of_mcert vals [0, 0, 1, 26, 8, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 26, 8, 2, 0]) (by decide +kernel)

theorem no098 : NoHist vals [0, 0, 1, 27, 6, 3, 0] :=
  noHist_of_mcert vals [0, 0, 1, 27, 6, 3, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 27, 6, 3, 0]) (by decide +kernel)

theorem no099 : NoHist vals [0, 0, 1, 27, 8, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 27, 8, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 27, 8, 1, 0]) (by decide +kernel)

theorem no100 : NoHist vals [0, 0, 1, 28, 6, 2, 0] :=
  noHist_of_mcert vals [0, 0, 1, 28, 6, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 28, 6, 2, 0]) (by decide +kernel)

theorem no103 : NoHist vals [0, 0, 1, 29, 4, 3, 0] :=
  noHist_of_mcert vals [0, 0, 1, 29, 4, 3, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 29, 4, 3, 0]) (by decide +kernel)

theorem no104 : NoHist vals [0, 0, 1, 29, 6, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 29, 6, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 29, 6, 1, 0]) (by decide +kernel)

theorem no105 : NoHist vals [0, 0, 1, 30, 4, 2, 0] :=
  noHist_of_mcert vals [0, 0, 1, 30, 4, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 30, 4, 2, 0]) (by decide +kernel)

theorem no108 : NoHist vals [0, 0, 1, 31, 2, 3, 0] :=
  noHist_of_mcert vals [0, 0, 1, 31, 2, 3, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 31, 2, 3, 0]) (by decide +kernel)

theorem no110 : NoHist vals [0, 0, 1, 31, 4, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 31, 4, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 31, 4, 1, 0]) (by decide +kernel)

theorem no112 : NoHist vals [0, 0, 1, 32, 2, 2, 0] :=
  noHist_of_mcert vals [0, 0, 1, 32, 2, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 32, 2, 2, 0]) (by decide +kernel)

theorem no117 : NoHist vals [0, 0, 1, 33, 2, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 33, 2, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 1, 33, 2, 1, 0]) (by decide +kernel)

theorem no127 : NoHist vals [0, 0, 2, 15, 19, 1, 0] :=
  noHist_of_mcert vals [0, 0, 2, 15, 19, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 15, 19, 1, 0]) (by decide +kernel)

theorem no129 : NoHist vals [0, 0, 2, 17, 17, 1, 0] :=
  noHist_of_mcert vals [0, 0, 2, 17, 17, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 17, 17, 1, 0]) (by decide +kernel)

theorem no131 : NoHist vals [0, 0, 2, 19, 15, 1, 0] :=
  noHist_of_mcert vals [0, 0, 2, 19, 15, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 19, 15, 1, 0]) (by decide +kernel)

theorem no133 : NoHist vals [0, 0, 2, 21, 13, 1, 0] :=
  noHist_of_mcert vals [0, 0, 2, 21, 13, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 21, 13, 1, 0]) (by decide +kernel)

theorem no134 : NoHist vals [0, 0, 2, 22, 11, 2, 0] :=
  noHist_of_mcert vals [0, 0, 2, 22, 11, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 22, 11, 2, 0]) (by decide +kernel)

theorem no136 : NoHist vals [0, 0, 2, 23, 11, 1, 0] :=
  noHist_of_mcert vals [0, 0, 2, 23, 11, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 23, 11, 1, 0]) (by decide +kernel)

theorem no137 : NoHist vals [0, 0, 2, 24, 9, 2, 0] :=
  noHist_of_mcert vals [0, 0, 2, 24, 9, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 24, 9, 2, 0]) (by decide +kernel)

theorem no139 : NoHist vals [0, 0, 2, 25, 9, 1, 0] :=
  noHist_of_mcert vals [0, 0, 2, 25, 9, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 25, 9, 1, 0]) (by decide +kernel)

theorem no140 : NoHist vals [0, 0, 2, 26, 7, 2, 0] :=
  noHist_of_mcert vals [0, 0, 2, 26, 7, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 26, 7, 2, 0]) (by decide +kernel)

theorem no142 : NoHist vals [0, 0, 2, 27, 7, 1, 0] :=
  noHist_of_mcert vals [0, 0, 2, 27, 7, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 27, 7, 1, 0]) (by decide +kernel)

theorem no143 : NoHist vals [0, 0, 2, 28, 5, 2, 0] :=
  noHist_of_mcert vals [0, 0, 2, 28, 5, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 28, 5, 2, 0]) (by decide +kernel)

theorem no146 : NoHist vals [0, 0, 2, 29, 3, 3, 0] :=
  noHist_of_mcert vals [0, 0, 2, 29, 3, 3, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 29, 3, 3, 0]) (by decide +kernel)

theorem no147 : NoHist vals [0, 0, 2, 29, 5, 1, 0] :=
  noHist_of_mcert vals [0, 0, 2, 29, 5, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 29, 5, 1, 0]) (by decide +kernel)

theorem no148 : NoHist vals [0, 0, 2, 30, 3, 2, 0] :=
  noHist_of_mcert vals [0, 0, 2, 30, 3, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 30, 3, 2, 0]) (by decide +kernel)

theorem no151 : NoHist vals [0, 0, 2, 31, 1, 3, 0] :=
  noHist_of_mcert vals [0, 0, 2, 31, 1, 3, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 31, 1, 3, 0]) (by decide +kernel)

theorem no152 : NoHist vals [0, 0, 2, 31, 3, 1, 0] :=
  noHist_of_mcert vals [0, 0, 2, 31, 3, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 31, 3, 1, 0]) (by decide +kernel)

theorem no153 : NoHist vals [0, 0, 2, 32, 1, 2, 0] :=
  noHist_of_mcert vals [0, 0, 2, 32, 1, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 32, 1, 2, 0]) (by decide +kernel)

theorem no156 : NoHist vals [0, 0, 2, 33, 1, 1, 0] :=
  noHist_of_mcert vals [0, 0, 2, 33, 1, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 2, 33, 1, 1, 0]) (by decide +kernel)

theorem no163 : NoHist vals [0, 0, 3, 19, 14, 1, 0] :=
  noHist_of_mcert vals [0, 0, 3, 19, 14, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 3, 19, 14, 1, 0]) (by decide +kernel)

theorem no165 : NoHist vals [0, 0, 3, 21, 12, 1, 0] :=
  noHist_of_mcert vals [0, 0, 3, 21, 12, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 3, 21, 12, 1, 0]) (by decide +kernel)

theorem no167 : NoHist vals [0, 0, 3, 23, 10, 1, 0] :=
  noHist_of_mcert vals [0, 0, 3, 23, 10, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 3, 23, 10, 1, 0]) (by decide +kernel)

theorem no169 : NoHist vals [0, 0, 3, 25, 8, 1, 0] :=
  noHist_of_mcert vals [0, 0, 3, 25, 8, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 3, 25, 8, 1, 0]) (by decide +kernel)

theorem no170 : NoHist vals [0, 0, 3, 26, 6, 2, 0] :=
  noHist_of_mcert vals [0, 0, 3, 26, 6, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 3, 26, 6, 2, 0]) (by decide +kernel)

theorem no172 : NoHist vals [0, 0, 3, 27, 6, 1, 0] :=
  noHist_of_mcert vals [0, 0, 3, 27, 6, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 3, 27, 6, 1, 0]) (by decide +kernel)

theorem no173 : NoHist vals [0, 0, 3, 28, 4, 2, 0] :=
  noHist_of_mcert vals [0, 0, 3, 28, 4, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 3, 28, 4, 2, 0]) (by decide +kernel)

theorem no175 : NoHist vals [0, 0, 3, 29, 4, 1, 0] :=
  noHist_of_mcert vals [0, 0, 3, 29, 4, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 3, 29, 4, 1, 0]) (by decide +kernel)

theorem no176 : NoHist vals [0, 0, 3, 30, 2, 2, 0] :=
  noHist_of_mcert vals [0, 0, 3, 30, 2, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 3, 30, 2, 2, 0]) (by decide +kernel)

theorem no178 : NoHist vals [0, 0, 3, 31, 2, 1, 0] :=
  noHist_of_mcert vals [0, 0, 3, 31, 2, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 3, 31, 2, 1, 0]) (by decide +kernel)

theorem no188 : NoHist vals [0, 0, 4, 23, 9, 1, 0] :=
  noHist_of_mcert vals [0, 0, 4, 23, 9, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 4, 23, 9, 1, 0]) (by decide +kernel)

theorem no190 : NoHist vals [0, 0, 4, 25, 7, 1, 0] :=
  noHist_of_mcert vals [0, 0, 4, 25, 7, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 4, 25, 7, 1, 0]) (by decide +kernel)

theorem no192 : NoHist vals [0, 0, 4, 27, 5, 1, 0] :=
  noHist_of_mcert vals [0, 0, 4, 27, 5, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 4, 27, 5, 1, 0]) (by decide +kernel)

theorem no194 : NoHist vals [0, 0, 4, 29, 3, 1, 0] :=
  noHist_of_mcert vals [0, 0, 4, 29, 3, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 4, 29, 3, 1, 0]) (by decide +kernel)

theorem no195 : NoHist vals [0, 0, 4, 30, 1, 2, 0] :=
  noHist_of_mcert vals [0, 0, 4, 30, 1, 2, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 4, 30, 1, 2, 0]) (by decide +kernel)

theorem no197 : NoHist vals [0, 0, 4, 31, 1, 1, 0] :=
  noHist_of_mcert vals [0, 0, 4, 31, 1, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 4, 31, 1, 1, 0]) (by decide +kernel)

theorem no203 : NoHist vals [0, 0, 5, 27, 4, 1, 0] :=
  noHist_of_mcert vals [0, 0, 5, 27, 4, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 5, 27, 4, 1, 0]) (by decide +kernel)

theorem no205 : NoHist vals [0, 0, 5, 29, 2, 1, 0] :=
  noHist_of_mcert vals [0, 0, 5, 29, 2, 1, 0] vals_nodup vals_len (c := evalParam monos1 prows1 [0, 0, 5, 29, 2, 1, 0]) (by decide +kernel)

/-- Parametric leaf 2: 35 histograms with 3 degree classes, 28 rows. -/
def monos2 : List (List ℕ) := [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [2, 0]]

def prows2 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 2 0 0 1, [(0, -683131), (3, -37), (4, -1)]),
    (.page 0 2 0 1 0, [(0, -50653), (3, -74), (5, -56)]),
    (.page 0 2 0 1 1, [(0, 524327), (1, 37), (3, 111), (5, 29)]),
    (.page 0 2 1 0 0, [(0, 173863), (5, 12)]),
    (.page 0 2 1 0 1, [(0, -484626), (1, -37), (5, -29)]),
    (.page 0 2 1 1 0, [(0, 60236), (1, 74)]),
    (.page 0 2 1 1 1, [(0, 663965), (3, 111), (5, 43)]),
    (.triples 0 1 2, [(0, 61605)]),
    (.wedge 0 0 0 2 0, [(0, -67081), (5, -4)]),
    (.wedge 0 0 0 2 1, [(0, 576349), (1, 37), (5, -7)]),
    (.wedge 0 0 1 2 0, [(0, -12321), (1, -111), (5, 50)]),
    (.wedge 0 0 1 2 1, [(0, -572242), (3, -111), (5, -79)]),
    (.wedge 0 1 0 2 1, [(0, -76664)]),
    (.wedge 0 1 1 2 0, [(0, 10952), (3, 888)]),
    (.wedge 1 0 0 1 0, [(0, 1369)]),
    (.wedge 1 0 0 1 1, [(0, 1369)]),
    (.wedge 1 0 0 2 0, [(0, -34225), (3, -296)]),
    (.wedge 1 0 0 2 1, [(0, 636585), (2, 14), (4, -6), (5, 33)]),
    (.wedge 1 0 1 2 0, [(5, 3)]),
    (.wedge 1 0 1 2 1, [(0, -570873), (3, -962), (5, -29)]),
    (.wedge 2 0 0 0 0, [(0, 67081), (5, 4)]),
    (.wedge 2 0 0 1 0, [(0, 87616), (2, 10), (5, 40)]),
    (.wedge 2 0 0 1 1, [(0, 97199)]),
    (.wedge 2 0 0 2 1, [(0, 684500)]),
    (.wedge 2 0 1 0 1, [(0, -91723), (5, 37)]),
    (.wedge 2 0 1 1 1, [(0, -16428)]),
    (.wedge 2 0 1 2 0, [(0, -12321)]),
    (.wedge 2 0 1 2 1, [(0, -457246)])]

theorem no004 : NoHist vals [0, 0, 0, 7, 29, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 7, 29, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 7, 29, 1, 0]) (by decide +kernel)

theorem no006 : NoHist vals [0, 0, 0, 9, 27, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 9, 27, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 9, 27, 1, 0]) (by decide +kernel)

theorem no008 : NoHist vals [0, 0, 0, 11, 25, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 11, 25, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 11, 25, 1, 0]) (by decide +kernel)

theorem no010 : NoHist vals [0, 0, 0, 13, 23, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 13, 23, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 13, 23, 1, 0]) (by decide +kernel)

theorem no011 : NoHist vals [0, 0, 0, 14, 21, 2, 0] :=
  noHist_of_mcert vals [0, 0, 0, 14, 21, 2, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 14, 21, 2, 0]) (by decide +kernel)

theorem no013 : NoHist vals [0, 0, 0, 15, 21, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 15, 21, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 15, 21, 1, 0]) (by decide +kernel)

theorem no014 : NoHist vals [0, 0, 0, 16, 19, 2, 0] :=
  noHist_of_mcert vals [0, 0, 0, 16, 19, 2, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 16, 19, 2, 0]) (by decide +kernel)

theorem no016 : NoHist vals [0, 0, 0, 17, 19, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 17, 19, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 17, 19, 1, 0]) (by decide +kernel)

theorem no017 : NoHist vals [0, 0, 0, 18, 17, 2, 0] :=
  noHist_of_mcert vals [0, 0, 0, 18, 17, 2, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 18, 17, 2, 0]) (by decide +kernel)

theorem no019 : NoHist vals [0, 0, 0, 19, 17, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 19, 17, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 19, 17, 1, 0]) (by decide +kernel)

theorem no020 : NoHist vals [0, 0, 0, 20, 15, 2, 0] :=
  noHist_of_mcert vals [0, 0, 0, 20, 15, 2, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 20, 15, 2, 0]) (by decide +kernel)

theorem no023 : NoHist vals [0, 0, 0, 21, 13, 3, 0] :=
  noHist_of_mcert vals [0, 0, 0, 21, 13, 3, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 21, 13, 3, 0]) (by decide +kernel)

theorem no024 : NoHist vals [0, 0, 0, 21, 15, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 21, 15, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 21, 15, 1, 0]) (by decide +kernel)

theorem no025 : NoHist vals [0, 0, 0, 22, 13, 2, 0] :=
  noHist_of_mcert vals [0, 0, 0, 22, 13, 2, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 22, 13, 2, 0]) (by decide +kernel)

theorem no028 : NoHist vals [0, 0, 0, 23, 11, 3, 0] :=
  noHist_of_mcert vals [0, 0, 0, 23, 11, 3, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 23, 11, 3, 0]) (by decide +kernel)

theorem no029 : NoHist vals [0, 0, 0, 23, 13, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 23, 13, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 23, 13, 1, 0]) (by decide +kernel)

theorem no030 : NoHist vals [0, 0, 0, 24, 11, 2, 0] :=
  noHist_of_mcert vals [0, 0, 0, 24, 11, 2, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 24, 11, 2, 0]) (by decide +kernel)

theorem no033 : NoHist vals [0, 0, 0, 25, 9, 3, 0] :=
  noHist_of_mcert vals [0, 0, 0, 25, 9, 3, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 25, 9, 3, 0]) (by decide +kernel)

theorem no034 : NoHist vals [0, 0, 0, 25, 11, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 25, 11, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 25, 11, 1, 0]) (by decide +kernel)

theorem no035 : NoHist vals [0, 0, 0, 26, 9, 2, 0] :=
  noHist_of_mcert vals [0, 0, 0, 26, 9, 2, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 26, 9, 2, 0]) (by decide +kernel)

theorem no038 : NoHist vals [0, 0, 0, 27, 7, 3, 0] :=
  noHist_of_mcert vals [0, 0, 0, 27, 7, 3, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 27, 7, 3, 0]) (by decide +kernel)

theorem no040 : NoHist vals [0, 0, 0, 27, 9, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 27, 9, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 27, 9, 1, 0]) (by decide +kernel)

theorem no041 : NoHist vals [0, 0, 0, 28, 5, 4, 0] :=
  noHist_of_mcert vals [0, 0, 0, 28, 5, 4, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 28, 5, 4, 0]) (by decide +kernel)

theorem no042 : NoHist vals [0, 0, 0, 28, 7, 2, 0] :=
  noHist_of_mcert vals [0, 0, 0, 28, 7, 2, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 28, 7, 2, 0]) (by decide +kernel)

theorem no045 : NoHist vals [0, 0, 0, 29, 5, 3, 0] :=
  noHist_of_mcert vals [0, 0, 0, 29, 5, 3, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 29, 5, 3, 0]) (by decide +kernel)

theorem no047 : NoHist vals [0, 0, 0, 29, 7, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 29, 7, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 29, 7, 1, 0]) (by decide +kernel)

theorem no048 : NoHist vals [0, 0, 0, 30, 3, 4, 0] :=
  noHist_of_mcert vals [0, 0, 0, 30, 3, 4, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 30, 3, 4, 0]) (by decide +kernel)

theorem no049 : NoHist vals [0, 0, 0, 30, 5, 2, 0] :=
  noHist_of_mcert vals [0, 0, 0, 30, 5, 2, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 30, 5, 2, 0]) (by decide +kernel)

theorem no052 : NoHist vals [0, 0, 0, 31, 3, 3, 0] :=
  noHist_of_mcert vals [0, 0, 0, 31, 3, 3, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 31, 3, 3, 0]) (by decide +kernel)

theorem no054 : NoHist vals [0, 0, 0, 31, 5, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 31, 5, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 31, 5, 1, 0]) (by decide +kernel)

theorem no055 : NoHist vals [0, 0, 0, 32, 1, 4, 0] :=
  noHist_of_mcert vals [0, 0, 0, 32, 1, 4, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 32, 1, 4, 0]) (by decide +kernel)

theorem no056 : NoHist vals [0, 0, 0, 32, 3, 2, 0] :=
  noHist_of_mcert vals [0, 0, 0, 32, 3, 2, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 32, 3, 2, 0]) (by decide +kernel)

theorem no059 : NoHist vals [0, 0, 0, 33, 1, 3, 0] :=
  noHist_of_mcert vals [0, 0, 0, 33, 1, 3, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 33, 1, 3, 0]) (by decide +kernel)

theorem no061 : NoHist vals [0, 0, 0, 33, 3, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 33, 3, 1, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 33, 3, 1, 0]) (by decide +kernel)

theorem no063 : NoHist vals [0, 0, 0, 34, 1, 2, 0] :=
  noHist_of_mcert vals [0, 0, 0, 34, 1, 2, 0] vals_nodup vals_len (c := evalParam monos2 prows2 [0, 0, 0, 34, 1, 2, 0]) (by decide +kernel)

/-- Parametric leaf 3: 4 histograms with 2 degree classes, 19 rows. -/
def monos3 : List (List ℕ) := [[0], [1], [2]]

def prows3 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 1 0 0 1, [(0, -97)]),
    (.page 0 1 0 1 0, [(0, -174)]),
    (.page 0 1 0 1 1, [(0, 200)]),
    (.page 0 1 1 0 0, [(0, 174)]),
    (.page 0 1 1 0 1, [(0, -187)]),
    (.page 0 1 1 1 1, [(0, 110)]),
    (.triples 1 1 1, [(0, 1)]),
    (.wedge 0 0 0 1 0, [(0, -61)]),
    (.wedge 0 0 0 1 1, [(0, 95)]),
    (.wedge 0 0 1 1 0, [(0, 113)]),
    (.wedge 0 0 1 1 1, [(0, -200)]),
    (.wedge 1 0 0 0 0, [(0, 61)]),
    (.wedge 1 0 0 0 1, [(0, -110)]),
    (.wedge 1 0 0 1 1, [(0, 97)]),
    (.wedge 1 0 1 0 1, [(0, 92)]),
    (.wedge 1 0 1 1 1, [(0, -110)]),
    (.wedge 1 1 0 1 0, [(0, 1)]),
    (.wedge 1 1 0 1 1, [(0, 2)]),
    (.wedge 1 1 1 1 1, [(0, 1)])]

theorem no001 : NoHist vals [0, 0, 0, 2, 35, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 2, 35, 0, 0] vals_nodup vals_len (c := evalParam monos3 prows3 [0, 0, 0, 2, 35, 0, 0]) (by decide +kernel)

theorem no002 : NoHist vals [0, 0, 0, 4, 33, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 4, 33, 0, 0] vals_nodup vals_len (c := evalParam monos3 prows3 [0, 0, 0, 4, 33, 0, 0]) (by decide +kernel)

theorem no003 : NoHist vals [0, 0, 0, 6, 31, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 6, 31, 0, 0] vals_nodup vals_len (c := evalParam monos3 prows3 [0, 0, 0, 6, 31, 0, 0]) (by decide +kernel)

theorem no005 : NoHist vals [0, 0, 0, 8, 29, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 8, 29, 0, 0] vals_nodup vals_len (c := evalParam monos3 prows3 [0, 0, 0, 8, 29, 0, 0]) (by decide +kernel)

/-- Parametric leaf 4: 2 histograms with 2 degree classes, 17 rows. -/
def monos4 : List (List ℕ) := [[0], [1], [2]]

def prows4 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 1 0 0 0, [(0, 1)]),
    (.page 0 1 0 0 1, [(0, -22)]),
    (.page 0 1 0 1 0, [(0, -58)]),
    (.page 0 1 0 1 1, [(0, 57)]),
    (.page 0 1 1 0 0, [(0, 60)]),
    (.page 0 1 1 0 1, [(0, -56)]),
    (.page 0 1 1 1 1, [(0, 22)]),
    (.triples 0 1 1, [(0, 1)]),
    (.wedge 0 0 0 1 0, [(0, -52)]),
    (.wedge 0 0 0 1 1, [(0, 56)]),
    (.wedge 0 0 1 1 0, [(0, 7)]),
    (.wedge 0 0 1 1 1, [(0, -22)]),
    (.wedge 0 1 1 1 1, [(0, 1)]),
    (.wedge 1 0 0 0 0, [(0, 51)]),
    (.wedge 1 0 0 0 1, [(0, -42)]),
    (.wedge 1 0 0 1 1, [(0, 23)]),
    (.wedge 1 0 1 1 1, [(0, -22)])]

theorem no007 : NoHist vals [0, 0, 0, 10, 27, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 10, 27, 0, 0] vals_nodup vals_len (c := evalParam monos4 prows4 [0, 0, 0, 10, 27, 0, 0]) (by decide +kernel)

theorem no009 : NoHist vals [0, 0, 0, 12, 25, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 12, 25, 0, 0] vals_nodup vals_len (c := evalParam monos4 prows4 [0, 0, 0, 12, 25, 0, 0]) (by decide +kernel)

/-- Parametric leaf 5: 1 histograms with 2 degree classes, 14 rows. -/
def monos5 : List (List ℕ) := [[0], [1], [2]]

def prows5 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 1 0 0 1, [(0, -199)]),
    (.page 0 1 0 1 1, [(0, 159)]),
    (.page 0 1 1 0 0, [(0, 200)]),
    (.page 0 1 1 0 1, [(0, -16)]),
    (.page 0 1 1 1 0, [(0, -142)]),
    (.triples 0 1 1, [(0, 1)]),
    (.wedge 0 0 1 1 1, [(0, -16)]),
    (.wedge 0 1 0 1 0, [(0, 34)]),
    (.wedge 0 1 0 1 1, [(0, -165)]),
    (.wedge 0 1 1 1 1, [(0, 144)]),
    (.wedge 1 0 0 1 0, [(0, -33)]),
    (.wedge 1 0 0 1 1, [(0, 166)]),
    (.wedge 1 0 1 0 1, [(0, 16)]),
    (.wedge 1 0 1 1 1, [(0, -142)])]

theorem no012 : NoHist vals [0, 0, 0, 14, 23, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 14, 23, 0, 0] vals_nodup vals_len (c := evalParam monos5 prows5 [0, 0, 0, 14, 23, 0, 0]) (by decide +kernel)

/-- Parametric leaf 6: 1 histograms with 2 degree classes, 15 rows. -/
def monos6 : List (List ℕ) := [[0], [1], [2]]

def prows6 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 1 0 0 1, [(0, -120)]),
    (.page 0 1 0 1 0, [(0, -14)]),
    (.page 0 1 0 1 1, [(0, 106)]),
    (.page 0 1 1 0 0, [(0, 32)]),
    (.page 0 1 1 0 1, [(0, -88)]),
    (.page 0 1 1 1 1, [(0, 120)]),
    (.triples 0 1 1, [(0, 1)]),
    (.wedge 0 0 0 1 1, [(0, 88)]),
    (.wedge 0 0 1 1 0, [(0, 14)]),
    (.wedge 0 0 1 1 1, [(0, -120)]),
    (.wedge 0 1 0 1 0, [(0, 1)]),
    (.wedge 0 1 0 1 1, [(0, -16)]),
    (.wedge 0 1 1 1 1, [(0, 1)]),
    (.wedge 1 0 0 1 1, [(0, 120)]),
    (.wedge 1 0 1 1 1, [(0, -120)])]

theorem no015 : NoHist vals [0, 0, 0, 16, 21, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 16, 21, 0, 0] vals_nodup vals_len (c := evalParam monos6 prows6 [0, 0, 0, 16, 21, 0, 0]) (by decide +kernel)

/-- Parametric leaf 7: 1 histograms with 2 degree classes, 20 rows. -/
def monos7 : List (List ℕ) := [[0], [1], [2]]

def prows7 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 1 0 0 0, [(0, 18)]),
    (.page 0 1 0 0 1, [(0, -8318)]),
    (.page 0 1 0 1 1, [(0, 6637)]),
    (.page 0 1 1 0 0, [(0, 8323)]),
    (.page 0 1 1 0 1, [(0, -83)]),
    (.page 0 1 1 1 0, [(0, -6568)]),
    (.triples 0 0 0, [(0, 1)]),
    (.wedge 0 0 0 0 0, [(0, 1)]),
    (.wedge 0 0 0 0 1, [(0, 2)]),
    (.wedge 0 0 0 1 0, [(0, -18)]),
    (.wedge 0 0 0 1 1, [(0, 83)]),
    (.wedge 0 0 1 0 1, [(0, 1)]),
    (.wedge 0 1 0 1 1, [(0, -8323)]),
    (.wedge 0 1 1 1 1, [(0, 6568)]),
    (.wedge 1 0 0 0 1, [(0, -69)]),
    (.wedge 1 0 0 1 1, [(0, 8318)]),
    (.wedge 1 0 1 1 1, [(0, -6550)]),
    (.wedge 1 1 0 1 0, [(0, 10000)]),
    (.wedge 1 1 0 1 1, [(0, -10000)]),
    (.wedge 1 1 1 1 1, [(0, 10000)])]

theorem no065 : NoHist vals [0, 0, 0, 34, 3, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 34, 3, 0, 0] vals_nodup vals_len (c := evalParam monos7 prows7 [0, 0, 0, 34, 3, 0, 0]) (by decide +kernel)

/-- Parametric leaf 8: 18 histograms with 4 degree classes, 69 rows. -/
def monos8 : List (List ℕ) := [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 2, 0], [1, 0, 0], [1, 0, 1], [1, 1, 0], [2, 0, 0]]

def prows8 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 1 0 0 0, [(0, -1338882)]),
    (.page 0 1 0 0 1, [(0, 847411), (1, 13875)]),
    (.page 0 1 1 0 0, [(0, -1152698)]),
    (.page 0 1 1 0 1, [(0, 1008953), (1, 14800)]),
    (.page 0 3 0 0 0, [(0, 1347096)]),
    (.page 0 3 0 0 1, [(0, -1347096)]),
    (.page 0 3 1 0 0, [(0, 1327930)]),
    (.page 0 3 1 0 1, [(0, -1340251)]),
    (.page 0 3 1 1 1, [(0, 245051)]),
    (.page 1 3 0 0 1, [(0, -17797)]),
    (.page 1 3 0 1 1, [(0, 17797)]),
    (.page 1 3 1 0 1, [(0, -12321)]),
    (.page 1 3 1 1 1, [(0, 23273)]),
    (.page 3 3 0 0 0, [(0, 4107)]),
    (.page 3 3 0 1 1, [(0, -4107)]),
    (.rho 0, [(0, 1369000), (1, 37000)]),
    (.triples 2 2 2, [(0, 1369)]),
    (.triples 3 3 3, [(0, 4107)]),
    (.wedge 0 1 1 2 0, [(0, -186184)]),
    (.wedge 0 2 0 2 1, [(0, 52022), (2, -11)]),
    (.wedge 0 2 0 3 0, [(0, -123210), (1, -925)]),
    (.wedge 0 2 0 3 1, [(0, 193029)]),
    (.wedge 0 2 1 2 1, [(0, 52022), (2, -11)]),
    (.wedge 0 2 1 3 0, [(0, -101306)]),
    (.wedge 0 3 0 3 0, [(0, -21904)]),
    (.wedge 0 3 1 3 1, [(0, 4107)]),
    (.wedge 1 0 0 1 0, [(0, 1338882)]),
    (.wedge 1 0 0 3 1, [(0, 1369000), (2, 21)]),
    (.wedge 1 0 1 3 0, [(0, 1148591)]),
    (.wedge 1 0 1 3 1, [(0, -147852)]),
    (.wedge 1 1 0 3 1, [(0, 17797)]),
    (.wedge 1 1 1 3 1, [(0, -17797)]),
    (.wedge 1 2 0 3 0, [(0, -35594)]),
    (.wedge 1 2 1 3 0, [(0, -35594)]),
    (.wedge 1 3 0 3 0, [(0, -38332)]),
    (.wedge 1 3 0 3 1, [(0, -23273)]),
    (.wedge 1 3 1 3 1, [(0, 15059)]),
    (.wedge 2 0 0 1 0, [(0, 1338882)]),
    (.wedge 2 0 0 1 1, [(0, -822769), (1, -14800)]),
    (.wedge 2 0 0 3 0, [(0, -1314240), (2, 21)]),
    (.wedge 2 0 0 3 1, [(0, 1369000), (1, 925)]),
    (.wedge 2 0 1 2 0, [(0, -52022), (2, 11)]),
    (.wedge 2 0 1 2 1, [(0, -52022), (2, 11)]),
    (.wedge 2 1 0 3 1, [(0, 12321)]),
    (.wedge 2 1 1 3 1, [(0, -23273)]),
    (.wedge 2 2 0 2 0, [(0, 1369)]),
    (.wedge 2 2 0 2 1, [(0, 2738)]),
    (.wedge 2 2 1 2 1, [(0, 1369)]),
    (.wedge 2 3 0 3 0, [(0, -2738)]),
    (.wedge 2 3 0 3 1, [(0, 1369)]),
    (.wedge 2 3 1 3 1, [(0, 5476)]),
    (.wedge 3 0 0 1 0, [(0, 4107)]),
    (.wedge 3 0 0 1 1, [(0, -859732), (1, -14800)]),
    (.wedge 3 0 0 2 0, [(0, 101306)]),
    (.wedge 3 0 0 2 1, [(0, 101306)]),
    (.wedge 3 0 0 3 0, [(0, -1327930)]),
    (.wedge 3 0 0 3 1, [(0, 1369000)]),
    (.wedge 3 0 1 2 1, [(0, -220409), (1, -925)]),
    (.wedge 3 1 0 2 0, [(0, 35594)]),
    (.wedge 3 1 0 2 1, [(0, 41070)]),
    (.wedge 3 1 0 3 0, [(0, 34225)]),
    (.wedge 3 1 0 3 1, [(0, 56129)]),
    (.wedge 3 1 1 3 0, [(0, -10952)]),
    (.wedge 3 1 1 3 1, [(0, -38332)]),
    (.wedge 3 2 0 3 1, [(0, 4107)]),
    (.wedge 3 2 1 3 0, [(0, -1369)]),
    (.wedge 3 2 1 3 1, [(0, -4107)]),
    (.wedge 3 3 0 3 1, [(0, 10952)]),
    (.wedge 3 3 1 3 1, [(0, 4107)])]

theorem no237 : NoHist vals [0, 1, 1, 19, 16, 0, 0] :=
  noHist_of_mcert vals [0, 1, 1, 19, 16, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 1, 19, 16, 0, 0]) (by decide +kernel)

theorem no238 : NoHist vals [0, 1, 1, 21, 14, 0, 0] :=
  noHist_of_mcert vals [0, 1, 1, 21, 14, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 1, 21, 14, 0, 0]) (by decide +kernel)

theorem no239 : NoHist vals [0, 1, 1, 23, 12, 0, 0] :=
  noHist_of_mcert vals [0, 1, 1, 23, 12, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 1, 23, 12, 0, 0]) (by decide +kernel)

theorem no240 : NoHist vals [0, 1, 1, 25, 10, 0, 0] :=
  noHist_of_mcert vals [0, 1, 1, 25, 10, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 1, 25, 10, 0, 0]) (by decide +kernel)

theorem no242 : NoHist vals [0, 1, 1, 27, 8, 0, 0] :=
  noHist_of_mcert vals [0, 1, 1, 27, 8, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 1, 27, 8, 0, 0]) (by decide +kernel)

theorem no244 : NoHist vals [0, 1, 1, 29, 6, 0, 0] :=
  noHist_of_mcert vals [0, 1, 1, 29, 6, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 1, 29, 6, 0, 0]) (by decide +kernel)

theorem no246 : NoHist vals [0, 1, 1, 31, 4, 0, 0] :=
  noHist_of_mcert vals [0, 1, 1, 31, 4, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 1, 31, 4, 0, 0]) (by decide +kernel)

theorem no249 : NoHist vals [0, 1, 1, 33, 2, 0, 0] :=
  noHist_of_mcert vals [0, 1, 1, 33, 2, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 1, 33, 2, 0, 0]) (by decide +kernel)

theorem no252 : NoHist vals [0, 1, 2, 23, 11, 0, 0] :=
  noHist_of_mcert vals [0, 1, 2, 23, 11, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 2, 23, 11, 0, 0]) (by decide +kernel)

theorem no253 : NoHist vals [0, 1, 2, 25, 9, 0, 0] :=
  noHist_of_mcert vals [0, 1, 2, 25, 9, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 2, 25, 9, 0, 0]) (by decide +kernel)

theorem no254 : NoHist vals [0, 1, 2, 27, 7, 0, 0] :=
  noHist_of_mcert vals [0, 1, 2, 27, 7, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 2, 27, 7, 0, 0]) (by decide +kernel)

theorem no255 : NoHist vals [0, 1, 2, 29, 5, 0, 0] :=
  noHist_of_mcert vals [0, 1, 2, 29, 5, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 2, 29, 5, 0, 0]) (by decide +kernel)

theorem no257 : NoHist vals [0, 1, 2, 31, 3, 0, 0] :=
  noHist_of_mcert vals [0, 1, 2, 31, 3, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 2, 31, 3, 0, 0]) (by decide +kernel)

theorem no259 : NoHist vals [0, 1, 2, 33, 1, 0, 0] :=
  noHist_of_mcert vals [0, 1, 2, 33, 1, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 2, 33, 1, 0, 0]) (by decide +kernel)

theorem no260 : NoHist vals [0, 1, 3, 27, 6, 0, 0] :=
  noHist_of_mcert vals [0, 1, 3, 27, 6, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 3, 27, 6, 0, 0]) (by decide +kernel)

theorem no261 : NoHist vals [0, 1, 3, 29, 4, 0, 0] :=
  noHist_of_mcert vals [0, 1, 3, 29, 4, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 3, 29, 4, 0, 0]) (by decide +kernel)

theorem no262 : NoHist vals [0, 1, 3, 31, 2, 0, 0] :=
  noHist_of_mcert vals [0, 1, 3, 31, 2, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 3, 31, 2, 0, 0]) (by decide +kernel)

theorem no264 : NoHist vals [0, 1, 4, 31, 1, 0, 0] :=
  noHist_of_mcert vals [0, 1, 4, 31, 1, 0, 0] vals_nodup vals_len (c := evalParam monos8 prows8 [0, 1, 4, 31, 1, 0, 0]) (by decide +kernel)

/-- Parametric leaf 9: 13 histograms with 3 degree classes, 63 rows. -/
def monos9 : List (List ℕ) := [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [2, 0]]

def prows9 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 0 0 1 1, [(0, 82140)]),
    (.page 0 0 1 0 0, [(0, -1210196)]),
    (.page 0 0 1 0 1, [(0, 1437450)]),
    (.page 0 1 0 0 0, [(0, -9583)]),
    (.page 0 1 0 1 0, [(0, 10952)]),
    (.page 0 1 1 0 1, [(0, -82140)]),
    (.page 0 1 1 1 0, [(0, 102675)]),
    (.page 0 2 0 0 1, [(0, -1470306)]),
    (.page 0 2 0 1 0, [(0, -1182816), (2, -171)]),
    (.page 0 2 0 1 1, [(0, 2705144), (1, 11322), (2, -39)]),
    (.page 0 2 1 0 0, [(0, 726939)]),
    (.page 0 2 1 0 1, [(0, -2153437)]),
    (.page 0 2 1 1 1, [(0, 2738000)]),
    (.page 1 2 0 0 1, [(0, -73926)]),
    (.page 1 2 0 1 0, [(0, 84878)]),
    (.page 1 2 1 1 0, [(0, 4107)]),
    (.page 1 2 1 1 1, [(0, -6845)]),
    (.page 2 2 0 0 1, [(0, 595515)]),
    (.page 2 2 0 1 1, [(0, -379213)]),
    (.page 2 2 1 0 1, [(0, 343619)]),
    (.page 2 2 1 1 1, [(0, -629740)]),
    (.rho 0, [(2, 2000)]),
    (.rho 2, [(0, 974728)]),
    (.triples 0 0 2, [(0, -2547709)]),
    (.triples 1 1 1, [(0, 1369)]),
    (.triples 1 1 2, [(0, 9583)]),
    (.triples 1 2 2, [(0, 4107)]),
    (.wedge 0 0 1 1 0, [(0, -1538756)]),
    (.wedge 0 1 0 1 0, [(0, 19166)]),
    (.wedge 0 1 0 1 1, [(0, 101306)]),
    (.wedge 0 1 0 2 0, [(0, -182077)]),
    (.wedge 0 1 0 2 1, [(0, 501054)]),
    (.wedge 0 1 1 2 0, [(0, -227254)]),
    (.wedge 1 0 0 0 0, [(0, 2738000)]),
    (.wedge 1 0 0 1 0, [(0, -9583)]),
    (.wedge 1 0 0 1 1, [(0, -19166)]),
    (.wedge 1 0 0 2 0, [(0, -291597)]),
    (.wedge 1 0 0 2 1, [(0, 1653752)]),
    (.wedge 1 0 1 1 0, [(0, -102675)]),
    (.wedge 1 0 1 2 0, [(0, 843304), (2, 171)]),
    (.wedge 1 0 1 2 1, [(0, -2399857), (1, -11322), (2, 39)]),
    (.wedge 1 1 0 1 0, [(0, 1369)]),
    (.wedge 1 1 0 1 1, [(0, 4107)]),
    (.wedge 1 1 0 2 1, [(0, 42439)]),
    (.wedge 1 1 1 1 1, [(0, 1369)]),
    (.wedge 1 1 1 2 0, [(0, -84878)]),
    (.wedge 1 1 1 2 1, [(0, 49284)]),
    (.wedge 1 2 0 2 0, [(0, -116365)]),
    (.wedge 1 2 0 2 1, [(0, -529803)]),
    (.wedge 1 2 1 2 1, [(0, 640692)]),
    (.wedge 2 0 0 1 0, [(0, 483257)]),
    (.wedge 2 0 0 2 1, [(0, 1470306)]),
    (.wedge 2 0 1 1 0, [(0, -872053)]),
    (.wedge 2 0 1 2 0, [(0, 379213)]),
    (.wedge 2 0 1 2 1, [(0, -2108260)]),
    (.wedge 2 1 0 1 0, [(0, 9583)]),
    (.wedge 2 1 0 1 1, [(0, 49284)]),
    (.wedge 2 1 0 2 0, [(0, 120472)]),
    (.wedge 2 1 0 2 1, [(0, 194398)]),
    (.wedge 2 1 1 1 1, [(0, -34225)]),
    (.wedge 2 1 1 2 0, [(0, -261479)]),
    (.wedge 2 2 0 2 1, [(0, -595515)]),
    (.wedge 2 2 1 2 1, [(0, 629740)])]

theorem no215 : NoHist vals [0, 1, 0, 15, 21, 0, 0] :=
  noHist_of_mcert vals [0, 1, 0, 15, 21, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 1, 0, 15, 21, 0, 0]) (by decide +kernel)

theorem no216 : NoHist vals [0, 1, 0, 17, 19, 0, 0] :=
  noHist_of_mcert vals [0, 1, 0, 17, 19, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 1, 0, 17, 19, 0, 0]) (by decide +kernel)

theorem no217 : NoHist vals [0, 1, 0, 19, 17, 0, 0] :=
  noHist_of_mcert vals [0, 1, 0, 19, 17, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 1, 0, 19, 17, 0, 0]) (by decide +kernel)

theorem no218 : NoHist vals [0, 1, 0, 21, 15, 0, 0] :=
  noHist_of_mcert vals [0, 1, 0, 21, 15, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 1, 0, 21, 15, 0, 0]) (by decide +kernel)

theorem no220 : NoHist vals [0, 1, 0, 23, 13, 0, 0] :=
  noHist_of_mcert vals [0, 1, 0, 23, 13, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 1, 0, 23, 13, 0, 0]) (by decide +kernel)

theorem no222 : NoHist vals [0, 1, 0, 25, 11, 0, 0] :=
  noHist_of_mcert vals [0, 1, 0, 25, 11, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 1, 0, 25, 11, 0, 0]) (by decide +kernel)

theorem no224 : NoHist vals [0, 1, 0, 27, 9, 0, 0] :=
  noHist_of_mcert vals [0, 1, 0, 27, 9, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 1, 0, 27, 9, 0, 0]) (by decide +kernel)

theorem no227 : NoHist vals [0, 1, 0, 29, 7, 0, 0] :=
  noHist_of_mcert vals [0, 1, 0, 29, 7, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 1, 0, 29, 7, 0, 0]) (by decide +kernel)

theorem no230 : NoHist vals [0, 1, 0, 31, 5, 0, 0] :=
  noHist_of_mcert vals [0, 1, 0, 31, 5, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 1, 0, 31, 5, 0, 0]) (by decide +kernel)

theorem no233 : NoHist vals [0, 1, 0, 33, 3, 0, 0] :=
  noHist_of_mcert vals [0, 1, 0, 33, 3, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 1, 0, 33, 3, 0, 0]) (by decide +kernel)

theorem no265 : NoHist vals [0, 2, 0, 30, 5, 0, 0] :=
  noHist_of_mcert vals [0, 2, 0, 30, 5, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 2, 0, 30, 5, 0, 0]) (by decide +kernel)

theorem no266 : NoHist vals [0, 2, 0, 32, 3, 0, 0] :=
  noHist_of_mcert vals [0, 2, 0, 32, 3, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 2, 0, 32, 3, 0, 0]) (by decide +kernel)

theorem no267 : NoHist vals [0, 2, 0, 34, 1, 0, 0] :=
  noHist_of_mcert vals [0, 2, 0, 34, 1, 0, 0] vals_nodup vals_len (c := evalParam monos9 prows9 [0, 2, 0, 34, 1, 0, 0]) (by decide +kernel)

/-- Parametric leaf 10: 10 histograms with 4 degree classes, 52 rows. -/
def monos10 : List (List ℕ) := [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 2, 0], [1, 0, 0], [1, 0, 1], [1, 1, 0], [2, 0, 0]]

def prows10 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 1 0 0 0, [(0, -36297), (3, -1000)]),
    (.page 0 1 0 0 1, [(0, 30747), (3, 1000)]),
    (.page 0 1 0 1 0, [(0, 6956)]),
    (.page 0 1 1 0 0, [(0, -34558), (3, -952)]),
    (.page 0 1 1 0 1, [(0, 32486), (3, 1048)]),
    (.page 0 1 1 1 0, [(0, 6956)]),
    (.page 0 3 0 0 0, [(0, 53539)]),
    (.page 0 3 0 0 1, [(0, -65083)]),
    (.page 0 3 0 1 1, [(0, 12876)]),
    (.page 0 3 1 0 0, [(0, 67044)]),
    (.page 0 3 1 0 1, [(0, -50283)]),
    (.page 1 1 0 0 0, [(0, -37)]),
    (.page 1 1 0 1 1, [(0, 37)]),
    (.page 1 1 1 0 0, [(0, -37)]),
    (.page 1 1 1 1 1, [(0, 37)]),
    (.rho 0, [(0, 74000), (3, 2000)]),
    (.triples 1 1 1, [(0, 37)]),
    (.triples 1 1 2, [(0, 185)]),
    (.triples 1 1 3, [(0, 74)]),
    (.triples 1 2 2, [(0, 111)]),
    (.wedge 0 1 0 1 0, [(0, 3959)]),
    (.wedge 0 1 0 1 1, [(0, 370), (3, -55)]),
    (.wedge 0 1 1 1 1, [(0, -1887), (3, -8)]),
    (.wedge 0 1 1 2 0, [(0, -2997), (1, -53)]),
    (.wedge 0 1 1 3 0, [(0, -23717)]),
    (.wedge 1 0 0 1 0, [(0, 32375), (3, 1000)]),
    (.wedge 1 0 0 1 1, [(0, -34669), (3, -1000)]),
    (.wedge 1 0 0 3 0, [(0, -74000)]),
    (.wedge 1 0 0 3 1, [(0, 57498)]),
    (.wedge 1 0 1 1 0, [(0, -4847), (1, -8)]),
    (.wedge 1 0 1 1 1, [(0, 1813), (3, 8)]),
    (.wedge 1 1 0 1 0, [(0, 74)]),
    (.wedge 1 1 0 1 1, [(0, 111)]),
    (.wedge 1 1 0 2 1, [(0, 148)]),
    (.wedge 1 1 0 3 1, [(0, 148)]),
    (.wedge 1 1 1 2 1, [(0, 111)]),
    (.wedge 1 1 1 3 1, [(0, 148)]),
    (.wedge 1 2 0 2 0, [(0, -111)]),
    (.wedge 1 2 1 2 1, [(0, 111)]),
    (.wedge 2 0 0 1 0, [(0, 39442), (3, 899)]),
    (.wedge 2 0 0 1 1, [(0, -27602), (3, -1101)]),
    (.wedge 2 0 0 3 0, [(0, -53539)]),
    (.wedge 2 0 0 3 1, [(0, 65083)]),
    (.wedge 2 0 1 1 0, [(0, -6956)]),
    (.wedge 2 1 0 1 0, [(0, 222)]),
    (.wedge 2 1 0 1 1, [(0, 222)]),
    (.wedge 2 1 0 2 0, [(0, 222)]),
    (.wedge 2 1 0 2 1, [(0, 222)]),
    (.wedge 3 0 0 1 0, [(0, 58312), (3, 952)]),
    (.wedge 3 0 0 1 1, [(0, -21608), (3, -1048)]),
    (.wedge 3 1 0 1 0, [(0, 111)]),
    (.wedge 3 1 1 1 1, [(0, -111)])]

theorem no219 : NoHist vals [0, 1, 0, 22, 13, 1, 0] :=
  noHist_of_mcert vals [0, 1, 0, 22, 13, 1, 0] vals_nodup vals_len (c := evalParam monos10 prows10 [0, 1, 0, 22, 13, 1, 0]) (by decide +kernel)

theorem no221 : NoHist vals [0, 1, 0, 24, 11, 1, 0] :=
  noHist_of_mcert vals [0, 1, 0, 24, 11, 1, 0] vals_nodup vals_len (c := evalParam monos10 prows10 [0, 1, 0, 24, 11, 1, 0]) (by decide +kernel)

theorem no223 : NoHist vals [0, 1, 0, 26, 9, 1, 0] :=
  noHist_of_mcert vals [0, 1, 0, 26, 9, 1, 0] vals_nodup vals_len (c := evalParam monos10 prows10 [0, 1, 0, 26, 9, 1, 0]) (by decide +kernel)

theorem no225 : NoHist vals [0, 1, 0, 28, 7, 1, 0] :=
  noHist_of_mcert vals [0, 1, 0, 28, 7, 1, 0] vals_nodup vals_len (c := evalParam monos10 prows10 [0, 1, 0, 28, 7, 1, 0]) (by decide +kernel)

theorem no226 : NoHist vals [0, 1, 0, 29, 5, 2, 0] :=
  noHist_of_mcert vals [0, 1, 0, 29, 5, 2, 0] vals_nodup vals_len (c := evalParam monos10 prows10 [0, 1, 0, 29, 5, 2, 0]) (by decide +kernel)

theorem no228 : NoHist vals [0, 1, 0, 30, 5, 1, 0] :=
  noHist_of_mcert vals [0, 1, 0, 30, 5, 1, 0] vals_nodup vals_len (c := evalParam monos10 prows10 [0, 1, 0, 30, 5, 1, 0]) (by decide +kernel)

theorem no229 : NoHist vals [0, 1, 0, 31, 3, 2, 0] :=
  noHist_of_mcert vals [0, 1, 0, 31, 3, 2, 0] vals_nodup vals_len (c := evalParam monos10 prows10 [0, 1, 0, 31, 3, 2, 0]) (by decide +kernel)

theorem no231 : NoHist vals [0, 1, 0, 32, 3, 1, 0] :=
  noHist_of_mcert vals [0, 1, 0, 32, 3, 1, 0] vals_nodup vals_len (c := evalParam monos10 prows10 [0, 1, 0, 32, 3, 1, 0]) (by decide +kernel)

theorem no232 : NoHist vals [0, 1, 0, 33, 1, 2, 0] :=
  noHist_of_mcert vals [0, 1, 0, 33, 1, 2, 0] vals_nodup vals_len (c := evalParam monos10 prows10 [0, 1, 0, 33, 1, 2, 0]) (by decide +kernel)

theorem no234 : NoHist vals [0, 1, 0, 34, 1, 1, 0] :=
  noHist_of_mcert vals [0, 1, 0, 34, 1, 1, 0] vals_nodup vals_len (c := evalParam monos10 prows10 [0, 1, 0, 34, 1, 1, 0]) (by decide +kernel)

/-- Parametric leaf 11: 6 histograms with 3 degree classes, 42 rows. -/
def monos11 : List (List ℕ) := [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [2, 0]]

def prows11 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 1 0 0 0, [(0, -30)]),
    (.page 0 1 0 1 0, [(0, 38)]),
    (.page 0 1 1 0 0, [(0, -32)]),
    (.page 0 1 1 1 0, [(0, 36)]),
    (.page 0 2 0 0 0, [(0, 705)]),
    (.page 0 2 0 0 1, [(0, -784)]),
    (.page 0 2 1 0 0, [(0, 1051)]),
    (.page 0 2 1 0 1, [(0, -700)]),
    (.page 2 2 0 0 1, [(0, 1368)]),
    (.page 2 2 0 1 1, [(0, -632)]),
    (.rho 0, [(0, 68)]),
    (.rho 2, [(0, 2000)]),
    (.triples 0 2 2, [(0, -632)]),
    (.triples 1 1 1, [(0, 1)]),
    (.triples 1 1 2, [(0, 12)]),
    (.wedge 0 0 0 1 0, [(0, 32)]),
    (.wedge 0 0 0 2 1, [(0, 700)]),
    (.wedge 0 0 1 1 0, [(0, -36)]),
    (.wedge 0 1 0 2 0, [(0, -65)]),
    (.wedge 0 1 1 2 1, [(0, 148)]),
    (.wedge 1 0 0 1 0, [(0, 30)]),
    (.wedge 1 0 0 2 0, [(0, -610)]),
    (.wedge 1 0 0 2 1, [(0, 700)]),
    (.wedge 1 0 1 1 0, [(0, -36)]),
    (.wedge 1 0 1 2 0, [(0, 295)]),
    (.wedge 1 0 1 2 1, [(0, -148)]),
    (.wedge 1 1 0 1 0, [(0, 1)]),
    (.wedge 1 1 0 1 1, [(0, 2)]),
    (.wedge 1 1 0 2 0, [(0, -11)]),
    (.wedge 1 1 0 2 1, [(0, -15)]),
    (.wedge 1 1 1 1 1, [(0, 1)]),
    (.wedge 1 1 1 2 0, [(0, -11)]),
    (.wedge 1 1 1 2 1, [(0, -15)]),
    (.wedge 1 2 0 2 1, [(0, -581)]),
    (.wedge 1 2 1 2 1, [(0, 1419)]),
    (.wedge 2 0 0 1 1, [(0, 148)]),
    (.wedge 2 0 1 1 0, [(0, -479)]),
    (.wedge 2 1 0 1 0, [(0, 23)]),
    (.wedge 2 1 0 1 1, [(0, 51)]),
    (.wedge 2 1 0 2 1, [(0, 581)]),
    (.wedge 2 1 1 1 1, [(0, 27)]),
    (.wedge 2 1 1 2 0, [(0, -787)])]

theorem no111 : NoHist vals [0, 0, 1, 32, 0, 4, 0] :=
  noHist_of_mcert vals [0, 0, 1, 32, 0, 4, 0] vals_nodup vals_len (c := evalParam monos11 prows11 [0, 0, 1, 32, 0, 4, 0]) (by decide +kernel)

theorem no115 : NoHist vals [0, 0, 1, 33, 0, 3, 0] :=
  noHist_of_mcert vals [0, 0, 1, 33, 0, 3, 0] vals_nodup vals_len (c := evalParam monos11 prows11 [0, 0, 1, 33, 0, 3, 0]) (by decide +kernel)

theorem no118 : NoHist vals [0, 0, 1, 34, 0, 2, 0] :=
  noHist_of_mcert vals [0, 0, 1, 34, 0, 2, 0] vals_nodup vals_len (c := evalParam monos11 prows11 [0, 0, 1, 34, 0, 2, 0]) (by decide +kernel)

theorem no179 : NoHist vals [0, 0, 3, 32, 0, 2, 0] :=
  noHist_of_mcert vals [0, 0, 3, 32, 0, 2, 0] vals_nodup vals_len (c := evalParam monos11 prows11 [0, 0, 3, 32, 0, 2, 0]) (by decide +kernel)

theorem no182 : NoHist vals [0, 0, 3, 33, 0, 1, 0] :=
  noHist_of_mcert vals [0, 0, 3, 33, 0, 1, 0] vals_nodup vals_len (c := evalParam monos11 prows11 [0, 0, 3, 33, 0, 1, 0]) (by decide +kernel)

theorem no207 : NoHist vals [0, 0, 5, 31, 0, 1, 0] :=
  noHist_of_mcert vals [0, 0, 5, 31, 0, 1, 0] vals_nodup vals_len (c := evalParam monos11 prows11 [0, 0, 5, 31, 0, 1, 0]) (by decide +kernel)

/-- Parametric leaf 12: 6 histograms with 5 degree classes, 114 rows. -/
def monos12 : List (List ℕ) := [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 2], [0, 0, 1, 0], [0, 0, 1, 1], [0, 0, 2, 0], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0], [0, 2, 0, 0], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 1, 0], [1, 1, 0, 0], [2, 0, 0, 0]]

def prows12 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 2 0 0 0, [(0, -265586), (1, -3071)]),
    (.page 0 2 0 1 0, [(0, 331298), (1, 3848)]),
    (.page 0 2 1 0 0, [(0, -250527), (1, -2923)]),
    (.page 0 2 1 1 0, [(0, 343619), (1, 4033)]),
    (.page 0 4 0 0 0, [(0, 3274648), (5, 3329)]),
    (.page 0 4 0 0 1, [(0, -2638063), (3, -121138)]),
    (.page 0 4 1 0 0, [(0, 1852257), (5, 4019)]),
    (.page 0 4 1 0 1, [(0, -358678), (3, -168794)]),
    (.page 0 4 1 1 1, [(0, 2638063)]),
    (.page 1 2 0 0 1, [(0, 154697), (3, -370)]),
    (.page 1 2 0 1 1, [(0, -173863), (3, 407)]),
    (.page 1 2 1 0 0, [(0, -156066), (3, 370)]),
    (.page 1 2 1 1 0, [(0, 172494), (3, -407)]),
    (.page 1 4 0 0 0, [(0, 2943350)]),
    (.page 1 4 0 0 1, [(0, -2579196)]),
    (.page 1 4 0 1 0, [(0, -1036333)]),
    (.page 1 4 1 0 0, [(0, 3647016)]),
    (.page 1 4 1 0 1, [(0, -985680)]),
    (.page 1 4 1 1 0, [(0, -1927552)]),
    (.page 2 2 0 0 1, [(0, -1369)]),
    (.page 2 2 1 0 1, [(0, -1369)]),
    (.page 2 2 1 1 1, [(0, 1369)]),
    (.page 2 3 0 0 0, [(0, 116365)]),
    (.page 2 3 0 0 1, [(0, -146483)]),
    (.page 2 3 1 0 0, [(0, 151959)]),
    (.page 2 3 1 0 1, [(0, -110889)]),
    (.page 3 4 0 0 0, [(3, -101084), (5, 1720)]),
    (.page 3 4 0 0 1, [(0, 945979), (3, 21016)]),
    (.page 3 4 0 1 0, [(0, 3406072), (3, -22311)]),
    (.page 3 4 0 1 1, [(0, -1062344)]),
    (.page 3 4 1 0 0, [(0, -2247898), (3, 14282)]),
    (.page 3 4 1 1 0, [(0, 2416285)]),
    (.page 3 4 1 1 1, [(0, -2180817), (3, -14282)]),
    (.rho 0, [(0, 654382)]),
    (.rho 1, [(0, 310763)]),
    (.rho 2, [(0, -2738)]),
    (.rho 4, [(0, 6845000)]),
    (.triples 1 2 2, [(0, 12321)]),
    (.triples 2 2 2, [(0, 4107)]),
    (.triples 2 3 3, [(0, 27380)]),
    (.wedge 0 1 0 2 0, [(0, 143745)]),
    (.wedge 0 1 0 2 1, [(0, 116365)]),
    (.wedge 0 1 1 2 0, [(0, -184815)]),
    (.wedge 0 1 1 4 0, [(0, 1927552)]),
    (.wedge 0 2 0 2 1, [(0, 1369)]),
    (.wedge 0 2 0 3 0, [(0, -46546), (3, -3848)]),
    (.wedge 0 2 0 3 1, [(0, 158804)]),
    (.wedge 0 2 0 4 1, [(0, 358678), (3, 47656)]),
    (.wedge 0 3 0 4 1, [(0, -3366371)]),
    (.wedge 1 0 0 4 1, [(0, 6745063)]),
    (.wedge 1 0 1 2 0, [(0, -194398)]),
    (.wedge 1 2 0 2 0, [(0, -184815), (3, 777)]),
    (.wedge 1 2 0 2 1, [(0, 157435)]),
    (.wedge 1 2 0 3 0, [(0, -272431)]),
    (.wedge 1 2 0 3 1, [(0, 284752)]),
    (.wedge 1 2 1 2 1, [(0, 10952)]),
    (.wedge 1 2 1 4 1, [(0, 1289598)]),
    (.wedge 1 3 0 4 1, [(0, -3469046)]),
    (.wedge 1 3 1 4 1, [(0, 4124797)]),
    (.wedge 2 0 0 1 0, [(0, 139638)]),
    (.wedge 2 0 0 2 0, [(0, 264217), (1, 3071)]),
    (.wedge 2 0 0 4 0, [(0, -2950195), (5, -4774)]),
    (.wedge 2 0 0 4 1, [(3, 121138)]),
    (.wedge 2 0 1 2 0, [(0, -344988), (1, -4033)]),
    (.wedge 2 0 1 4 1, [(0, -2638063)]),
    (.wedge 2 1 0 2 0, [(0, 195767), (3, -777)]),
    (.wedge 2 1 0 2 1, [(0, 42439), (3, -407)]),
    (.wedge 2 1 0 4 0, [(0, -2943350)]),
    (.wedge 2 1 0 4 1, [(0, 1159543), (3, -407)]),
    (.wedge 2 1 1 2 0, [(0, -172494), (3, 407)]),
    (.wedge 2 1 1 4 0, [(0, 1181447)]),
    (.wedge 2 1 1 4 1, [(0, -1288229)]),
    (.wedge 2 2 0 2 0, [(0, 4107)]),
    (.wedge 2 2 0 2 1, [(0, 10952)]),
    (.wedge 2 2 0 3 0, [(0, -151959)]),
    (.wedge 2 2 0 3 1, [(0, 146483)]),
    (.wedge 2 2 1 2 1, [(0, 2738)]),
    (.wedge 2 2 1 3 0, [(0, -34225)]),
    (.wedge 2 2 1 3 1, [(0, 35594)]),
    (.wedge 2 3 0 4 0, [(0, 2785915), (3, -26529)]),
    (.wedge 2 3 0 4 1, [(0, -588670), (3, -21016)]),
    (.wedge 2 3 1 3 1, [(0, 35594)]),
    (.wedge 2 3 1 4 0, [(0, -1753689), (3, -18352)]),
    (.wedge 2 3 1 4 1, [(0, 1418284)]),
    (.wedge 3 0 0 2 0, [(0, 318977)]),
    (.wedge 3 0 0 4 0, [(0, -2694192)]),
    (.wedge 3 0 0 4 1, [(0, 3725049), (3, 168794)]),
    (.wedge 3 0 1 2 0, [(0, -344988), (1, -3848)]),
    (.wedge 3 0 1 4 0, [(0, 1062344)]),
    (.wedge 3 1 0 2 0, [(0, 156066)]),
    (.wedge 3 1 0 4 1, [(0, 4454726)]),
    (.wedge 3 1 1 2 0, [(0, -139638)]),
    (.wedge 3 1 1 4 1, [(0, -1514114)]),
    (.wedge 3 2 0 2 0, [(0, 34225)]),
    (.wedge 3 2 0 3 0, [(0, -88985)]),
    (.wedge 3 2 0 3 1, [(0, 173863)]),
    (.wedge 3 2 1 2 1, [(0, -36963)]),
    (.wedge 3 2 1 3 0, [(0, -6845)]),
    (.wedge 3 2 1 3 1, [(0, -6845)]),
    (.wedge 3 3 0 4 0, [(0, 1648276), (3, 8177)]),
    (.wedge 3 3 0 4 1, [(0, -1477151)]),
    (.wedge 3 3 1 4 0, [(0, -2429975)]),
    (.wedge 3 3 1 4 1, [(0, -171125), (3, 47989)]),
    (.wedge 4 0 0 2 0, [(5, 1391)]),
    (.wedge 4 0 0 2 1, [(0, 2638063)]),
    (.wedge 4 0 1 2 0, [(0, -351833)]),
    (.wedge 4 1 0 2 1, [(0, 1288229)]),
    (.wedge 4 1 1 2 0, [(0, -703666)]),
    (.wedge 4 2 0 2 1, [(0, 2738)]),
    (.wedge 4 2 0 3 0, [(0, -1804342), (3, 40663)]),
    (.wedge 4 2 1 3 0, [(0, -357309)]),
    (.wedge 4 2 1 3 1, [(0, 588670), (3, 21016)]),
    (.wedge 4 3 0 3 0, [(0, -395641)]),
    (.wedge 4 3 1 3 1, [(0, 1477151)])]

theorem no241 : NoHist vals [0, 1, 1, 26, 8, 1, 0] :=
  noHist_of_mcert vals [0, 1, 1, 26, 8, 1, 0] vals_nodup vals_len (c := evalParam monos12 prows12 [0, 1, 1, 26, 8, 1, 0]) (by decide +kernel)

theorem no243 : NoHist vals [0, 1, 1, 28, 6, 1, 0] :=
  noHist_of_mcert vals [0, 1, 1, 28, 6, 1, 0] vals_nodup vals_len (c := evalParam monos12 prows12 [0, 1, 1, 28, 6, 1, 0]) (by decide +kernel)

theorem no245 : NoHist vals [0, 1, 1, 30, 4, 1, 0] :=
  noHist_of_mcert vals [0, 1, 1, 30, 4, 1, 0] vals_nodup vals_len (c := evalParam monos12 prows12 [0, 1, 1, 30, 4, 1, 0]) (by decide +kernel)

theorem no247 : NoHist vals [0, 1, 1, 32, 2, 1, 0] :=
  noHist_of_mcert vals [0, 1, 1, 32, 2, 1, 0] vals_nodup vals_len (c := evalParam monos12 prows12 [0, 1, 1, 32, 2, 1, 0]) (by decide +kernel)

theorem no256 : NoHist vals [0, 1, 2, 30, 3, 1, 0] :=
  noHist_of_mcert vals [0, 1, 2, 30, 3, 1, 0] vals_nodup vals_len (c := evalParam monos12 prows12 [0, 1, 2, 30, 3, 1, 0]) (by decide +kernel)

theorem no258 : NoHist vals [0, 1, 2, 32, 1, 1, 0] :=
  noHist_of_mcert vals [0, 1, 2, 32, 1, 1, 0] vals_nodup vals_len (c := evalParam monos12 prows12 [0, 1, 2, 32, 1, 1, 0]) (by decide +kernel)

/-- Parametric leaf 13: 5 histograms with 3 degree classes, 20 rows. -/
def monos13 : List (List ℕ) := [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [2, 0]]

def prows13 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 2 0 0 0, [(0, 27)]),
    (.page 0 2 0 0 1, [(0, -100)]),
    (.page 0 2 0 1 1, [(0, 45)]),
    (.page 0 2 1 0 0, [(0, 34)]),
    (.page 0 2 1 0 1, [(0, -54)]),
    (.page 0 2 1 1 1, [(0, 84)]),
    (.triples 0 0 1, [(0, 1)]),
    (.wedge 0 0 0 1 1, [(0, 2)]),
    (.wedge 0 0 0 2 0, [(0, -26)]),
    (.wedge 0 0 0 2 1, [(0, 64)]),
    (.wedge 0 0 1 1 1, [(0, 2)]),
    (.wedge 0 0 1 2 1, [(0, -74)]),
    (.wedge 0 1 0 2 1, [(0, -22)]),
    (.wedge 1 0 0 0 0, [(0, 1)]),
    (.wedge 1 0 0 2 0, [(0, -12)]),
    (.wedge 1 0 0 2 1, [(0, 76)]),
    (.wedge 1 0 1 2 1, [(0, -74)]),
    (.wedge 2 0 0 0 1, [(0, 29)]),
    (.wedge 2 0 0 1 1, [(0, 30)]),
    (.wedge 2 0 1 0 1, [(0, -10)])]

theorem no021 : NoHist vals [0, 0, 0, 20, 16, 0, 1] :=
  noHist_of_mcert vals [0, 0, 0, 20, 16, 0, 1] vals_nodup vals_len (c := evalParam monos13 prows13 [0, 0, 0, 20, 16, 0, 1]) (by decide +kernel)

theorem no026 : NoHist vals [0, 0, 0, 22, 14, 0, 1] :=
  noHist_of_mcert vals [0, 0, 0, 22, 14, 0, 1] vals_nodup vals_len (c := evalParam monos13 prows13 [0, 0, 0, 22, 14, 0, 1]) (by decide +kernel)

theorem no031 : NoHist vals [0, 0, 0, 24, 12, 0, 1] :=
  noHist_of_mcert vals [0, 0, 0, 24, 12, 0, 1] vals_nodup vals_len (c := evalParam monos13 prows13 [0, 0, 0, 24, 12, 0, 1]) (by decide +kernel)

theorem no036 : NoHist vals [0, 0, 0, 26, 10, 0, 1] :=
  noHist_of_mcert vals [0, 0, 0, 26, 10, 0, 1] vals_nodup vals_len (c := evalParam monos13 prows13 [0, 0, 0, 26, 10, 0, 1]) (by decide +kernel)

theorem no043 : NoHist vals [0, 0, 0, 28, 8, 0, 1] :=
  noHist_of_mcert vals [0, 0, 0, 28, 8, 0, 1] vals_nodup vals_len (c := evalParam monos13 prows13 [0, 0, 0, 28, 8, 0, 1]) (by decide +kernel)

/-- Parametric leaf 14: 4 histograms with 4 degree classes, 42 rows. -/
def monos14 : List (List ℕ) := [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 2, 0], [1, 0, 0], [1, 0, 1], [1, 1, 0], [2, 0, 0]]

def prows14 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 3 1 1 0, [(0, -22)]),
    (.page 0 3 1 1 1, [(0, 104)]),
    (.page 1 3 0 1 0, [(0, -15)]),
    (.page 1 3 0 1 1, [(0, 6)]),
    (.page 1 3 1 0 0, [(0, 13)]),
    (.page 1 3 1 0 1, [(0, -1)]),
    (.page 1 3 1 1 0, [(0, -6)]),
    (.page 2 3 0 0 0, [(0, -4)]),
    (.page 2 3 0 0 1, [(0, 104)]),
    (.page 2 3 0 1 0, [(0, 63)]),
    (.page 2 3 0 1 1, [(0, -78)]),
    (.page 2 3 1 1 0, [(0, 31)]),
    (.page 2 3 1 1 1, [(0, -57)]),
    (.rho 3, [(0, 300)]),
    (.triples 1 1 2, [(0, 1)]),
    (.wedge 0 2 0 2 0, [(0, -1)]),
    (.wedge 0 2 1 3 1, [(0, 100)]),
    (.wedge 1 0 0 3 1, [(0, 1)]),
    (.wedge 1 0 1 3 0, [(0, 16)]),
    (.wedge 1 0 1 3 1, [(0, -105)]),
    (.wedge 1 1 0 2 1, [(0, 3)]),
    (.wedge 1 1 0 3 0, [(0, -15)]),
    (.wedge 1 1 0 3 1, [(0, 1)]),
    (.wedge 1 1 1 2 1, [(0, 3)]),
    (.wedge 1 2 0 3 0, [(0, 4)]),
    (.wedge 1 2 0 3 1, [(0, -117)]),
    (.wedge 1 2 1 3 0, [(0, -49)]),
    (.wedge 1 2 1 3 1, [(0, 84)]),
    (.wedge 2 0 0 2 0, [(0, 1)]),
    (.wedge 2 1 0 1 0, [(0, 1)]),
    (.wedge 2 1 0 1 1, [(0, -1)]),
    (.wedge 2 1 1 1 1, [(0, -2)]),
    (.wedge 2 2 0 3 0, [(0, 56)]),
    (.wedge 2 2 1 3 0, [(0, -11)]),
    (.wedge 2 2 1 3 1, [(0, 57)]),
    (.wedge 3 0 0 1 1, [(0, 111)]),
    (.wedge 3 0 0 2 0, [(0, 4)]),
    (.wedge 3 0 1 1 1, [(0, 1)]),
    (.wedge 3 1 0 1 0, [(0, 15)]),
    (.wedge 3 1 0 2 1, [(0, 11)]),
    (.wedge 3 1 1 2 1, [(0, 119)]),
    (.wedge 3 2 0 2 0, [(0, -53)])]

theorem no091 : NoHist vals [0, 0, 1, 24, 11, 0, 1] :=
  noHist_of_mcert vals [0, 0, 1, 24, 11, 0, 1] vals_nodup vals_len (c := evalParam monos14 prows14 [0, 0, 1, 24, 11, 0, 1]) (by decide +kernel)

theorem no096 : NoHist vals [0, 0, 1, 26, 9, 0, 1] :=
  noHist_of_mcert vals [0, 0, 1, 26, 9, 0, 1] vals_nodup vals_len (c := evalParam monos14 prows14 [0, 0, 1, 26, 9, 0, 1]) (by decide +kernel)

theorem no101 : NoHist vals [0, 0, 1, 28, 7, 0, 1] :=
  noHist_of_mcert vals [0, 0, 1, 28, 7, 0, 1] vals_nodup vals_len (c := evalParam monos14 prows14 [0, 0, 1, 28, 7, 0, 1]) (by decide +kernel)

theorem no144 : NoHist vals [0, 0, 2, 28, 6, 0, 1] :=
  noHist_of_mcert vals [0, 0, 2, 28, 6, 0, 1] vals_nodup vals_len (c := evalParam monos14 prows14 [0, 0, 2, 28, 6, 0, 1]) (by decide +kernel)

/-- Parametric leaf 15: 2 histograms with 2 degree classes, 19 rows. -/
def monos15 : List (List ℕ) := [[0], [1], [2]]

def prows15 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 1 0 0 1, [(0, -234)]),
    (.page 0 1 0 1 0, [(0, -1737)]),
    (.page 0 1 0 1 1, [(0, 2000)]),
    (.page 0 1 1 0 0, [(0, 1737)]),
    (.page 0 1 1 0 1, [(0, -1820)]),
    (.page 0 1 1 1 0, [(0, -110)]),
    (.page 0 1 1 1 1, [(0, 303)]),
    (.triples 1 1 1, [(0, 1)]),
    (.wedge 0 0 0 1 0, [(0, -1737)]),
    (.wedge 0 0 0 1 1, [(0, 1820)]),
    (.wedge 0 0 1 1 1, [(0, -303)]),
    (.wedge 0 1 1 1 1, [(0, 110)]),
    (.wedge 1 0 0 0 0, [(0, 1737)]),
    (.wedge 1 0 0 0 1, [(0, -1586)]),
    (.wedge 1 0 0 1 1, [(0, 234)]),
    (.wedge 1 0 1 1 1, [(0, -414)]),
    (.wedge 1 1 0 1 0, [(0, 1)]),
    (.wedge 1 1 0 1 1, [(0, 3)]),
    (.wedge 1 1 1 1 1, [(0, 1)])]

theorem no208 : NoHist vals [0, 0, 5, 32, 0, 0, 0] :=
  noHist_of_mcert vals [0, 0, 5, 32, 0, 0, 0] vals_nodup vals_len (c := evalParam monos15 prows15 [0, 0, 5, 32, 0, 0, 0]) (by decide +kernel)

theorem no214 : NoHist vals [0, 0, 7, 30, 0, 0, 0] :=
  noHist_of_mcert vals [0, 0, 7, 30, 0, 0, 0] vals_nodup vals_len (c := evalParam monos15 prows15 [0, 0, 7, 30, 0, 0, 0]) (by decide +kernel)

/-- Parametric leaf 16: 2 histograms with 4 degree classes, 25 rows. -/
def monos16 : List (List ℕ) := [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 2, 0], [1, 0, 0], [1, 0, 1], [1, 1, 0], [2, 0, 0]]

def prows16 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 3 0 0 1, [(0, -437)]),
    (.page 0 3 0 1 1, [(0, 291)]),
    (.page 0 3 1 0 1, [(0, -231)]),
    (.page 0 3 1 1 1, [(0, 500)]),
    (.triples 0 0 0, [(0, 1)]),
    (.wedge 0 0 0 0 0, [(0, 1)]),
    (.wedge 0 0 0 0 1, [(0, 3)]),
    (.wedge 0 0 0 2 0, [(0, -12)]),
    (.wedge 0 0 0 2 1, [(0, 16)]),
    (.wedge 0 0 0 3 0, [(0, -52)]),
    (.wedge 0 0 0 3 1, [(0, 317)]),
    (.wedge 0 0 1 0 1, [(0, 1)]),
    (.wedge 0 0 1 2 0, [(0, -12)]),
    (.wedge 0 0 1 2 1, [(0, 16)]),
    (.wedge 0 0 1 3 0, [(0, -49)]),
    (.wedge 0 0 1 3 1, [(0, -414)]),
    (.wedge 1 0 0 3 1, [(0, 377)]),
    (.wedge 1 0 1 3 1, [(0, -350)]),
    (.wedge 2 0 0 0 0, [(0, 12)]),
    (.wedge 2 0 0 3 1, [(0, 437)]),
    (.wedge 2 0 1 0 1, [(0, -16)]),
    (.wedge 3 0 0 0 0, [(0, 52)]),
    (.wedge 3 0 0 0 1, [(0, 172)]),
    (.wedge 3 0 0 1 1, [(0, 59)]),
    (.wedge 3 0 1 0 1, [(0, -86)])]

theorem no039 : NoHist vals [0, 0, 0, 27, 8, 1, 1] :=
  noHist_of_mcert vals [0, 0, 0, 27, 8, 1, 1] vals_nodup vals_len (c := evalParam monos16 prows16 [0, 0, 0, 27, 8, 1, 1]) (by decide +kernel)

theorem no046 : NoHist vals [0, 0, 0, 29, 6, 1, 1] :=
  noHist_of_mcert vals [0, 0, 0, 29, 6, 1, 1] vals_nodup vals_len (c := evalParam monos16 prows16 [0, 0, 0, 29, 6, 1, 1]) (by decide +kernel)

/-- Parametric leaf 17: 2 histograms with 4 degree classes, 19 rows. -/
def monos17 : List (List ℕ) := [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 2, 0], [1, 0, 0], [1, 0, 1], [1, 1, 0], [2, 0, 0]]

def prows17 : List (Tag × List (ℕ × ℤ)) :=
  [(.triples 2 2 2, [(0, 1)]),
    (.wedge 0 2 0 2 0, [(0, -28)]),
    (.wedge 0 2 0 2 1, [(0, 8)]),
    (.wedge 0 2 0 3 1, [(0, 1000)]),
    (.wedge 0 2 1 2 1, [(0, 36)]),
    (.wedge 0 2 1 3 1, [(0, 1000)]),
    (.wedge 2 0 0 2 0, [(0, 28)]),
    (.wedge 2 0 0 2 1, [(0, 28)]),
    (.wedge 2 0 1 2 0, [(0, -36)]),
    (.wedge 2 0 1 2 1, [(0, -36)]),
    (.wedge 2 2 0 2 0, [(0, 1)]),
    (.wedge 2 2 0 2 1, [(0, 2)]),
    (.wedge 2 2 0 3 0, [(0, -64)]),
    (.wedge 2 2 1 2 1, [(0, 1)]),
    (.wedge 2 2 1 3 0, [(0, -64)]),
    (.wedge 3 0 1 2 0, [(0, -1000)]),
    (.wedge 3 0 1 2 1, [(0, -1000)]),
    (.wedge 3 2 0 2 0, [(0, 64)]),
    (.wedge 3 2 0 2 1, [(0, 64)])]

theorem no248 : NoHist vals [0, 1, 1, 33, 0, 2, 0] :=
  noHist_of_mcert vals [0, 1, 1, 33, 0, 2, 0] vals_nodup vals_len (c := evalParam monos17 prows17 [0, 1, 1, 33, 0, 2, 0]) (by decide +kernel)

theorem no250 : NoHist vals [0, 1, 1, 34, 0, 1, 0] :=
  noHist_of_mcert vals [0, 1, 1, 34, 0, 1, 0] vals_nodup vals_len (c := evalParam monos17 prows17 [0, 1, 1, 34, 0, 1, 0]) (by decide +kernel)

/-- Parametric leaf 18: 2 histograms with 3 degree classes, 38 rows. -/
def monos18 : List (List ℕ) := [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [2, 0]]

def prows18 : List (Tag × List (ℕ × ℤ)) :=
  [(.page 0 1 1 1 0, [(0, 7918)]),
    (.page 0 1 1 1 1, [(0, -10582)]),
    (.page 0 2 0 0 0, [(0, 18500), (1, 58)]),
    (.page 0 2 0 0 1, [(0, -16169)]),
    (.page 0 2 0 1 0, [(0, -6586)]),
    (.page 0 2 0 1 1, [(0, 4070)]),
    (.page 0 2 1 0 0, [(0, 7215)]),
    (.page 0 2 1 0 1, [(0, -6586)]),
    (.page 0 2 1 1 0, [(0, -14504)]),
    (.page 0 2 1 1 1, [(0, 17094)]),
    (.page 2 2 0 0 0, [(0, 37)]),
    (.page 2 2 0 0 1, [(0, 3478)]),
    (.page 2 2 0 1 1, [(0, -3145)]),
    (.page 2 2 1 0 0, [(0, -814)]),
    (.page 2 2 1 0 1, [(0, 2590)]),
    (.page 2 2 1 1 1, [(0, -3145)]),
    (.rho 0, [(0, 18500)]),
    (.rho 2, [(0, 14948)]),
    (.triples 0 0 2, [(0, -6586)]),
    (.triples 1 2 2, [(0, -259)]),
    (.triples 2 2 2, [(0, 37)]),
    (.wedge 0 1 0 2 0, [(0, 18500)]),
    (.wedge 0 2 0 2 0, [(0, -1443)]),
    (.wedge 0 2 1 2 1, [(0, 4551)]),
    (.wedge 1 0 1 1 1, [(0, 18500)]),
    (.wedge 1 0 1 2 0, [(0, 6586)]),
    (.wedge 1 0 1 2 1, [(0, -4070)]),
    (.wedge 1 2 0 2 0, [(0, 555)]),
    (.wedge 1 2 0 2 1, [(0, -3108)]),
    (.wedge 1 2 1 2 1, [(0, 2886)]),
    (.wedge 2 0 0 2 0, [(0, -17131), (1, -58)]),
    (.wedge 2 0 0 2 1, [(0, 18389)]),
    (.wedge 2 0 1 1 1, [(0, 6586)]),
    (.wedge 2 0 1 2 0, [(0, 13024), (1, 58)]),
    (.wedge 2 0 1 2 1, [(0, -18500)]),
    (.wedge 2 1 0 2 0, [(0, -851)]),
    (.wedge 2 2 0 2 1, [(0, -2516)]),
    (.wedge 2 2 1 2 1, [(0, 3182)])]

theorem no263 : NoHist vals [0, 1, 3, 33, 0, 0, 0] :=
  noHist_of_mcert vals [0, 1, 3, 33, 0, 0, 0] vals_nodup vals_len (c := evalParam monos18 prows18 [0, 1, 3, 33, 0, 0, 0]) (by decide +kernel)

theorem no268 : NoHist vals [0, 2, 1, 34, 0, 0, 0] :=
  noHist_of_mcert vals [0, 2, 1, 34, 0, 0, 0] vals_nodup vals_len (c := evalParam monos18 prows18 [0, 2, 1, 34, 0, 0, 0]) (by decide +kernel)

/-- Histogram 18: degrees 17:18,18:19. -/
def cert018 : Cert := (.split 0 17 (.leaf [(.wedge 0 0 0 1 0, -139), (.wedge 0 1 1 0 0, 2105), (.wedge 0 1 0 1 1, -2200), (.wedge 0 1 1 1 1, 556), (.wedge 1 0 1 0 0, -2083), (.wedge 1 0 0 1 1, 2917), (.wedge 1 0 1 1 0, -417), (.wedge 1 0 1 1 1, -417), (.page 0 1 1 0 0, 2895), (.page 0 1 1 0 1, -2105), (.page 1 0 0 0 0, 139), (.page 1 0 0 1 0, -2778), (.page 1 0 0 1 1, 2083), (.triples 0 1 1, 139)]) (.leaf [(.wedge 0 1 1 0 0, 84), (.wedge 0 1 0 1 1, -116), (.wedge 1 0 1 0 0, -89), (.wedge 1 0 0 1 1, 111), (.page 0 1 1 0 0, 116), (.page 0 1 1 0 1, -84), (.page 1 0 0 1 0, -111), (.page 1 0 0 1 1, 89)]))

theorem no018 : NoHist vals [0, 0, 0, 18, 19, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 18, 19, 0, 0] vals_nodup vals_len (c := cert018) (by decide +kernel)

/-- Histogram 22: degrees 17:20,18:17. -/
def cert022 : Cert := (.split 27 1 (.leaf [(.wedge 0 1 0 0 1, 3198), (.wedge 0 1 1 0 0, 40692), (.wedge 0 1 0 1 1, -58794), (.wedge 1 0 0 0 0, 159), (.wedge 1 0 0 0 1, -45655), (.wedge 1 0 1 0 1, 159), (.wedge 1 0 0 1 1, 54027), (.wedge 1 0 1 1 0, 2685), (.page 0 1 0 1 0, -3198), (.page 0 1 1 0 0, 59308), (.page 0 1 1 0 1, -40692), (.page 1 0 0 1 0, -54027), (.page 1 0 0 1 1, 45460), (.page 1 0 1 0 1, -2685), (.triples 1 0 0, 159)]) (.leaf [(.wedge 0 0 1 1 0, -1), (.wedge 0 0 1 1 1, 1), (.wedge 0 1 0 0 0, -1), (.wedge 0 1 1 0 0, 1), (.wedge 1 0 0 0 0, 1), (.wedge 1 0 1 0 1, -1)]))

theorem no022 : NoHist vals [0, 0, 0, 20, 17, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 20, 17, 0, 0] vals_nodup vals_len (c := cert022) (by decide +kernel)

/-- Histogram 27: degrees 17:22,18:15. -/
def cert027 : Cert := (.split 24 1 (.leaf [(.wedge 0 1 0 0 1, 65), (.wedge 0 1 1 0 0, 710), (.wedge 0 1 0 1 1, -1290), (.wedge 1 0 0 0 0, 3), (.wedge 1 0 0 0 1, -804), (.wedge 1 0 1 0 1, 3), (.wedge 1 0 0 1 1, 1086), (.wedge 1 0 1 1 0, 168), (.page 0 1 0 1 0, -65), (.page 0 1 1 0 0, 1187), (.page 0 1 1 0 1, -710), (.page 1 0 0 1 0, -1086), (.page 1 0 0 1 1, 914), (.page 1 0 1 0 1, -168), (.triples 1 0 0, 3)]) (.leaf [(.wedge 0 0 0 1 0, -1), (.wedge 0 0 0 1 1, 1), (.wedge 0 0 1 1 0, -1), (.wedge 0 0 1 1 1, 1), (.wedge 1 0 0 0 0, 1), (.wedge 1 0 1 0 1, -1)]))

theorem no027 : NoHist vals [0, 0, 0, 22, 15, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 22, 15, 0, 0] vals_nodup vals_len (c := cert027) (by decide +kernel)

/-- Histogram 32: degrees 17:24,18:13. -/
def cert032 : Cert := (.split 0 22 (.leaf [(.wedge 0 1 1 0 0, 3684), (.wedge 0 1 1 1 0, -6316), (.wedge 1 0 0 0 0, 217), (.wedge 1 0 0 0 1, -3454), (.wedge 1 0 1 0 1, 217), (.wedge 1 0 0 1 1, 5556), (.wedge 1 0 1 1 0, 556), (.page 0 1 1 0 0, 5760), (.page 0 1 1 0 1, -3684), (.page 1 0 0 1 0, -5556), (.page 1 0 0 1 1, 4444), (.page 1 0 1 0 1, -556), (.triples 1 0 0, 217)]) (.leaf [(.wedge 0 1 1 0 0, 204), (.wedge 0 1 1 1 0, -505), (.wedge 1 0 1 0 0, -215), (.wedge 1 0 0 1 1, 394), (.wedge 1 0 1 1 0, 100), (.page 0 1 1 0 0, 405), (.page 0 1 1 0 1, -204), (.page 1 0 0 1 0, -394), (.page 1 0 0 1 1, 315), (.page 1 0 1 0 1, -100)]))

theorem no032 : NoHist vals [0, 0, 0, 24, 13, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 24, 13, 0, 0] vals_nodup vals_len (c := cert032) (by decide +kernel)

/-- Histogram 37: degrees 17:26,18:11. -/
def cert037 : Cert := (.split 0 23 (.leaf [(.wedge 0 1 1 0 0, 142), (.wedge 0 1 0 1 1, -308), (.wedge 1 0 0 0 0, 9), (.wedge 1 0 0 0 1, -132), (.wedge 1 0 1 0 1, 9), (.wedge 1 0 0 1 1, 250), (.wedge 1 0 1 1 0, 50), (.page 0 1 1 0 0, 258), (.page 0 1 1 0 1, -142), (.page 1 0 0 1 0, -250), (.page 1 0 0 1 1, 200), (.page 1 0 1 0 1, -50), (.triples 1 0 0, 9)]) (.leaf [(.wedge 0 1 1 0 0, 12632), (.wedge 0 1 1 1 0, -39868), (.wedge 1 0 0 0 1, -13333), (.wedge 1 0 0 1 1, 29167), (.wedge 1 0 1 1 0, 10000), (.page 0 1 1 0 0, 29868), (.page 0 1 1 0 1, -12632), (.page 1 0 0 1 0, -29167), (.page 1 0 0 1 1, 23333), (.page 1 0 1 0 1, -10000)]))

theorem no037 : NoHist vals [0, 0, 0, 26, 11, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 26, 11, 0, 0] vals_nodup vals_len (c := cert037) (by decide +kernel)

/-- Histogram 44: degrees 17:28,18:9. -/
def cert044 : Cert := (.split 15 2 (.leaf [(.wedge 0 1 0 0 1, 16), (.wedge 0 1 1 0 0, 91), (.wedge 0 1 0 1 1, -379), (.wedge 1 0 0 0 0, 1), (.wedge 1 0 1 0 0, -109), (.wedge 1 0 1 0 1, 1), (.wedge 1 0 0 1 1, 255), (.wedge 1 0 1 1 0, 120), (.page 0 1 0 1 0, -16), (.page 0 1 1 0 1, -91), (.page 1 0 0 1 0, -255), (.page 1 0 0 1 1, 215), (.page 1 0 1 0 0, 275), (.page 1 0 1 0 1, -120), (.triples 1 0 0, 1)]) (.leaf [(.wedge 0 0 0 1 0, -10), (.wedge 0 0 1 1 1, 8), (.wedge 0 1 0 0 1, -10), (.wedge 0 1 1 0 0, 8), (.wedge 1 0 0 0 0, 9), (.wedge 1 0 1 0 1, -9), (.triples 0 1 0, -1)]))

theorem no044 : NoHist vals [0, 0, 0, 28, 9, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 28, 9, 0, 0] vals_nodup vals_len (c := cert044) (by decide +kernel)

/-- Histogram 50: degrees 17:30,18:6,20:1. -/
def cert050 : Cert := (.leaf [(.size 2, 1)])

theorem no050 : NoHist vals [0, 0, 0, 30, 6, 0, 1] :=
  noHist_of_mcert vals [0, 0, 0, 30, 6, 0, 1] vals_nodup vals_len (c := cert050) (by decide +kernel)

/-- Histogram 51: degrees 17:30,18:7. -/
def cert051 : Cert := (.split 0 26 (.leaf [(.wedge 0 0 0 0 0, 2127), (.wedge 0 0 1 0 0, 4254), (.wedge 0 0 1 0 1, 2127), (.wedge 0 0 0 1 0, -20563), (.wedge 0 1 1 0 0, 90909), (.wedge 0 1 1 1 0, -382035), (.wedge 1 0 0 0 0, 20563), (.wedge 1 0 0 0 1, -94817), (.wedge 1 0 0 1 1, 254750), (.wedge 1 0 1 1 0, 123377), (.page 0 1 1 0 1, -90909), (.page 1 0 0 0 1, -20563), (.page 1 0 0 1 0, -254750), (.page 1 0 0 1 1, 218194), (.page 1 0 1 0 0, 279221), (.page 1 0 1 0 1, -123377), (.triples 0 0 0, 2127)]) (.leaf [(.wedge 0 1 1 0 0, 455), (.wedge 0 1 1 1 0, -2686), (.wedge 1 0 1 0 0, -480), (.wedge 1 0 0 1 1, 1745), (.wedge 1 0 1 1 0, 916), (.page 0 1 1 0 1, -455), (.page 1 0 0 1 0, -1745), (.page 1 0 0 1 1, 1396), (.page 1 0 1 0 0, 1770), (.page 1 0 1 0 1, -916)]))

theorem no051 : NoHist vals [0, 0, 0, 30, 7, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 30, 7, 0, 0] vals_nodup vals_len (c := cert051) (by decide +kernel)

/-- Histogram 53: degrees 17:31,18:4,19:1,20:1. -/
def cert053 : Cert := (.leaf [(.size 3, 1)])

theorem no053 : NoHist vals [0, 0, 0, 31, 4, 1, 1] :=
  noHist_of_mcert vals [0, 0, 0, 31, 4, 1, 1] vals_nodup vals_len (c := cert053) (by decide +kernel)

/-- Histogram 57: degrees 17:32,18:4,20:1. -/
def cert057 : Cert := (.leaf [(.size 2, 1)])

theorem no057 : NoHist vals [0, 0, 0, 32, 4, 0, 1] :=
  noHist_of_mcert vals [0, 0, 0, 32, 4, 0, 1] vals_nodup vals_len (c := cert057) (by decide +kernel)

/-- Histogram 58: degrees 17:32,18:5. -/
def cert058 : Cert := (.split 0 26 (.leaf [(.wedge 0 0 0 0 0, 186), (.wedge 0 0 0 0 1, 371), (.wedge 0 0 1 0 1, 186), (.wedge 0 1 0 0 0, -2468), (.wedge 0 1 1 0 0, 9091), (.wedge 0 1 1 1 0, -57532), (.wedge 1 0 1 0 0, -7128), (.wedge 1 0 0 1 0, -2468), (.wedge 1 0 0 1 1, 38384), (.wedge 1 0 1 1 0, 21111), (.page 0 1 1 0 1, -9091), (.page 1 0 0 0 0, 2468), (.page 1 0 0 1 0, -38384), (.page 1 0 0 1 1, 28240), (.page 1 0 1 0 0, 38889), (.page 1 0 1 0 1, -21111), (.triples 0 0 0, 186)]) (.leaf [(.wedge 0 1 1 0 0, 909), (.wedge 0 1 0 1 1, -8563), (.wedge 1 0 0 0 1, -960), (.wedge 1 0 0 1 1, 5262), (.wedge 1 0 1 1 0, 3250), (.page 0 1 1 0 1, -909), (.page 1 0 0 1 0, -5262), (.page 1 0 0 1 1, 4210), (.page 1 0 1 0 0, 5313), (.page 1 0 1 0 1, -3250)]))

theorem no058 : NoHist vals [0, 0, 0, 32, 5, 0, 0] :=
  noHist_of_mcert vals [0, 0, 0, 32, 5, 0, 0] vals_nodup vals_len (c := cert058) (by decide +kernel)

/-- Histogram 60: degrees 17:33,18:2,19:1,20:1. -/
def cert060 : Cert := (.leaf [(.size 3, 1)])

theorem no060 : NoHist vals [0, 0, 0, 33, 2, 1, 1] :=
  noHist_of_mcert vals [0, 0, 0, 33, 2, 1, 1] vals_nodup vals_len (c := cert060) (by decide +kernel)

/-- Histogram 62: degrees 17:34,19:2,20:1. -/
def cert062 : Cert := (.leaf [(.size 2, 1)])

theorem no062 : NoHist vals [0, 0, 0, 34, 0, 2, 1] :=
  noHist_of_mcert vals [0, 0, 0, 34, 0, 2, 1] vals_nodup vals_len (c := cert062) (by decide +kernel)

/-- Histogram 64: degrees 17:34,18:2,20:1. -/
def cert064 : Cert := (.leaf [(.size 2, 1)])

theorem no064 : NoHist vals [0, 0, 0, 34, 2, 0, 1] :=
  noHist_of_mcert vals [0, 0, 0, 34, 2, 0, 1] vals_nodup vals_len (c := cert064) (by decide +kernel)

/-- Histogram 66: degrees 17:35,19:1,20:1. -/
def cert066 : Cert := (.leaf [(.size 2, 1)])

theorem no066 : NoHist vals [0, 0, 0, 35, 0, 1, 1] :=
  noHist_of_mcert vals [0, 0, 0, 35, 0, 1, 1] vals_nodup vals_len (c := cert066) (by decide +kernel)

/-- Histogram 67: degrees 17:35,18:1,19:1. -/
def cert067 : Cert := (.leaf [(.size 2, 1)])

theorem no067 : NoHist vals [0, 0, 0, 35, 1, 1, 0] :=
  noHist_of_mcert vals [0, 0, 0, 35, 1, 1, 0] vals_nodup vals_len (c := cert067) (by decide +kernel)

/-- Histogram 68: degrees 17:36,20:1. -/
def cert068 : Cert := (.leaf [(.size 1, 1)])

theorem no068 : NoHist vals [0, 0, 0, 36, 0, 0, 1] :=
  noHist_of_mcert vals [0, 0, 0, 36, 0, 0, 1] vals_nodup vals_len (c := cert068) (by decide +kernel)

/-- Histogram 69: degrees 17:36,18:1, closed by refined classes (1 size vectors). -/
def r069c0 : Cert := (.leaf [(.rho 1, -500), (.wedge 0 1 0 1 0, -146), (.wedge 0 1 0 1 1, 235), (.wedge 0 1 1 1 1, -119), (.wedge 0 1 0 2 0, 464), (.wedge 1 1 0 0 0, 54), (.wedge 1 1 0 1 0, -101), (.wedge 1 1 1 1 0, 217), (.wedge 1 1 1 1 1, -128), (.wedge 1 1 1 2 0, -155), (.wedge 1 1 1 2 1, 372), (.wedge 1 2 0 0 0, -363), (.page 1 1 0 0 0, 101), (.page 1 1 0 0 1, -271), (.page 1 1 0 1 1, 128), (.page 1 1 1 0 0, 155), (.page 1 1 1 0 1, -217), (.page 1 1 1 1 1, 128), (.page 1 2 0 0 0, -101), (.page 1 2 0 0 1, 363), (.triples 1 0 1, 9)])

theorem r069ok0 : mcertOk (refProf [(17, 0, 18), (17, 2, 18), (18, 0, 1)]) [] r069c0 = true := by decide +kernel

def r069Table : List (List (ℕ × ℕ × ℕ) × Cert) :=
  [([(17, 0, 18), (17, 2, 18), (18, 0, 1)], r069c0)]

set_option maxRecDepth 20000 in
theorem r069Table_ok : ∀ x ∈ r069Table, mcertOk (refProf x.1) [] x.2 = true := by
  unfold r069Table
  exact mtable_cons r069ok0 (mtable_nil)

theorem no069 : NoHist vals [0, 0, 0, 36, 1, 0, 0] :=
  ref_noHist_m vals [0, 0, 0, 36, 1, 0, 0] vals_nodup vals_len [⟨17, 36, [0, 2], [-1, 1], -1, 1⟩, ⟨18, 1, [0], [0], 0, 0⟩] r069Table (by decide +kernel) r069Table_ok

/-- Histogram 106: degrees 16:1,17:30,18:5,20:1. -/
def cert106 : Cert := (.leaf [(.size 3, 1)])

theorem no106 : NoHist vals [0, 0, 1, 30, 5, 0, 1] :=
  noHist_of_mcert vals [0, 0, 1, 30, 5, 0, 1] vals_nodup vals_len (c := cert106) (by decide +kernel)

/-- Histogram 109: degrees 16:1,17:31,18:3,19:1,20:1. -/
def cert109 : Cert := (.leaf [(.size 4, 1)])

theorem no109 : NoHist vals [0, 0, 1, 31, 3, 1, 1] :=
  noHist_of_mcert vals [0, 0, 1, 31, 3, 1, 1] vals_nodup vals_len (c := cert109) (by decide +kernel)

/-- Histogram 113: degrees 16:1,17:32,18:3,20:1. -/
def cert113 : Cert := (.leaf [(.size 3, 1)])

theorem no113 : NoHist vals [0, 0, 1, 32, 3, 0, 1] :=
  noHist_of_mcert vals [0, 0, 1, 32, 3, 0, 1] vals_nodup vals_len (c := cert113) (by decide +kernel)

/-- Histogram 116: degrees 16:1,17:33,18:1,19:1,20:1. -/
def cert116 : Cert := (.leaf [(.size 4, 1)])

theorem no116 : NoHist vals [0, 0, 1, 33, 1, 1, 1] :=
  noHist_of_mcert vals [0, 0, 1, 33, 1, 1, 1] vals_nodup vals_len (c := cert116) (by decide +kernel)

/-- Histogram 119: degrees 16:1,17:34,18:1,20:1. -/
def cert119 : Cert := (.leaf [(.size 3, 1)])

theorem no119 : NoHist vals [0, 0, 1, 34, 1, 0, 1] :=
  noHist_of_mcert vals [0, 0, 1, 34, 1, 0, 1] vals_nodup vals_len (c := cert119) (by decide +kernel)

/-- Histogram 121: degrees 16:1,17:35,19:1. -/
def cert121 : Cert := (.leaf [(.size 2, 1)])

theorem no121 : NoHist vals [0, 0, 1, 35, 0, 1, 0] :=
  noHist_of_mcert vals [0, 0, 1, 35, 0, 1, 0] vals_nodup vals_len (c := cert121) (by decide +kernel)

/-- Histogram 149: degrees 16:2,17:30,18:4,20:1. -/
def cert149 : Cert := (.leaf [(.size 3, 1)])

theorem no149 : NoHist vals [0, 0, 2, 30, 4, 0, 1] :=
  noHist_of_mcert vals [0, 0, 2, 30, 4, 0, 1] vals_nodup vals_len (c := cert149) (by decide +kernel)

/-- Histogram 154: degrees 16:2,17:32,18:2,20:1. -/
def cert154 : Cert := (.leaf [(.size 3, 1)])

theorem no154 : NoHist vals [0, 0, 2, 32, 2, 0, 1] :=
  noHist_of_mcert vals [0, 0, 2, 32, 2, 0, 1] vals_nodup vals_len (c := cert154) (by decide +kernel)

/-- Histogram 157: degrees 16:2,17:34,20:1. -/
def cert157 : Cert := (.leaf [(.size 2, 1)])

theorem no157 : NoHist vals [0, 0, 2, 34, 0, 0, 1] :=
  noHist_of_mcert vals [0, 0, 2, 34, 0, 0, 1] vals_nodup vals_len (c := cert157) (by decide +kernel)

/-- Histogram 180: degrees 16:3,17:32,18:1,20:1. -/
def cert180 : Cert := (.leaf [(.size 3, 1)])

theorem no180 : NoHist vals [0, 0, 3, 32, 1, 0, 1] :=
  noHist_of_mcert vals [0, 0, 3, 32, 1, 0, 1] vals_nodup vals_len (c := cert180) (by decide +kernel)

/-- Histogram 183: degrees 16:3,17:34, closed by refined classes (22 size vectors). -/
def r183c0 : Cert := (.leaf [(.rho 0, 10000), (.wedge 0 0 1 1 0, -385), (.wedge 0 1 0 0 0, 3231), (.wedge 0 1 1 0 1, -385), (.wedge 0 2 0 0 0, 4000), (.wedge 1 0 0 0 0, 385), (.wedge 1 0 0 0 1, -3231), (.wedge 1 0 1 0 1, 6385), (.wedge 1 1 0 1 0, 9), (.wedge 1 1 1 1 0, 19), (.wedge 1 1 1 1 1, 9), (.wedge 2 0 0 0 1, -4000), (.wedge 2 0 1 0 1, 4000), (.page 0 0 1 0 1, 4000), (.page 0 0 1 1 1, -6000), (.triples 1 1 1, 9)])

theorem r183ok0 : mcertOk (refProf [(16, 2, 3), (17, 0, 26), (17, 2, 8)]) [] r183c0 = true := by decide +kernel

def r183c1 : Cert := (.leaf [(.rho 0, 100000), (.wedge 0 0 1 1 1, -3704), (.wedge 0 1 0 0 0, 32593), (.wedge 0 1 0 0 1, -3704), (.wedge 0 2 0 0 0, 40000), (.wedge 1 0 0 0 0, 3704), (.wedge 1 0 0 0 1, -32593), (.wedge 1 0 1 0 1, 63704), (.wedge 1 1 0 1 0, 89), (.wedge 1 1 1 1 0, 178), (.wedge 1 1 1 1 1, 89), (.wedge 2 0 0 0 1, -40000), (.wedge 2 0 1 0 1, 40000), (.page 0 0 1 0 1, 40000), (.page 0 0 1 1 1, -60000), (.triples 1 1 1, 89)])

theorem r183ok1 : mcertOk (refProf [(16, 2, 3), (17, 0, 27), (17, 2, 6), (17, 4, 1)]) [] r183c1 = true := by decide +kernel

def r183c2 : Cert := (.leaf [(.rho 0, 3596), (.wedge 0 0 1 1 1, -300), (.wedge 0 1 1 0 0, 1139), (.wedge 0 2 1 0 1, -1439), (.wedge 0 3 1 2 1, 1139), (.wedge 1 0 1 0 0, -1139), (.wedge 1 0 1 0 1, 2458), (.wedge 1 1 0 1 0, 8), (.wedge 1 1 1 1 0, 16), (.wedge 1 1 1 1 1, 8), (.wedge 1 3 0 0 0, -2018), (.wedge 1 3 0 0 1, 2316), (.wedge 1 3 1 0 1, -1719), (.wedge 2 0 1 0 1, 3596), (.wedge 2 1 0 1 0, -20), (.wedge 2 1 1 1 1, -20), (.wedge 2 3 0 0 0, -2018), (.wedge 2 3 0 0 1, 999), (.wedge 3 1 0 0 0, 2018), (.wedge 3 1 1 0 0, 1719), (.wedge 3 2 0 0 0, 2018), (.page 0 0 1 1 0, 1439), (.page 0 0 1 1 1, -2158), (.page 0 3 1 1 1, 1719), (.page 3 0 1 0 0, 2018), (.page 3 0 1 0 1, -2316), (.triples 1 1 1, 8), (.triples 2 1 1, -20), (.triples 3 0 0, -439)])

theorem r183ok2 : mcertOk (refProf [(16, 2, 3), (17, 0, 28), (17, 2, 4), (17, 4, 2)]) [] r183c2 = true := by decide +kernel

def r183c3 : Cert := (.leaf [(.wedge 1 1 0 1 0, 1), (.wedge 1 1 1 1 0, 2), (.wedge 1 1 1 1 1, 1), (.wedge 1 3 0 0 0, -382), (.wedge 1 3 0 0 1, 500), (.wedge 1 3 1 1 0, -9), (.wedge 1 3 1 1 1, -9), (.wedge 2 3 0 0 0, -464), (.wedge 2 3 0 0 1, 232), (.wedge 3 0 1 0 0, 418), (.wedge 3 1 0 0 0, 382), (.wedge 3 1 0 0 1, -82), (.wedge 3 1 1 1 0, 9), (.wedge 3 1 1 1 1, 9), (.wedge 3 2 0 0 0, 464), (.page 3 0 1 0 0, 464), (.page 3 0 1 0 1, -418), (.triples 1 1 1, 1)])

theorem r183ok3 : mcertOk (refProf [(16, 2, 3), (17, 0, 29), (17, 2, 2), (17, 4, 3)]) [] r183c3 = true := by decide +kernel

def r183c4 : Cert := (.leaf [(.wedge 0 1 0 1 1, 63), (.wedge 0 1 1 1 1, -120), (.wedge 1 0 1 1 1, 120), (.wedge 1 1 1 0 0, -131), (.wedge 1 2 0 0 0, -5422), (.wedge 1 2 0 0 1, 10000), (.wedge 1 2 0 1 0, 109), (.wedge 2 0 1 0 0, 8117), (.wedge 2 1 0 0 0, 5422), (.wedge 2 1 0 0 1, -1883), (.wedge 2 1 1 1 0, 315), (.wedge 2 1 1 1 1, 109), (.page 1 1 0 0 1, -109), (.page 1 1 0 1 1, 98), (.page 1 1 1 0 0, 109), (.page 1 1 1 1 0, -98), (.page 2 0 1 0 0, 7305), (.page 2 0 1 0 1, -8117), (.triples 1 1 0, -23), (.triples 2 1 1, 109)])

theorem r183ok4 : mcertOk (refProf [(16, 2, 3), (17, 0, 30), (17, 4, 4)]) [] r183c4 = true := by decide +kernel

def r183c5 : Cert := (.leaf [(.wedge 0 1 0 2 1, -200), (.wedge 0 1 1 2 0, 48), (.wedge 0 1 1 2 1, 48), (.wedge 1 0 0 2 0, 200), (.wedge 1 0 0 2 1, 200), (.wedge 1 0 1 2 0, -48), (.wedge 1 2 0 2 0, 1), (.wedge 1 2 1 2 0, 2), (.wedge 1 2 1 2 1, 1), (.triples 1 2 2, 1)])

theorem r183ok5 : mcertOk (refProf [(16, 0, 1), (16, 2, 2), (17, 0, 25), (17, 2, 9)]) [] r183c5 = true := by decide +kernel

def r183c6 : Cert := (.leaf [(.wedge 0 1 0 2 1, -200), (.wedge 0 1 1 2 0, 54), (.wedge 0 1 1 2 1, 54), (.wedge 1 0 0 2 0, 200), (.wedge 1 0 0 2 1, 200), (.wedge 1 0 1 2 0, -54), (.wedge 1 2 0 2 0, 1), (.wedge 1 2 1 2 0, 2), (.wedge 1 2 1 2 1, 1), (.triples 1 2 2, 1)])

theorem r183ok6 : mcertOk (refProf [(16, 0, 1), (16, 2, 2), (17, 0, 26), (17, 2, 7), (17, 4, 1)]) [] r183c6 = true := by decide +kernel

def r183c7 : Cert := (.leaf [(.wedge 0 1 0 2 1, -300), (.wedge 0 1 1 2 0, 89), (.wedge 0 1 1 2 1, 89), (.wedge 1 0 0 2 0, 300), (.wedge 1 0 0 2 1, 300), (.wedge 1 0 1 2 1, -89), (.wedge 1 2 0 2 0, 1), (.wedge 1 2 1 2 0, 2), (.wedge 1 2 1 2 1, 1), (.triples 1 2 2, 1)])

theorem r183ok7 : mcertOk (refProf [(16, 0, 1), (16, 2, 2), (17, 0, 27), (17, 2, 5), (17, 4, 2)]) [] r183c7 = true := by decide +kernel

def r183c8 : Cert := (.leaf [(.wedge 0 1 0 2 1, -300), (.wedge 0 1 1 2 0, 96), (.wedge 0 1 1 2 1, 96), (.wedge 1 0 0 2 0, 300), (.wedge 1 0 0 2 1, 300), (.wedge 1 0 1 2 1, -96), (.wedge 1 2 0 2 0, 1), (.wedge 1 2 1 2 0, 2), (.wedge 1 2 1 2 1, 1), (.triples 1 2 2, 1)])

theorem r183ok8 : mcertOk (refProf [(16, 0, 1), (16, 2, 2), (17, 0, 28), (17, 2, 3), (17, 4, 3)]) [] r183c8 = true := by decide +kernel

def r183c9 : Cert := (.leaf [(.wedge 0 1 0 2 1, -200), (.wedge 0 1 1 2 0, 69), (.wedge 0 1 1 2 1, 69), (.wedge 1 0 0 2 0, 200), (.wedge 1 0 0 2 1, 200), (.wedge 1 0 1 2 1, -69), (.wedge 1 2 0 2 0, 1), (.wedge 1 2 1 2 0, 2), (.wedge 1 2 1 2 1, 1), (.triples 1 2 2, 1)])

theorem r183ok9 : mcertOk (refProf [(16, 0, 1), (16, 2, 2), (17, 0, 29), (17, 2, 1), (17, 4, 4)]) [] r183c9 = true := by decide +kernel

def r183c10 : Cert := (.leaf [(.wedge 1 2 0 0 0, 8182), (.wedge 1 3 0 0 0, 10000), (.wedge 2 0 1 0 1, 7500), (.wedge 2 1 0 0 0, 8182), (.wedge 2 1 0 0 1, -8182), (.wedge 3 0 1 0 0, -5000), (.wedge 3 0 1 0 1, 7500), (.wedge 3 1 0 0 0, 8182), (.wedge 3 1 0 0 1, -10000), (.wedge 3 2 0 2 0, 9), (.wedge 3 2 1 2 0, 18), (.wedge 3 2 1 2 1, 9), (.page 0 0 0 1 0, 5000), (.page 0 0 0 1 1, -6429), (.page 0 0 1 1 0, 5000), (.page 0 0 1 1 1, -7500), (.page 1 0 1 0 0, -8182), (.page 1 0 1 0 1, 10000), (.triples 3 2 2, 9)])

theorem r183ok10 : mcertOk (refProf [(16, 0, 2), (16, 2, 1), (17, 0, 24), (17, 2, 10)]) [] r183c10 = true := by decide +kernel

def r183c11 : Cert := (.leaf [(.wedge 0 0 1 2 0, 449), (.wedge 0 0 1 3 0, 449), (.wedge 0 1 0 2 1, -1422), (.wedge 1 2 0 0 0, 2000), (.wedge 1 2 1 0 0, 513), (.wedge 1 3 0 0 0, 578), (.wedge 1 3 1 0 0, 513), (.wedge 2 0 1 0 0, -449), (.wedge 2 0 1 0 1, 578), (.wedge 2 0 1 1 1, 963), (.wedge 2 1 0 0 1, -578), (.wedge 2 1 1 0 0, -513), (.wedge 2 2 0 2 0, 3), (.wedge 2 2 1 2 1, 3), (.wedge 3 0 1 0 0, -449), (.wedge 3 0 1 0 1, 578), (.wedge 3 0 1 1 1, 963), (.wedge 3 1 0 0 1, -578), (.wedge 3 1 1 0 0, -513), (.page 0 0 0 1 0, 449), (.page 0 0 0 1 1, -578), (.page 0 1 1 0 1, 513), (.page 0 1 1 1 1, -963), (.page 1 0 1 0 1, 578), (.triples 2 2 2, 1)])

theorem r183ok11 : mcertOk (refProf [(16, 0, 2), (16, 2, 1), (17, 0, 25), (17, 2, 8), (17, 4, 1)]) [] r183c11 = true := by decide +kernel

def r183c12 : Cert := (.leaf [(.wedge 1 2 0 0 0, 5000), (.wedge 1 2 1 0 0, 2500), (.wedge 1 3 1 0 0, 2500), (.wedge 2 0 1 1 0, -5000), (.wedge 2 0 1 1 1, 2500), (.wedge 2 1 1 0 0, -2500), (.wedge 2 2 0 2 0, 8), (.wedge 2 2 1 2 0, 17), (.wedge 2 2 1 2 1, 8), (.wedge 3 0 0 1 1, -2500), (.wedge 3 0 1 1 1, 2500), (.page 0 1 1 0 1, 2500), (.page 0 1 1 1 0, 5000), (.page 0 1 1 1 1, -2500), (.triples 2 2 2, 8)])

theorem r183ok12 : mcertOk (refProf [(16, 0, 2), (16, 2, 1), (17, 0, 26), (17, 2, 6), (17, 4, 2)]) [] r183c12 = true := by decide +kernel

def r183c13 : Cert := (.leaf [(.wedge 1 0 0 2 0, 2000), (.wedge 1 2 1 0 0, 1000), (.wedge 1 3 1 0 0, 1000), (.wedge 2 0 0 1 1, -1000), (.wedge 2 0 1 1 0, -2000), (.wedge 2 0 1 1 1, 1000), (.wedge 2 2 0 2 0, 3), (.wedge 2 2 1 2 0, 6), (.wedge 2 2 1 2 1, 3), (.wedge 3 0 0 1 1, -1000), (.wedge 3 0 1 1 1, 1000), (.page 0 1 1 0 1, 1000), (.page 0 1 1 1 0, 2000), (.page 0 1 1 1 1, -1000), (.triples 2 2 2, 3)])

theorem r183ok13 : mcertOk (refProf [(16, 0, 2), (16, 2, 1), (17, 0, 27), (17, 2, 4), (17, 4, 3)]) [] r183c13 = true := by decide +kernel

def r183c14 : Cert := (.leaf [(.wedge 1 2 0 0 0, 5000), (.wedge 1 2 1 0 0, 2500), (.wedge 2 1 0 0 1, -5000), (.wedge 2 1 1 0 0, -2500), (.wedge 2 2 0 2 0, 7), (.wedge 2 2 1 2 0, 14), (.wedge 2 2 1 2 1, 7), (.page 0 1 1 0 1, 2500), (.page 1 0 1 0 1, 5000), (.triples 2 2 2, 7)])

theorem r183ok14 : mcertOk (refProf [(16, 0, 2), (16, 2, 1), (17, 0, 28), (17, 2, 2), (17, 4, 4)]) [] r183c14 = true := by decide +kernel

def r183c15 : Cert := (.leaf [(.wedge 0 2 0 2 0, -2371), (.wedge 0 2 1 2 0, -4743), (.wedge 0 2 0 3 1, -13623), (.wedge 0 3 1 2 1, 60128), (.wedge 1 2 1 2 0, -1934), (.wedge 1 2 1 2 1, -967), (.wedge 1 2 0 3 1, -21513), (.wedge 1 3 1 2 1, 52239), (.wedge 2 2 0 2 0, 539), (.wedge 2 2 1 2 0, 1078), (.wedge 2 2 1 2 1, 539), (.wedge 2 2 0 3 1, -39915), (.wedge 2 3 0 2 0, 53986), (.wedge 2 3 0 2 1, -59637), (.wedge 2 3 1 2 1, 33837), (.wedge 3 2 1 0 0, 22888), (.wedge 3 2 1 1 0, 14999), (.wedge 3 2 0 2 0, -40363), (.wedge 3 2 0 2 1, 22441), (.wedge 3 2 1 2 1, 39915), (.wedge 3 2 1 3 0, -77112), (.wedge 3 2 1 3 1, 73752), (.wedge 3 3 0 2 0, 13623), (.page 2 3 0 0 0, -13623), (.page 2 3 0 1 0, 100000), (.page 2 3 0 1 1, -73752), (.page 3 2 1 0 0, -36512), (.page 3 2 1 0 1, 77112), (.page 3 2 1 1 1, -73752), (.triples 0 2 2, -2371), (.triples 1 2 2, -967), (.triples 2 2 2, 539), (.triples 2 3 0, -13623), (.triples 2 3 1, -21513)])

theorem r183ok15 : mcertOk (refProf [(16, 0, 2), (16, 2, 1), (17, 0, 29), (17, 4, 5)]) [] r183c15 = true := by decide +kernel

def r183c16 : Cert := (.leaf [(.wedge 0 0 1 0 1, 2000), (.wedge 1 0 0 0 0, 545), (.wedge 1 0 0 0 1, -2000), (.wedge 1 0 1 0 1, 2000), (.wedge 1 1 0 1 0, 10), (.wedge 1 1 1 1 1, 10), (.wedge 2 0 0 0 0, 545), (.wedge 2 0 0 0 1, -2000), (.wedge 2 0 1 0 1, 2000), (.page 0 0 0 0 1, 2000), (.page 0 0 0 1 1, -2000), (.page 0 0 1 0 0, -545), (.page 0 0 1 0 1, 2000), (.page 0 0 1 1 1, -2000), (.triples 1 1 1, 3)])

theorem r183ok16 : mcertOk (refProf [(16, 0, 3), (17, 0, 23), (17, 2, 11)]) [] r183c16 = true := by decide +kernel

def r183c17 : Cert := (.leaf [(.wedge 1 0 0 0 0, 545), (.wedge 1 0 1 0 0, -2000), (.wedge 1 0 1 0 1, 2000), (.wedge 1 1 0 1 0, 10), (.wedge 1 1 1 1 1, 10), (.wedge 2 0 0 0 0, 545), (.wedge 2 0 1 0 0, -2000), (.wedge 2 0 1 0 1, 2000), (.page 0 0 0 0 0, -400), (.page 0 0 0 1 0, 2000), (.page 0 0 0 1 1, -2000), (.page 0 0 1 0 0, -545), (.page 0 0 1 1 0, 2000), (.page 0 0 1 1 1, -2000), (.triples 0 0 3, -2000), (.triples 1 1 1, 3)])

theorem r183ok17 : mcertOk (refProf [(16, 0, 3), (17, 0, 24), (17, 2, 9), (17, 4, 1)]) [] r183c17 = true := by decide +kernel

def r183c18 : Cert := (.leaf [(.wedge 1 0 0 0 0, 545), (.wedge 1 0 1 0 0, -2000), (.wedge 1 0 1 0 1, 2000), (.wedge 1 1 0 1 0, 9), (.wedge 1 1 1 1 1, 9), (.wedge 2 0 0 0 0, 545), (.wedge 2 0 1 0 0, -2000), (.wedge 2 0 1 0 1, 2000), (.page 0 0 0 0 0, -400), (.page 0 0 0 1 0, 2000), (.page 0 0 0 1 1, -2000), (.page 0 0 1 0 0, -545), (.page 0 0 1 1 0, 2000), (.page 0 0 1 1 1, -2000), (.triples 0 0 3, -2000), (.triples 1 1 1, 3)])

theorem r183ok18 : mcertOk (refProf [(16, 0, 3), (17, 0, 25), (17, 2, 7), (17, 4, 2)]) [] r183c18 = true := by decide +kernel

def r183c19 : Cert := (.leaf [(.wedge 0 0 0 0 0, 529), (.wedge 1 0 0 0 0, 529), (.wedge 1 0 0 0 1, -1000), (.wedge 1 0 1 0 1, 529), (.wedge 1 1 0 1 0, 3), (.wedge 1 1 1 1 1, 3), (.wedge 2 0 0 0 0, 529), (.wedge 2 0 0 0 1, -529), (.wedge 2 0 1 0 1, 529), (.page 0 0 0 0 0, -529), (.page 0 0 0 0 1, 1000), (.page 0 0 0 1 1, -529), (.page 0 0 1 0 0, -529), (.page 0 0 1 0 1, 1000), (.page 0 0 1 1 1, -529), (.triples 0 0 3, -529), (.triples 1 1 1, 1)])

theorem r183ok19 : mcertOk (refProf [(16, 0, 3), (17, 0, 26), (17, 2, 5), (17, 4, 3)]) [] r183c19 = true := by decide +kernel

def r183c20 : Cert := (.leaf [(.wedge 0 0 0 0 0, 52941), (.wedge 1 0 0 0 0, 52941), (.wedge 1 0 1 0 0, -100000), (.wedge 1 0 1 0 1, 52941), (.wedge 1 1 0 1 0, 274), (.wedge 1 1 1 1 1, 274), (.wedge 2 0 0 0 0, 52941), (.wedge 2 0 1 0 0, -52941), (.wedge 2 0 1 0 1, 52941), (.page 0 0 0 0 0, -52941), (.page 0 0 0 1 0, 100000), (.page 0 0 0 1 1, -52941), (.page 0 0 1 0 0, -52941), (.page 0 0 1 1 0, 100000), (.page 0 0 1 1 1, -52941), (.triples 0 0 3, -52941), (.triples 1 1 1, 91)])

theorem r183ok20 : mcertOk (refProf [(16, 0, 3), (17, 0, 27), (17, 2, 3), (17, 4, 4)]) [] r183c20 = true := by decide +kernel

def r183c21 : Cert := (.leaf [(.wedge 0 0 0 0 0, 52941), (.wedge 0 0 1 0 1, 52941), (.wedge 1 0 0 0 0, 52941), (.wedge 1 0 0 0 1, -100000), (.wedge 1 0 1 0 1, 52941), (.wedge 1 1 0 1 0, 260), (.wedge 1 1 1 1 1, 260), (.wedge 2 0 0 0 0, 52941), (.wedge 2 0 0 0 1, -52941), (.wedge 2 0 1 0 1, 52941), (.page 0 0 0 0 0, -52941), (.page 0 0 0 0 1, 100000), (.page 0 0 0 1 1, -52941), (.page 0 0 1 0 0, -52941), (.page 0 0 1 0 1, 100000), (.page 0 0 1 1 1, -52941), (.triples 0 0 3, -52941), (.triples 1 1 1, 87)])

theorem r183ok21 : mcertOk (refProf [(16, 0, 3), (17, 0, 28), (17, 2, 1), (17, 4, 5)]) [] r183c21 = true := by decide +kernel

def r183Table : List (List (ℕ × ℕ × ℕ) × Cert) :=
  [([(16, 2, 3), (17, 0, 26), (17, 2, 8)], r183c0), ([(16, 2, 3), (17, 0, 27), (17, 2, 6), (17, 4, 1)], r183c1), ([(16, 2, 3), (17, 0, 28), (17, 2, 4), (17, 4, 2)], r183c2), ([(16, 2, 3), (17, 0, 29), (17, 2, 2), (17, 4, 3)], r183c3), ([(16, 2, 3), (17, 0, 30), (17, 4, 4)], r183c4), ([(16, 0, 1), (16, 2, 2), (17, 0, 25), (17, 2, 9)], r183c5), ([(16, 0, 1), (16, 2, 2), (17, 0, 26), (17, 2, 7), (17, 4, 1)], r183c6), ([(16, 0, 1), (16, 2, 2), (17, 0, 27), (17, 2, 5), (17, 4, 2)], r183c7), ([(16, 0, 1), (16, 2, 2), (17, 0, 28), (17, 2, 3), (17, 4, 3)], r183c8), ([(16, 0, 1), (16, 2, 2), (17, 0, 29), (17, 2, 1), (17, 4, 4)], r183c9), ([(16, 0, 2), (16, 2, 1), (17, 0, 24), (17, 2, 10)], r183c10), ([(16, 0, 2), (16, 2, 1), (17, 0, 25), (17, 2, 8), (17, 4, 1)], r183c11), ([(16, 0, 2), (16, 2, 1), (17, 0, 26), (17, 2, 6), (17, 4, 2)], r183c12), ([(16, 0, 2), (16, 2, 1), (17, 0, 27), (17, 2, 4), (17, 4, 3)], r183c13), ([(16, 0, 2), (16, 2, 1), (17, 0, 28), (17, 2, 2), (17, 4, 4)], r183c14), ([(16, 0, 2), (16, 2, 1), (17, 0, 29), (17, 4, 5)], r183c15), ([(16, 0, 3), (17, 0, 23), (17, 2, 11)], r183c16), ([(16, 0, 3), (17, 0, 24), (17, 2, 9), (17, 4, 1)], r183c17), ([(16, 0, 3), (17, 0, 25), (17, 2, 7), (17, 4, 2)], r183c18), ([(16, 0, 3), (17, 0, 26), (17, 2, 5), (17, 4, 3)], r183c19), ([(16, 0, 3), (17, 0, 27), (17, 2, 3), (17, 4, 4)], r183c20), ([(16, 0, 3), (17, 0, 28), (17, 2, 1), (17, 4, 5)], r183c21)]

set_option maxRecDepth 20000 in
theorem r183Table_ok : ∀ x ∈ r183Table, mcertOk (refProf x.1) [] x.2 = true := by
  unfold r183Table
  exact mtable_cons r183ok0 (mtable_cons r183ok1 (mtable_cons r183ok2 (mtable_cons r183ok3 (mtable_cons r183ok4 (mtable_cons r183ok5 (mtable_cons r183ok6 (mtable_cons r183ok7 (mtable_cons r183ok8 (mtable_cons r183ok9 (mtable_cons r183ok10 (mtable_cons r183ok11 (mtable_cons r183ok12 (mtable_cons r183ok13 (mtable_cons r183ok14 (mtable_cons r183ok15 (mtable_cons r183ok16 (mtable_cons r183ok17 (mtable_cons r183ok18 (mtable_cons r183ok19 (mtable_cons r183ok20 (mtable_cons r183ok21 (mtable_nil))))))))))))))))))))))

theorem no183 : NoHist vals [0, 0, 3, 34, 0, 0, 0] :=
  ref_noHist_m vals [0, 0, 3, 34, 0, 0, 0] vals_nodup vals_len [⟨16, 3, [0, 2], [4, 6], 4, 6⟩, ⟨17, 34, [0, 2, 4], [-1, 1, 3], -1, 3⟩] r183Table (by decide +kernel) r183Table_ok

/-- Histogram 235: degrees 15:1,17:35,20:1. -/
def cert235 : Cert := (.leaf [(.size 2, 1)])

theorem no235 : NoHist vals [0, 1, 0, 35, 0, 0, 1] :=
  noHist_of_mcert vals [0, 1, 0, 35, 0, 0, 1] vals_nodup vals_len (c := cert235) (by decide +kernel)

/-- Histogram 236: degrees 15:1,17:35,18:1. -/
def cert236 : Cert := (.leaf [(.size 0, 1)])

theorem no236 : NoHist vals [0, 1, 0, 35, 1, 0, 0] :=
  noHist_of_mcert vals [0, 1, 0, 35, 1, 0, 0] vals_nodup vals_len (c := cert236) (by decide +kernel)

/-- Histogram 251: degrees 15:1,16:1,17:35. -/
def cert251 : Cert := (.leaf [(.size 0, 1)])

theorem no251 : NoHist vals [0, 1, 1, 35, 0, 0, 0] :=
  noHist_of_mcert vals [0, 1, 1, 35, 0, 0, 0] vals_nodup vals_len (c := cert251) (by decide +kernel)

/-- Histogram 269: degrees 14:1,17:32,18:4. -/
def cert269 : Cert := (.leaf [(.size 0, 1)])

theorem no269 : NoHist vals [1, 0, 0, 32, 4, 0, 0] :=
  noHist_of_mcert vals [1, 0, 0, 32, 4, 0, 0] vals_nodup vals_len (c := cert269) (by decide +kernel)

/-- Histogram 270: degrees 14:1,17:34,18:2. -/
def cert270 : Cert := (.leaf [(.size 0, 1)])

theorem no270 : NoHist vals [1, 0, 0, 34, 2, 0, 0] :=
  noHist_of_mcert vals [1, 0, 0, 34, 2, 0, 0] vals_nodup vals_len (c := cert270) (by decide +kernel)

/-- Histogram 271: degrees 14:1,17:36. -/
def cert271 : Cert := (.leaf [(.size 0, 1)])

theorem no271 : NoHist vals [1, 0, 0, 36, 0, 0, 0] :=
  noHist_of_mcert vals [1, 0, 0, 36, 0, 0, 0] vals_nodup vals_len (c := cert271) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey711P
