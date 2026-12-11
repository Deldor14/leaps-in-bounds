module

public import LeapsInBounds.Proofs.BookRamseyGen.ModTraceMain

/-!
# R(B_5, B_10) <= 31: the regular profile 14^31

Let `G` be a 14-regular graph on 31 vertices with no red `B_5` and no blue `B_10`. Adjacent vertices have at most
`4` common neighbours and distinct non-adjacent vertices at most `8`. The deficiency matrix `D` in
`A ^ 2 = 14 + 4 A + 8 (J - 1 - A) - D` has all row sums `2`, so it is a disjoint union of cycles. With
`M = A + 2` we get `M ^ 2 = 10 + 8 J - D`, row sums `16` and `tr M = 62`. The modular trace obstruction
(`regular_modtrace`) shows that `3` divides `62 - 16 = 46`, which is false.

`Regular14.fs` lists the minimal polynomials `f_d` of `2 cos (2 π / d)` for `1 ≤ d ≤ 31`, coefficients in
ascending order. Put `g_d(X) = ± f_d(10 - X ^ 2)`. `Regular14.certs` lists one certificate `(p, r, k, as)` for
every `d`. If `as` is not empty, then `g_d = ∏ (X ^ 2 - a)` modulo the prime `p` over `a` in `as`, every `a` is a
non-residue, and `p ^ 2 > 30 ^ 2 * 12`. The entry for `d = 6` says that `g_6 = X ^ 2 - 9` divides
`(X ^ 3 + X) ^ 2` modulo `3`. Both checks run in the kernel.

The argument and the polynomials `f_d` follow a proof found with OpenAI GPT-6.2; the certificates here are different.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51031
open LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamseyGen.ModTrace

namespace Regular14

/-- The polynomials `f_1, …, f_31`. -/
def fs : List (List ℤ) :=
  [[-2, 1], [2, 1], [1, 1], [0, 1], [-1, 1, 1], [-1, 1], [-1, -2, 1, 1], [-2, 0, 1], [1, -3, 0, 1], [-1, -1, 1],
   [1, 3, -3, -4, 1, 1], [-3, 0, 1], [-1, 3, 6, -4, -5, 1, 1], [1, -2, -1, 1], [1, 4, -4, -1, 1],
   [2, 0, -4, 0, 1], [1, -4, -10, 10, 15, -6, -7, 1, 1], [-1, -3, 0, 1], [1, 5, -10, -20, 15, 21, -7, -8, 1, 1],
   [5, 0, -5, 0, 1], [1, -8, 8, 6, -6, -1, 1], [-1, 3, 3, -4, -1, 1],
   [-1, -6, 15, 35, -35, -56, 28, 36, -9, -10, 1, 1], [1, 0, -4, 0, 1], [-1, 5, 25, -5, -50, 1, 35, 0, -10, 0,
    1],
   [-1, -3, 6, 4, -5, -1, 1], [1, 9, 0, -30, 0, 27, 0, -9, 0, 1], [-7, 0, 14, 0, -7, 0, 1],
   [-1, 7, 28, -56, -126, 126, 210, -120, -165, 55, 66, -12, -13, 1, 1], [1, -4, -4, 1, 1],
   [-1, -8, 28, 84, -126, -252, 210, 330, -165, -220, 66, 78, -13, -14, 1, 1]]

/-- The certificates `(p, r, k, as)`. -/
def certs : List (ℕ × ℕ × ℕ × List ℕ) :=
  [(107, 1, 0, [8]), (113, 1, 0, [12]), (109, 1, 0, [11]), (109, 1, 0, [10]), (131, 1, 0, [22, 130]),
   (3, 1, 2, []), (337, 1, 0, [44, 120, 204]), (137, 1, 0, [41, 116]), (613, 1, 0, [145, 177, 321]),
   (251, 1, 0, [127, 143]), (5413, 1, 0, [790, 1948, 2072, 2786, 3281]), (109, 1, 0, [59, 70]),
   (8243, 1, 0, [599, 2223, 2709, 4491, 7228, 7540]), (113, 1, 0, [19, 34, 89]), (151, 1, 0, [60, 79, 83, 119]),
   (193, 1, 0, [33, 71, 142, 180]), (36007, 1, 0, [7298, 10880, 18086, 21761, 25991, 29226, 31400, 35474]),
   (163, 1, 0, [18, 72, 103]), (61409, 1, 0, [10805, 22269, 23562, 27287, 29907, 38807, 46152, 50211, 58136]),
   (2081, 1, 0, [843, 974, 1127, 1258]), (211, 1, 0, [3, 7, 75, 98, 124, 174]),
   (2069, 1, 0, [578, 644, 1546, 1551, 1937]),
   (588571, 1, 0, [117537, 119030, 162442, 168577, 197261, 201486, 306176, 552200, 555011, 574735, 577082]),
   (1489, 1, 0, [143, 525, 984, 1366]),
   (1042901, 1, 0, [197235, 236394, 350203, 420885, 441441, 552497, 634254, 636929, 775530, 969237]),
   (3121, 1, 0, [488, 659, 775, 1606, 2899, 2995]),
   (87211, 1, 0, [776, 16346, 23733, 42847, 43618, 65414, 79029, 79077, 85305]),
   (2549, 1, 0, [138, 182, 1069, 1500, 2387, 2431]),
   (1985167, 1, 0, [221652, 320610, 354342, 557743, 693643, 713440, 720703, 959084, 980981, 1628955, 1630087,
    1631771, 1731702, 1751597]),
   (571, 1, 0, [46, 132, 162, 272]),
   (12271537, 1, 0, [1748562, 1915024, 3701148, 4368410, 4932219, 7075321, 7093079, 8618889, 8681084, 8854581,
    9137198, 9623132, 11332747, 11349873, 12012717])]

theorem fs_check : checkT fs 31 = true := by decide +kernel

theorem certs_check : checkCerts 10800 3 1 10 fs certs = true := by decide +kernel

end Regular14

/-- No 14-regular graph on 31 vertices avoids a red `B_5` and a blue `B_10`. -/
theorem regular14_deg (G : SimpleGraph (Fin 31)) [DecidableRel G.Adj] (red : ¬ HasBook G 5)
    (blue : ¬ HasBook Gᶜ 10) (deg : ∀ u, G.degree u = 14) : False := by
  have h := regular_modtrace G 14 4 8 1 2 10 1 10800 Nat.prime_three (by norm_num) red blue
    (fun v => by rw [deg v]; rfl) (by norm_num) (by simp) (by simp) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp) Regular14.fs Regular14.certs (by simpa using Regular14.fs_check)
    Regular14.certs_check
  simp only [Fintype.card_fin] at h
  omega

end LeapsInBounds.Proofs.BookRamsey51031
