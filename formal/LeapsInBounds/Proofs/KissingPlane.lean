module

public import LeapsInBounds.Statements.KissingNumber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kissing number of the plane

This module adapts the proof of `unit_circle_card_le_six` from
`rathmango/erdos-1066`, file `Erdos1066/Lower5_19_CirclePack.lean`,
commit b2b89498f5dc4df050729884c88a0ff0d00297a8 (Apache License 2.0).
We take only the polar-angle and circle-packing argument, supply the
coordinate identity from Mathlib, and apply it to a labelled configuration.
The upstream license is reproduced at the end of the file.
-/

namespace LeapsInBounds.Proofs.KissingPlane

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma plane_dist_sq (u v : Plane) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Branch-cut-free full-circle polar angle in `[0, 2π)` for unit vectors on `Plane`. -/
noncomputable def unitAngle (u : Plane) : ℝ :=
  if 0 ≤ u 1 then Real.arccos (u 0) else 2 * Real.pi - Real.arccos (u 0)

lemma unit_coords_abs_le_one {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    -1 ≤ u 0 ∧ u 0 ≤ 1 := by
  have h1 : u 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
  constructor <;> nlinarith

lemma cos_unitAngle {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    Real.cos (unitAngle u) = u 0 := by
  obtain ⟨hlo, hhi⟩ := unit_coords_abs_le_one hu
  unfold unitAngle
  split_ifs with hy
  · exact Real.cos_arccos hlo hhi
  · rw [Real.cos_two_pi_sub, Real.cos_arccos hlo hhi]

lemma sin_unitAngle {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    Real.sin (unitAngle u) = u 1 := by
  have hsq : 1 - u 0 ^ 2 = u 1 ^ 2 := by linarith
  unfold unitAngle
  split_ifs with hy
  · rw [Real.sin_arccos, hsq, Real.sqrt_sq hy]
  · rw [Real.sin_two_pi_sub, Real.sin_arccos, hsq]
    have hneg : 0 ≤ -u 1 := by linarith
    rw [show u 1 ^ 2 = (-u 1) ^ 2 by ring, Real.sqrt_sq hneg]
    ring

lemma unitAngle_mem_Ico {u : Plane} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) :
    0 ≤ unitAngle u ∧ unitAngle u < 2 * Real.pi := by
  have hpi := Real.pi_pos
  unfold unitAngle
  split_ifs with hy
  · exact ⟨Real.arccos_nonneg _, lt_of_le_of_lt (Real.arccos_le_pi _) (by linarith)⟩
  · push Not at hy
    have hlt1 : u 0 < 1 := by
      by_contra h; push Not at h
      have : 1 ≤ u 0 ^ 2 := by nlinarith
      nlinarith [sq_pos_of_neg hy]
    have harc_pos : 0 < Real.arccos (u 0) := Real.arccos_pos.mpr hlt1
    have harc_le : Real.arccos (u 0) ≤ Real.pi := Real.arccos_le_pi _
    constructor <;> linarith

lemma unit_eq_of_unitAngle_eq {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (heq : unitAngle u = unitAngle v) : u = v := by
  ext i
  fin_cases i
  · change u 0 = v 0
    rw [← cos_unitAngle hu, ← cos_unitAngle hv, heq]
  · change u 1 = v 1
    rw [← sin_unitAngle hu, ← sin_unitAngle hv, heq]

lemma unit_dist_sq_eq_cos_sub {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    dist u v ^ 2 = 2 - 2 * Real.cos (unitAngle v - unitAngle u) := by
  rw [plane_dist_sq, Real.cos_sub, cos_unitAngle hu, cos_unitAngle hv,
    sin_unitAngle hu, sin_unitAngle hv]
  linarith

/-- Any two unit vectors at distance `≥ 1` have `cos (θ₂ - θ₁) ≤ 1/2`. -/
lemma cos_unitAngle_sub_le_half {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (hd : 1 ≤ dist u v) :
    Real.cos (unitAngle v - unitAngle u) ≤ 1 / 2 := by
  have hsq := unit_dist_sq_eq_cos_sub hu hv
  have hd2 : 1 ≤ dist u v ^ 2 := by nlinarith
  linarith

/-- If two distinct unit vectors at distance `≥ 1` satisfy `unitAngle u ≤ unitAngle v`,
then BOTH the forward gap and the wrap-around gap are at least `π / 3`. -/
lemma unitAngle_gap_ge_pi_div_three {u v : Plane}
    (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hv : v 0 ^ 2 + v 1 ^ 2 = 1)
    (hd : 1 ≤ dist u v) (hle : unitAngle u ≤ unitAngle v) :
    Real.pi / 3 ≤ unitAngle v - unitAngle u ∧
    Real.pi / 3 ≤ 2 * Real.pi - (unitAngle v - unitAngle u) := by
  have hpi := Real.pi_pos
  have hcos := cos_unitAngle_sub_le_half hu hv hd
  have hu_b := unitAngle_mem_Ico hu
  have hv_b := unitAngle_mem_Ico hv
  set δ := unitAngle v - unitAngle u
  have hδ_nn : 0 ≤ δ := by linarith
  have hδ_lt : δ < 2 * Real.pi := by linarith
  constructor
  · by_contra hlt
    push Not at hlt
    have hgt : 1 / 2 < Real.cos δ := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨hδ_nn, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
    linarith
  · by_contra hlt
    push Not at hlt
    have hgt : 1 / 2 < Real.cos (2 * Real.pi - δ) := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
    rw [Real.cos_two_pi_sub] at hgt
    linarith

/-- Exact telescoping lower bound on an increasing sequence `f : Fin m → ℝ` with step `≥ π / 3`. -/
private lemma step_sum_ge (m : ℕ) (f : Fin m → ℝ)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < m), Real.pi / 3 ≤ f ⟨i + 1, hi⟩ - f ⟨i, by omega⟩)
    (i : ℕ) (hi : i < m) :
    f ⟨0, by omega⟩ + (i : ℝ) * (Real.pi / 3) ≤ f ⟨i, hi⟩ := by
  induction i with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := hstep k hi
    push_cast
    linarith

/-- **Maximum Degree `≤ 6` for Unit-Distance Neighbors on `Plane`:**
Any finite set of unit vectors at pairwise distances `≥ 1` has cardinality at most `6`. -/
theorem unit_circle_card_le_six (S : Finset Plane)
    (hunit : ∀ u ∈ S, u 0 ^ 2 + u 1 ^ 2 = 1)
    (hpw : (S : Set Plane).Pairwise (fun u v => 1 ≤ dist u v)) :
    S.card ≤ 6 := by
  classical
  by_cases hSne : S.Nonempty
  · let A : Finset ℝ := S.image unitAngle
    have hinj : Set.InjOn unitAngle (S : Set Plane) := fun u hu v hv heq =>
      unit_eq_of_unitAngle_eq (hunit u hu) (hunit v hv) heq
    have hAcard : A.card = S.card := Finset.card_image_of_injOn hinj
    set m := A.card
    have hm_pos : 0 < m := by rw [show m = S.card from hAcard]; exact Finset.Nonempty.card_pos hSne
    let e : Fin m ↪o ℝ := A.orderEmbOfFin rfl
    have hmem : ∀ i : Fin m, ∃ u ∈ S, unitAngle u = e i := fun i =>
      Finset.mem_image.mp (A.orderEmbOfFin_mem rfl i)
    have hstep : ∀ (i : ℕ) (hi : i + 1 < m),
        Real.pi / 3 ≤ e ⟨i + 1, hi⟩ - e ⟨i, by omega⟩ := by
      intro i hi
      obtain ⟨u, huS, hu_eq⟩ := hmem ⟨i, by omega⟩
      obtain ⟨v, hvS, hv_eq⟩ := hmem ⟨i + 1, hi⟩
      have hlt : e ⟨i, by omega⟩ < e ⟨i + 1, hi⟩ := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have huv : u ≠ v := by intro h; subst h; rw [hu_eq] at hv_eq; linarith
      have hgap := (unitAngle_gap_ge_pi_div_three (hunit u huS) (hunit v hvS) (hpw huS hvS huv)
        (by rw [hu_eq, hv_eq]; exact hlt.le)).1
      rw [hu_eq, hv_eq] at hgap; exact hgap
    by_cases hm1 : m = 1
    · omega
    · have htele := step_sum_ge m e hstep (m - 1) (by omega)
      obtain ⟨u0, hu0S, hu0_eq⟩ := hmem ⟨0, hm_pos⟩
      obtain ⟨uL, huLS, huL_eq⟩ := hmem ⟨m - 1, by omega⟩
      have hlt0L : e ⟨0, hm_pos⟩ < e ⟨m - 1, by omega⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hu0L : u0 ≠ uL := by intro h; subst h; rw [hu0_eq] at huL_eq; linarith
      have hwrap := (unitAngle_gap_ge_pi_div_three (hunit u0 hu0S) (hunit uL huLS)
        (hpw hu0S huLS hu0L) (by rw [hu0_eq, huL_eq]; exact hlt0L.le)).2
      rw [hu0_eq, huL_eq] at hwrap
      have hpi := Real.pi_pos
      have hm_le : ((m : ℕ) : ℝ) * (Real.pi / 3) ≤ 2 * Real.pi := by
        have hmcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          have : m - 1 + 1 = m := by omega
          exact_mod_cast this
        nlinarith
      have hm_le_6 : (m : ℝ) ≤ 6 := by nlinarith
      have : m ≤ 6 := by exact_mod_cast hm_le_6
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp

/-- At most six pairwise separated unit vectors fit around the origin in the plane. -/
public theorem upper : KissingNumber.UpperBound 2 6 := by
  classical
  intro m x hx
  obtain ⟨unit, separated⟩ := hx
  have inj : Function.Injective x := by
    intro i j h
    by_contra hij
    have d := separated i j hij
    rw [h, dist_self] at d
    linarith
  let e : Fin m ↪ Plane := ⟨x, inj⟩
  let S := Finset.univ.map e
  have hunit (u : Plane) (hu : u ∈ S) : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    have h := EuclideanSpace.real_norm_sq_eq (x i)
    rw [unit i] at h
    change (x i 0) ^ 2 + (x i 1) ^ 2 = 1
    simpa [Fin.sum_univ_two] using h.symm
  have hpw : (S : Set Plane).Pairwise (fun u v => 1 ≤ dist u v) := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact separated i j (fun hij => huv (congrArg e hij))
  simpa [S] using unit_circle_card_le_six S hunit hpw

end LeapsInBounds.Proofs.KissingPlane

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
