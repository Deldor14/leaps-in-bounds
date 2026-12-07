# Moser's worm problem

Only Lean proofs are accepted for this family. The bounds 0.239 ≤ C ≤ 0.2463322372... rest on Keller's Lean proof, which is too large to check here.

## Keller's Lean proof (keller-2026)

Both bounds are proved as `MoserWorm.lower_bound` and `MoserWorm.upper_bound` in https://github.com/ethan-keller/moser-worm-improved-bounds (Apache-2.0; commit 9a3394130fe4f7b1df6ffdeffda16601795d9ce4; Lean v4.33.1), with the plane as `ℂ`. `LeapsInBounds.Proofs.MoserWormKeller` copies his definitions (`MoserWorm/Common/Defs.lean`) verbatim and proves that his two theorems imply `RadicalLowerBound [(239, 1)] 1000` and `RadicalUpperBound [(7170601298323360123534337, 1)] 29109471743520000000000000`, along the linear isometry `Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`, which preserves volume (`LinearIsometryEquiv.measurePreserving`) and arc length (an isometry is 1-Lipschitz both ways, `LipschitzOnWith.comp_eVariationOn_le`). His theorem types were checked to match `KellerLower` / `KellerUpper` by elaborating them against a verbatim copy of `Defs.lean` (the upper one after unfolding `areaK`, a rational).

- **Why not ported.** His proof checks generated certificates (13 MB lower, 22 MB upper, compressed) with `decide +kernel`: his README reports about 4 h (lower, 50 jobs) and 1 h (upper, 12 jobs) on a 64-core machine. That is far over the size limit and the time available for checking here.
- **Palomar.** Palomar's submitter-selectable profiles are 16 (or, for allowlisted accounts, 32) cores, with a budget of about 5.5 h for the whole job, including Mathlib and replay through two kernels; the 64-core profile is operator-only. Palomar also requires a `module` header on every file and at most 10,000 lines per file, which his project (its generated modules are written at verification time) may need changing for. Registering it would need a repository with Keller's proof plus the transfer above, and a Palomar maintainer to choose the larger profile.

## Other attempts

A proof that the disk of radius 1/2 is a cover (every unit arc lies within 1/2 of the midpoint of its endpoints, from `eVariationOn.edist_le` and `eVariationOn.Icc_add_Icc`) gives only 0.7854, which is weaker than the known bounds.
