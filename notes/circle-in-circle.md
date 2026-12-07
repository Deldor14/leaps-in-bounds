# Packing unit circles in a circle

## Witnesses from Packomania coordinates

- Packomania's coordinates (`http://www.packomania.com/cci/txt/cci{n}.txt`, 12 decimal places, for circles of radius r(n) in a unit circle; scale by 1/r(n)) give upper-bound witnesses for every n = 1 to 36.
- Exact witnesses work for n = 1, 2, 3, 4, 6, 7, 18 and 19: each coordinate was recognized as a + b√m with small rational a, b (m = 2 or 3), then checked exactly at the known optimal radius. Packomania's packings of 18 and 19 both have radius 1 + √2 + √6, with coordinates in Q(√3).
- n = 13 (R = 2 + √5, proved optimal by Fodor) has an outer ring of 10 centers at distance 1 + √5 from the origin in 5-fold symmetry, so its coordinates involve sin 36° = √(10 − 2√5)/4, which isn't a sum of rational multiples of square roots. It therefore needs a rounded decimal witness; an exact one would need a witness format with nested radicals (a checker change).
- For the other n, decimals work: scale the packing up by 1 + 10^-8, round centers to 9 places and round the radius up to 8 places, about 4 × 10^-8 above the record.

## Lean lower-bound proofs

- Centers within ρ = R − 1 of the origin satisfy ∑_{i<j} |cᵢ − cⱼ|² = n ∑ |cᵢ|² − |∑ cᵢ|² ≤ n²ρ², and the sum is at least 2n(n − 1), so ρ² ≥ 2(n − 1)/n. This proves R(1) ≥ 1, R(2) ≥ 2 and R(3) ≥ 1 + 2√3/3 (`CircleInCircleBasic.lean`). It is optimal only for n ≤ 3 and is a valid but weak lower bound for every n.
- Oler's inequality, n ≤ π(R − 1)²/(2√3) + π(R − 1)/2 + 1, gives lower bounds for n = 22 to 36 (4.9 to 6.3, one decimal) as Lean proofs. Exact Oler thresholds are about 0.1 higher; for n = 22 and 23, R(20) ≥ 5.122 (literature) is stronger by monotonicity.
- R(4) = 1 + √2: four planar vectors can't have all pairwise angles obtuse, so two centers are at most 90° apart seen from the origin, and ρ ≥ √2 (`CircleInCircleFour.lean`).
- R(5) to R(9), the classical optima of Graham (1968) and Pirl (1969), use the smallest angular gap between consecutive centers, wrapping from the last direction to the first, so repeated directions and a center at the origin need no special case (`CircleInCircleSix.lean`). R(7) ≥ 3 follows from R(6) ≥ 3, since part of a packing is a packing. For R(8), two centers can't both lie within ρ/3 of the origin, so seven lie in the outer annulus; R(9) uses two angular widths for the case of two centers near the origin. The exact values for n = 5, 8 and 9 involve sin(π/n), which the radical format can't express, so the certificates prove a 12-decimal rounding down.

## Ideas

- The upper-bound records below 36 haven't changed since about 1998 (see the literature), so new witnesses there are unlikely; the activity is in lower bounds, through computer-assisted proofs.
