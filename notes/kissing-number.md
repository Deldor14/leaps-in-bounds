# Kissing numbers

Notes on constructing witnesses for lower bounds. A witness is a set of integer vectors of one squared norm (see the [certificates README](../certificates/README.md)), and the checker caps coordinates at 2^20 in absolute value.

## Rounding codes that have slack

Henry Cohn's table of spherical codes (https://spherical-codes.org) gives coordinates in floating point. When a code's largest cosine is clearly below 1/2, it needs no exact coordinates: each point x can be replaced by an integer point on the sphere of squared norm R^2 near R x.

To find such a point: round R x, set aside the coordinate that is largest in absolute value, move eight of the others by -3 to 3 each (7^8 combinations), keep the combinations for which R^2 minus the sum of the other squares is a perfect square, and take the one nearest to R x. With R = 100000, every point of the two codes below had one within 5.3 of R x, which moves a cosine by about 1e-4 at most. Each code took about half a minute with numpy.

- 11 dimensions, 592 points (largest cosine 0.499665577095 in the table): largest cosine 0.4997163 after rounding ([certificate](../certificates/kissing-number/kissing-number-11-lower-592.yml)).
- 12 dimensions, 840 points (largest cosine 0.498995651605 in the table): largest cosine 0.4990468 after rounding ([certificate](../certificates/kissing-number/kissing-number-12-lower-840.yml)).

The table credits both codes to Vadim Borisov, 2026. They are not the constructions that first gave these sizes (`ganzhinov-2022` and `leech-sloane-1970`), only codes with the same number of points.

Codes with too little slack can't be handled this way. Rounding moves a cosine by about 5 / R, which is about 5e-6 even with coordinates near the cap of 2^20.

- 11 dimensions, 593 points (`novikov-et-al-2025`): the table's code has largest cosine 0.4999997274, a slack of 2.7e-7: too coarse.
- 12 dimensions, 841 points (`takhanov-assylbekov-yun-2026`): largest cosine 0.4999999357, with 1382 pairs within 1e-7 of 1/2: too little slack.
- 11 dimensions, 604 points (`bianchi-et-al-2026`): the table's code has exact-looking coordinates. 496 of its points have all coordinates in 0, ±1/2, ±1. The other 108 have multiples of sqrt(2) in the last three coordinates, such as sqrt(2)/6 and 2 sqrt(2)/3. Inner products between the two kinds take values such as 1/4 + sqrt(2)/6, and 19704 pairs of points have inner product exactly 1/2. Integer vectors of one norm have rational cosines, so this code as given can't be a witness in any number of coordinates, and with so many pairs at exactly 1/2 it can't be rounded either. The 108 points have rational inner products with each other (0, ±1/2 and -1).

Ideas not tried: for the 593 and 841 codes, picking among several nearby sphere points for each vector so that the tightest pairs all move apart, or finding an exact description of the configurations. For the 604 code, whether it can be deformed into a rational one wasn't examined.

## Leech and Sloane's layered arrangements in 13 to 15 dimensions

The local arrangements P13a, P14b and P15a of `leech-sloane-1971` (section 4.3) have integer coordinates once doubled, except that the last coordinate of P14b is a multiple of sqrt(3) and that of P15a a multiple of sqrt(2). Dividing that coordinate by the root and writing it three times (twice) keeps every inner product and the dimension of the span, as in the 510-point construction in 10 dimensions, so all fit in 16 integer coordinates.

- 13 dimensions, 1130 points: [certificate](../certificates/kissing-number/kissing-number-13-lower-1130.yml).
- 14 dimensions, 1582 points: builds and passes the same checks.
- 15 dimensions, 2564 points: [certificate](../certificates/kissing-number/kissing-number-15-lower-2564.yml).

Ingredients, all from the paper: the (12, 144, 4) code made of the Steiner system S(5, 6, 12) (sums of pairs of rows of the 12 x 12 Hadamard matrix of section 2.6, and their complements) and twelve loose codewords, whose six pairs were chosen with three inside the central hexad and three outside it; the Steiner system S(3, 4, 14) from the 13 base tetrads of section 4.3 under the permutation of order 7; and shortened extended Hamming codes for the adjacent layers. A check of the pairwise inner products suggests that the adjacent layers need only a binary code of minimum distance 4 on one side and a translate of it by a word of weight 2 on the other.

## Ganzhinov's configuration in 14 dimensions

The 1932-point configuration of `ganzhinov-2022` (section 5.5) has inner products 0, ±1/4, ±1/2 and -1, and comes out in 14 integer coordinates directly: write C^7 as seven real parts and seven imaginary parts and scale by 2 sqrt(2) ([certificate](../certificates/kissing-number/kissing-number-14-lower-1932.yml)).

The paper splits the 126 roots of E7 into nine cross polytopes, B0 (the coordinate axes) and B1 to B8, without listing B1 to B8. With the roots as in the paper, the other 56 lines contain 64 sets of seven orthogonal lines, and there are 64 ways to split the 56 lines into eight such sets. All 64 give a valid configuration of 1932 vectors.

## Not reached

- 13 dimensions, 1154 points (`zinoviev-ericson-1999`, which also gives 1606 in 14 dimensions): Cohn's table has no coordinates for this size, and the paper wasn't read, since its page on mathnet.ru refused an automated download. The construction is from codes and may have integer coordinates as it stands.
