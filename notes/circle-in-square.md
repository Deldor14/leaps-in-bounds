# Packing unit circles in a square

## A maximum-width proof for nine centers

Schaer's subdivision places one point in each of the nine equal cells. Scale the points to `[0,6]²` with pairwise distances at least 3. In either coordinate, measure the width of a point with coordinate `t` by `t` in the first cell, `|2t−6|` in the middle cell and `6−t` in the last cell. The largest of the eighteen widths is at most 2.

If this maximum is positive, call it `s`. In a row the vertical difference is at most `s`. Each horizontal gap must exceed `3−s/2`, since `s²+(3−s/2)²<9` for `0<s≤2`. The two gaps then make all three horizontal widths in that row strictly smaller than `s`. The same reasoning in each column does this for the vertical widths. This contradicts attainment of the maximum, so the grid is the only configuration. This finite argument implements the shrinking boxes in [Schaer (1965)](https://doi.org/10.4153/CMB-1965-018-9).
