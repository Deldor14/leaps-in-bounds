# No-three-in-line problem

## Sources of configurations

- Achim Flammenkamp's page, http://wwwhomes.uni-bielefeld.de/achim/no3in/readme.html, has dated announcements of new grid sizes since 2025 and a database of known configurations, which its "Show" form (a POST to `/cgi-bin/cgiwrap/achim/script_lookup` with `size` and `index`) prints as a grid of `o` and `.`. Solutions for n = 65 to 78 were taken from it.
- The page's coded configurations (`data_1997/known_solutions`, and the encoding described on the page) give a symmetry character, then the two chosen columns of each row in turn. That list has solutions for every n <= 46 and for 48, 50 and 52.
- Prellberg's file, https://oeis.org/A272651/a272651_15.txt, lists solutions for n = 47 to 64 as (x, y) coordinates.

## Searches

- Recent 2n-point solutions all have a symmetry: rot4 (quarter-turn) for even n, and rct4 (quarter-turn except on one long diagonal) for odd n. They came from constraint satisfaction (`prellberg-2025`), GPU enumeration, and a SAT solver (`heule-2026-06-17` and later).
- Extending by hand fails: placing a solution for n - 1 (148 points for n = 74, 152 for n = 76) in a corner of the larger grid, in all four ways, leaves no empty grid point that can be added without making three in a line. This gives only 2(n - 1) points for n = 75 and 77.

## Upper bounds

The only upper bound is the trivial 2n, since each row holds at most two points. Proving D(n) < 2n for a specific n would take an exhaustive search over all configurations, which has so far only been done within single symmetry classes.
