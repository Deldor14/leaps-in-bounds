# Ranks of small matrix multiplication tensors

## Sedoglavic's catalog

Sedoglavic's catalog (https://fmm.univ-lille.fr/) has a scheme for every format up to 32 × 32 × 32. Each format's page links `{n}x{m}x{p}_tensor.mpl.bz2`, a Maple file whose `Tensor:=TriadSet([Triad([U, V, W]), ...])` lists the terms, with `A B = ∑ trace(Uᵀ A) trace(Vᵀ B) Wᵀ`. So `U`, `V` and `W` are this family's `u`, `v` and `w` (`n × m`, `m × p` and `p × n`), and the rows of each `Matrix(r, c, [[...], ...])` can be copied as they are. Pitfalls:

- Some entries are families with free parameters, not single schemes, such as `l` in the 3 × 3 × 3 scheme and `a11`, `a12`, … in the 2 × 3 × 5 and 2 × 4 × 6 schemes. Any values that keep the denominators nonzero give a valid scheme. Setting every parameter to 1 worked for 3 × 3 × 3, while 2 × 3 × 5 and 2 × 4 × 6 needed other values (some denominators vanish at 1).
- A few formats are built as tensor products of smaller schemes, such as ⟨2,3,6⟩ = ⟨2,3,3⟩ ⊗ ⟨1,1,2⟩. The catalog lists the product, not a separate source.
- The catalog's scheme isn't always the one in the cited paper. For example, its 4 × 4 × 4 scheme is the rational variant by Dumas, Pernet and Sedoglavic of AlphaEvolve's complex one, and its 2 × 2 × 2 scheme is a symmetric form, not Strassen's original.

## Field and characteristic

The rank here is over ℂ, and witnesses take rational coefficients. Flip-graph searches (Kauers and Moosbauer, and later work) usually run over 𝔽₂ and then lift the scheme to ℤ by Hensel lifting. Some schemes found over 𝔽₂ have no known counterpart in characteristic 0, such as AlphaTensor's rank-47 scheme for 4 × 4 × 4. A scheme over 𝔽₂ doesn't certify anything here until it has been lifted and checked over ℚ.

## Ideas

- Lower bounds are hard to certify. The best ones, such as Bläser's 19 for 3 × 3 × 3, rest on algebraic arguments that haven't been formalized. Small cases such as R(⟨2,2,2⟩) ≥ 7 might be within reach in Lean.
- Upper bounds for formats here can also come from larger flip-graph searches seeded with the best known scheme, or with symmetry, as Moosbauer and Poole did.
