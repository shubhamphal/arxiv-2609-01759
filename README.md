# arxiv-2609-01759

Lean 4 formalization resolving the High-Girth Distance-`k` Conjecture and the stronger High-Girth
Distance-`k` Chopping Conjecture (Conjecture 6.6 of Gulce Kardes and Benjamin Rossman, *On Top-Down
and Local Lower Bounds for AC^0 Circuits*, arXiv:2609.01759, <https://arxiv.org/abs/2609.01759>),
by Shubham Milind Phal and Gemini (Google DeepMind).

## Main Results

All definitions and theorems live in namespace `Arxiv260901759` (`Arxiv260901759.lean`):

- `hashimoto_five_term_and_bass_ihara` and `hashimoto_spectral_norm_and_mixing`: five-term
  Hashimoto non-backtracking matrix power identity in terms of spherical Chebyshev polynomials,
  girth-projected distance-`k` adjacency operator and Moore bound, multigraph Bass-Ihara trace
  identity, and exact operator-norm and two-sided directed-edge expander mixing inequalities on
  finite `n`-regular simple graphs with `egirth(G) > 2 * k` and nontrivial spectral bound `Lambda`.
- `terminal_rectangle_area_bounds`, `spectral_chopping_and_protocol_lower_bounds`, and
  `distributional_randomized_and_nondeterministic_bounds`: sharp spectral area upper bounds on
  two-sided and one-sided distance-`k` terminal rectangles (`|A| * |B| < 225 * k^2 * (rho / q)^(2*k)
  * |V|^2` and `|A| * |B| < 4 * (2*k + 1)^2 * (rho / q)^(2*k) * |V|^2`), chopping-game lower bound
  `m^d > (q / rho)^(2*k) / (225 * k^2)`, alternating `d`-round `L`-bit lower bounds (for both
  Alice-first and Bob-first turn orders), adaptive binary decision-tree and asymmetric two-round
  `(M_1, M_2)` lower bounds, and distributional, public-coin randomized (via Yao's principle), and
  nondeterministic monochromatic rectangle-cover lower bounds for any fixed error `eps < 1 / 2`.
- `broder_shamir_nonbacktracking_expectation`, `exists_high_girth_expander_all_degrees`,
  `high_girth_chopping_and_all_model_resolution`, and `high_girth_distance_k_conjecture`:
  non-backtracking Broder-Shamir trace expectation on random permutation lifts, girth-preserving
  edge surgery and involution switching producing finite connected `n`-regular simple graphs with
  `egirth(G) > 2 * k` and `Lambda <= 4 * n^(3/4)` for every `k >= 1` and every degree `n >= 257`
  (even or odd), and affirmative resolution of Conjecture 6.6 with explicit linear constant
  `c_d = 1 / (4 * d)` alongside simultaneous chopping, binary-tree, asymmetric two-round,
  randomized, and nondeterministic lower bounds (while Boolean-hypercube Conjectures 4.8 and 4.9 of
  arXiv:2609.01759 remain open).
- `matching_ball_coloring_upper_bounds`, `projective_plane_exact_benchmark`,
  `infinite_tree_jump_and_local_indistinguishability`,
  `girth_threshold_sharpness_and_universal_lower_bound`, and
  `k_local_hypercube_and_bch_cayley_quotients`: one-round impossibility and matching greedy
  distance-`2*k` ball-coloring upper bounds of `O((k / d) * log_2 n)` bits per round across all
  `d >= 2`; exact distance-`2` terminal-rectangle area `(q + 1)^2` and optimal two-round alphabets
  `(q^2 + q + 1, q + 1)` on projective-plane incidence graphs `PG(2, F)`; three-round
  `ceil(log_2 n) + ceil(log_2(2*k + 1)) + 1`-bit protocol on the infinite `n`-regular tree `T_n`
  contrasted with locally `B(v, k)`-isomorphic finite graphs requiring `(k / 3) * log_2 n` bits;
  zero-bit protocols at `egirth = 2 * k` versus universal expansion-free floor `2 * log_2 n` for
  `egirth > 2 * k`; and explicit odd-power binary BCH Cayley quotients over `F_{2^t}` yielding
  connected `k`-local `(2^t - 1)`-hypercubes of order at most `2^(1 + k*t)`.

## Repository Layout

- `Arxiv260901759.lean`: complete self-contained formalization and exported theorems.
- `Challenge.lean` and `Solution.lean`: standalone statement specification and solution entry point
  verified by `comparator` via `comparator.json`.
- `paper/arxiv_2609_01759.tex` and `paper/arxiv_2609_01759.pdf`: 23-page mathematical exposition.
- `formalization.yaml`: metadata formatted for the Palomar registry
  (<https://submit.palomar-registry.org/>).

## Building and Verification

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## License

Apache License 2.0 (see `LICENSE`).
