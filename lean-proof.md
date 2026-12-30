# Map from the written proof to Lean

Section numbers refer to [the written argument](sources/proof.md). The notation
and assumptions for the claims are those of [the statement](sources/target.md).
In particular d is positive, the target is nonempty and proper, and the budget
δ lies in [0,1]. Write c for the infimum of periodic costs and U for the uniform
cost. The names below belong to the namespace
`SignedPowerCriterionEquidistributionPositiveEntropy`.

| Section and argument | Lean status |
| --- | --- |
| 1. Descent from a common family of p-adic coefficients | Replaced by `common_scale` and `common_rows_finite` in Descent. A rational linear functional fixing 1 and a common denominator suffice. Signed weight of the resulting integer coefficients controls the sum. |
| 1. Successive extraction of a common expansion | `common_expansion` in Expansion uses a free ultrafilter and compactness. |
| 1. Distinct rows, large gaps and disjoint positive differences | `selection` in Selection takes an arbitrary infinite subfamily, with the number of terms expressed as r+1. |
| 2. Divergence and bounded tests | `root_divergence`, `finite_divergence` and `test_divergence` prove the square-root comparison, (2) and the complex test version for two finite laws with the first supported on the support of the second. The infinite-divergence case is unnecessary for joint laws compared with products of their marginals. |
| 2. Entropy of finite laws | `entropy_range_bound` compares with the uniform law on the finite type. |
| 2. Information at a fixed prefix | `mixture_identity` identifies divergence from a product with the entropy drop for the mixture. `mixture_entropy` proves concavity in this form and `mixture_test` bounds the change of a complex test at a single prefix. |
| 2. Averaging over prefixes | `prefix_replacement` in Replacement handles finite conditional laws satisfying the mixture identity at each prefix. `mass_given`, `mass_pair`, `mass_mixture` and `replace_observation` implement the mixture for finite observations. `replace_window` specializes to an actual prefix and a raw window with a finite future observation. |
| 2. Overlapping windows | `sliding_drop` and `sliding_entropy` prove the telescoping estimate for drops of a residual entropy bounded above at the first q offsets by the entropy of a law on at most Q^m elements and nonnegative at the last q offsets. `entropy_chain`, `entropy_refine` and `exchange_drop` implement the chain rule and conditioning comparison. `prefix_window_eq`, `window_info_mono`, `window_info_bounds` and `window_info_sum` prove the information bounds including (4) for finite input laws. |
| 2. Role averages | `role_sqrt_bound` handles the Cauchy–Schwarz step given a sum bound on nonnegative information values, grouping at most K tuples per position. |
| 2. Subset sampling and variance | `subset_distribution` gives the inclusion probabilities and expected size for independent sampling. `inclusion_variance` proves the variance formula for future sets of common size that are pairwise disjoint within a group. |
| 2. Information averaging | `group_information` controls the centered term without independence of the information and the count. `sampled_information` sums over positions, assuming a monotone information function in [0,q] and the deterministic sum bound (4). |
| 2. Dependence on the row count | `role_error` combines the variance and square-root bounds at a fixed role, assuming the information bounds and the per-tuple error estimate. `role_error_small` makes the normalized expression arbitrarily small for fixed parameters, for some inclusion probability and all sufficiently large row counts. |
| 3. Positions in a fixed role | `future_positions` proves disjointness and cardinality for active rows with the separation properties. `separated_role_error` applies the role bound under the same information and error assumptions as in Section 2. `observed_role` in Resampling proves the single-role estimate with those assumptions discharged for a finite law, a common finite observation vector and bounded tests with the stated future dependence. |
| 3. Modular sum (5) | `window_split`, `window_shift`, `window_sum` and `modular_error` in Modular handle arbitrary p-adic summands and an intercept with shifts at most the output position. |
| 3. Product lemma | `window_mul` gives the transformation of a window from its prefix and raw window. `hybrid_difference` telescopes products, `windowMean_cast` and `otherFactors_cast` recover earlier conditional means from the available prefix, and `windowMean_affine` identifies the replacement law on terms weighted by input probability. `hybrid_step`, `shift_roles` and `product_role` apply this to one role of bounded product tests with common later coefficients. `product_bound` sums all roles and gives an arbitrarily small error times the prefix length and row count for sufficiently many rows, uniformly in finite input laws. |
| 3. Phase separation and contraction on a good prefix | `phase_gap` and `phase_contraction` in Phases give the cosine and conditional modulus bounds for a finite probability law under the phase fiber mass bound. |
| 3. Valuation in (6) | Replaced exact fiber sizes by the upper bound `frequency_fiber` for nonempty or empty fibers after an injection. `block_contraction` uses gcd ≤ p^v when h ≠ 0 and v bounds the p-adic valuation of its absolute value, and takes the bound on all sets of at most p^v final blocks as input. `window_tail`, `window_character` and `window_contraction` in TailPhase apply this to a unit times representatives with a fixed prefix and prescribed final blocks. |
| 3. Exponential bound in (6) | `conditional_contraction` bounds an average of complex numbers of norm at most one with improved bound on a good set. `product_contraction` gives the exponential estimate for products satisfying the individual bounds and an intercept of modulus one. `tower_weight` and `tower_complex` implement two-stage conditioning, with the original law as the default on null fibers. `fine_contraction` and `conditional_phase` give the individual bound for actual windows of a unit times a finite p-adic input under the entropy and valuation conditions in Section 5. `draw_fourier` factors the conditional expectation for independent draws and `draw_contraction` proves (6) for those draws with the entropy threshold as the good event. |
| 3. Uniform approximation | Replaced convolution by Mathlib's Fourier span density. `approximate_character_span`, `approximate_same_mean` and `approximate_real_same_mean` give uniform approximation, correct the constant term and symmetrize for real input. `finite_test` controls linear tests by finitely many frequencies, and `polynomial_bound` applies product resampling to the total discrepancy of polynomial sums, allowing translations depending on row and output position. |
| 4. Character test for convergence | `weak_of_characters` proves weak convergence from convergence to zero of all nonconstant Fourier integrals. `weak_of_frequency_decay` specializes to times-m pushforwards along M. |
| 4. Reversed stationary digits | `index_add`, `index_window` and `index_residue` express the shift and truncation identities for the floor index. `orbit_integral` uses the distribution of this finite index in place of a two-sided process. |
| 4. Positive entropy | Replaced the entropy-rate argument. If every event is predicted by the image, `finite_predictor` approximates finite labels by a finite digit predictor. `entropy_code`, `rare_code` and `compress_observation` encode a block by its end and the prediction errors. `not_predictable` applies the entropy bound to rule this out. |
| 4. Small conditional atoms | Replaced by `predict_or_expand` and `small_branches`. A Hahn decomposition supplies a region of expansion when prediction fails. Ergodicity then makes all measurable injective branches of high iterates small in measure. `unpredictable_index`, `chance_deficit` and `suffix_chance` turn this into a bound on the average probability of low conditional entropy. |
| 4. Decay and convergence | `orbit_draw` controls products of conditional character means. `orbit_error` and `orbit_integral` compare truncated rows with the Fourier integral. `finite_large_coefficients` applies `selection` inside the failure set before choosing the digit length and contradicts `product_bound`. `circle_criterion` combines the two directions. |
| 4. Binary source | `binary_shift_ergodic` uses the tail zero-one law. `prefix_prob`, `prefix_bound` and `ae_has_zero` control finite prefixes and the exceptional all-one sequence. |
| 4. Coding and entropy | `radix_semiconj` and `readBit_radix` handle multiplication and recovery when the tail contains a zero. Replaced the entropy evaluation by `coded_entropy`, using the largest atom bound to prove positivity. |
| 4. Character obstruction | `signed_fourier` bounds departure from 1 using invariance. `weak_fourier` and `finite_of_convergence` test a fixed positive frequency. |
| 4. Concentration and the converse | `concentrated` constructs a biased Bernoulli factor for each threshold. `convergence_implies_escape` proves (B) ⇒ (A) at every positive integer frequency. |
| 5. Attainment of the periodic minimum | Replaced the graph on length-(d−1) words by a graph on length-d words. `short_walk_bound` splits closed walks at repeated vertices. `cycle_attained` recovers a periodic sequence with period at most p^d, sufficient for attainment. |
| 5. Strict periodic gap | Replaced by `cycle_lt_uniform` in Rotation. Averaging over rotations of length-d words gives the uniform cost. The zero orbit either costs zero or exceeds the average. |
| 5. Periodic lower bound on upper cost | Replaced by `close_prefix` and `cycle_le_upperCost`. Closing a prefix controls the boundary loss. The bound loses at most d−1 starts. `internal_average` deduces (9) since d−1 ≤ p^(d−1)−1. |
| 5. Spread of final blocks | `entropy_small_set` compares to a mixture of the uniform law on a nonempty small set and the ambient uniform law. `spread_of_entropy` bounds mass on sets of size at most p^v for L > 0, ε ≤ 1 and logₚ 2 + v ≤ εL/2 when the entropy is at least εL. |
| 5. Prefix gains (12) and (13) | `prefix_gain` identifies the entropy difference with the mean conditional window entropy. `good_prefix_gain` and `summed_gain` control the count of good prefixes by summing entropy deficits. `chance_sum` and `row_frequency` use conditional probabilities of these events. For a positive number r of roles, M positions and offsets satisfying Aₗ + M + k + L ≤ N, the summed probability of total conditional probability at least rε is at least the N-digit entropy minus (N−M) and 2Mε, for ε ≥ 0 and L > 0. |
| 5. Good and bad rows | `draw_close` combines character estimates for a fixed polynomial. `draw_good` chooses L and the positive number of roles before the extra low digits for any positive tolerance and 0 < ε ≤ 1. `draw_lower` preserves a global lower bound on real parts. `draw_row_lower` combines the global and good-event bounds with the frequency estimate for each resampled row. |
| 5. Minorant | `arc_bump` and `grid_minorant` approximate grid values from below using continuous functions. `residue_average`, `cell_sum`, `cell_average` and `cell_lower` give the grid average and lower bound. `window_cell` places the phase in the corresponding half-open cell and `cell_polynomial` supplies a polynomial with the required error bounds. |
| 5. Counting starts and carry loss | `window_digit` and `window_count` count translated starts at fixed internal offsets. `carry_scale` and `row_cost` transfer this bound to the polynomial sum with error at most 2ε per window. |
| 5. Conditional entropy estimate (10) | Replaced by `finite_estimate` for uniform laws on arbitrary lifts of distinct length-N residues, sufficient for (14). `uniform_label` computes their prefix entropy. `cost_sum` and `loss_bound` combine the row sums with the resampling and boundary errors. The number of terms is r+1. The cutoff on N can depend on the rows and is uniform in the translations and input law of this form. |
| 6. Dimensions from covers | `fiber_diam`, `dimH_le_box`, `dimH_le_packing`, `packing_mono` and `packing_le_one` in Dimension. |
| 6. Empty range and scalar comparison | `shifted_empty` handles δ < c. `budget_le_uniform` handles the scalar inequality for nonnegative δ and 0 ≤ c < U. `shifted_outer_ranges` proves the shifted bounds for δ < c or U ≤ δ. |
| 6. Fixed-intercept count (14) | `count_from_uniform_input` in UniformInput deduces the count from a lower bound for the sum of costs on uniform laws on distinct residues. It takes one successful representative for each occupied residue. |
| 6. Packing-null shifts and countable union | `packing_of_lists` in Counting absorbs the shift counts and sends the upper box allowance to zero at fixed list size. `shifted_of_counts` in Cover applies selection and `eventual_cost` to obtain such lists under (A) and a uniform count estimate. |
| 6. Removing the cost slack | `packing_from_uniform_input` uses the uniform-law version of (10) with arbitrarily small positive error as a premise. It takes the budget slack equal to that error and passes to the limit for δ ≥ c. `shifted_upper` supplies that premise with `finite_estimate`, then uses the ambient bound and the empty range. |
| 7. High budgets | Replaced by `residue_mass`, `mass_le_ediam`, `full_dimH`, `prefix_law`, `independent_digits`, `word_law`, `independent_words`, `disjoint_frequency`, `overlapping_bound`, `ae_cost` and `full_visits`. Haar almost surely gives upper cost at most U for each multiplier prime to p. The upper bound on frequency suffices. |
| 7. Prescribed and free runs | `quadratic_schedule`, `prescribed_code`, `zero_run`, `zero_word_count` and `dilute_cost` implement the growing runs and their cost estimate for targets containing zero. |
| 7. Uniformity of free digits | Replaced by `preserves_residues` and `free_cost`. Reading the product on just the free positions gives a Haar distributed p-adic integer for each multiplier prime to p and Haar input. |
| 7. Lower dimension and approximation | Replaced the mass argument on the constructed set by a Hölder decoder on the image of a full-dimensional set. See `decoder_on_dimension`, `rational_lower` and `zero_word_lower`. The four lower bounds require no escape assumption. |
| 7. Matching law | `dimension_of_packing` deduces all four equalities for a zero-word target given the packing upper bound for infinitely many visits. `escape_implies_dimension` supplies that bound from `shifted_upper` with singleton zero shift sets. |
| 8. Diagonal consequence | `diagonal_of_dimension` derives the diagonal upper test from (C). |
| 8. Signed carries | Replaced by `change_count`. For a sum of r signed powers modulo p^N, the number of adjacent changes in the first N digits is at most r p/(1−1/p). |
| 8. Rare ones and the mass bound | Replaced by `block_encoding`, `sparse_code`, `decoder_dimension`, `scale_dimension` and `sparse_upperCost`. The sparse code has one 1 per block of length p^k and a Hölder inverse for positive k. |
| 8. Necessity | `diagonal_implies_escape` proves the diagonal test implies (A). Together with `diagonal_of_dimension` this gives `dimension_implies_escape`. The two equivalences are `dimension_criteria`. |
| 9. Deleting zero subsums | Replaced by `shortest_nondegenerate` using minimality of a signed representation. |
| 9. Rational equation and multiplier recovery | `coordinate_den` recovers the coprime multiplier as a reduced denominator. `unit_equation_obstruction` produces infinitely many nondegenerate solutions from an infinite bounded-weight subfamily with finite prime support. |
| 9. Finiteness theorem | Replaced the passage to rational \(T\)-units \(u_i=a_i x_i\) and recovery of \(x_i\) by directly proving finiteness of nondegenerate solutions of \(\sum_i a_i x_i=1\) for fixed rational \(a_i\) and \(x_i\) in a fixed finitely generated subgroup of \(\mathbb Q^\times\). `rational_unit_finiteness` applies the number-field unit equation theorem `NumberField.finite_setOf_sum_mem_eq_one` of Subspace-Theorems to the field of rationals and handles zero coefficients separately. The complex statement `complexUnitEquationFiniteness` is kept as a definition and assumed by no theorem. In `signedPowerCriterion` this contradicts `unit_equation_obstruction` and gives (A) for finite prime support. |
| 9. Choice of period and common preimage | Replaced the supported divisor calculation by `repunit_coprime` and `common_preimage` in Repunits. For a prime period longer than every prime in the support, the geometric sum is coprime to every multiplier. A block divisible by p−1 then has a common preimage modulo p^ℓ−1 for an infinite subfamily. |
| 9. Approximation of the minimizing cycle | `adjust_two` changes at most two low digits. `period_bound` and `compare_strips` control the incomplete period and both ends, giving `adjusted_period` with mean below any prescribed strict upper allowance or equal to it. |
| 9. Carry stabilization | `prescribed_run` bounds the carry at the beginning of a prescribed block. `repeat_block`, `integer_correction` and `repeated_carries` show eventual agreement with the periodic target for each compatible multiplier, uniformly over the possible incoming carries. |
| 9. Periodic targets along an infinite residue subfamily | `periodic_word_count` and `periodic_budget` bound costs with the lengths scaled by the period. `periodic_rational` and `finite_support_lower` give both lower bounds for infinitely many visits in all ranges. `below_cycle` and `above_uniform` give equality outside c ≤ δ < U. Under the additional premise (A), `support_dimension_of_escape` gives equality for all budgets. |
| 9. Ternary specialization | `ternary_cost` and `ternary_high` give the cost and the four dimension equalities for δ ≥ 1/3. `ternary_lower` gives the four lower bounds at every budget. `signedPowerCriterion` applies the arithmetic argument to powers of two and uses `ternary_of_escape` to give all four equalities throughout [0,1]. |
| 10. Numerical illustrations | No theorem relies on these computations. They are outside the mathematical claims. |

## Deterministic replacement for the rare-digit argument

For a change between indices j and j+1, truncate a signed sum after
exponent j+1. Its absolute value must be at least p^j. Otherwise the
two digits are both zero or both p−1, according to the sign. After
division by p^j, each term of exponent e contributes only at j ≥ e−1,
with total charge at most H = p/(1−1/p).

Suppose an infinite family has signed weight at most R after dilation
by D > 0. Encode each successive block of k input digits by a single
one at the corresponding offset in an output block of length L = p^k.
The inverse on the image is Hölder of exponent k/L, so the image has
Hausdorff dimension at least k/L. Scaling by D preserves this lower
bound. For each multiplier in the family the first N ≥ L digits of its
product with a scaled point need at most R(⌊N/L⌋+1) signed powers
modulo p^N. This gives an upper change frequency of δ = 2RH/L.
For the diagonal target choose a positive integer k > 2RH/U. Then
δ/U < k/L ≤ 1, which contradicts the proposed upper bound at δ.

## Free digits and the zero-word lower bound

Fix a target containing the zero word and positive integers k ≤ L
with kU < Lδ. In the interval from L n² up to but excluding L(n+1)²
put k(2n+1) free digits first and fill the rest with zeros. The free
positions contain a copy of the input sequence. For a fixed multiplier
m prime to p, read the product on those same positions. Equality of
prefixes of length j in the resulting sequence is equivalent to equality
of the corresponding input prefixes. This follows successively by
cancelling m on each finite quotient and using the prescribed digits
between free positions. The induced permutation at every level preserves
uniform probability. The upper cost of the extracted product is thus at
most U almost surely, simultaneously for the countably many multipliers.

In each zero run at most the first m positions can be affected by
multiplication. The window estimate allows 3(m+d) extra starts per
block pair. The strict budget inequality absorbs both this linear
error in the number of pairs and the last incomplete pair. Each k n
input digits can be read from the first L n output digits of the
encoding for every n. Its inverse has Hölder exponent k/L on the image.
The set of good inputs has dimension one by `full_of_ae`, so its image
has dimension at least k/L. Rational approximation gives the lower
bound including the endpoints.
