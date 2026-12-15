import P.FieldRangeLeOfRatiosGenerate_M39727
import P.SmallHeightProjectorCriteria_M03238

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

section
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure ScaledRoundingBounds : Prop where
  generators_mem_ker_of_span_eq : ∀ l, 1 ≤ commute_or_bounded_common_multiple K τ l ∧ commute_or_bounded_common_multiple K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ commute_or_bounded_common_multiple K τ l ∧ commute_or_bounded_common_multiple K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  generator_index_injective : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → scaled_filtration_equivariant_le K dep β i = scaled_filtration_equivariant_le K dep β' i' → β = β' ∧ i = i'
  dependency_ne_inr_true : ∀ β β' i, scaled_filtration_equivariant_le K dep β i ≠ .inr (β', true)
  decode_succ_eq_inl : ∀ x : prime_place_data K dep, scaled_filtration_equivariant_le K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  vanishing_order_eq_affine : ∀ β i, i ≤ K.Q ^ 13 + 1 → hom_100 K dep (scaled_filtration_equivariant_le K dep β i) = K.relation_scale + i * K.L
  index_eq_weighted_monomial : ∀ β i j, i ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) → relation_witness_weight K dep τ (scaled_filtration_equivariant_le K dep β i, j) = weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) i j
  endpoint_eq_weighted_monomial : ∀ β j, exists_polynomial_circuit_coefficients K dep τ (exists_valuation_adapted_coordinates K dep τ (β, false), j) = weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) j
  successive_measure_bounds : ∀ (β : FilteredNilpotentGenerators dep) i, weight_vector_condition (weighted_monomial_index (n := n) (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) (i + 1)) (weighted_monomial_index (G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β) i)
  zero_one_two_injective : Function.Injective (exists_valuation_adapted_coordinates K dep τ)
  adapted_coordinate_eq : ∀ ω, (∀ α j, relation_weight_zero_on_left K dep τ ω (exists_valuation_adapted_coordinates K dep τ α, j) = exists_rational_intertwiner_of_weight_vanishing K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (exists_valuation_adapted_coordinates K dep τ) → relation_weight_zero_on_left K dep τ ω x = 0
  card : Fintype.card (FiniteRelationWitnesses K dep) ≤ K.Q ^ 15 ∧ Fintype.card (prime_place_data K dep) ≤ K.Q ^ 15 ∧ Fintype.card (NormalizedWeightCoordinates dep) ≤ K.Q ^ 15
  size : ∀ x, hom_100 K dep x ∈ K.S.sizes ∧ K.prime_parameter_2 ≤ hom_100 K dep x
  sum : ∑ x, (coordinate_local_weight K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (relation_witness_weight K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (exists_rational_intertwiner_of_weight_vanishing K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure AdaptedCoordinateCompatibility : Prop where
  coordinate_map_comp : ∀ z v, relation_shift_1 K dep τ z v ∘ exists_valuation_adapted_coordinates K dep τ = G.exists_fraction_of_adjoin_eq dep z (v ∘ exists_valuation_adapted_coordinates K dep τ)
  map_inl_1 : ∀ y v x, relation_weight_transform K dep y v (.inl x) = v (.inl x)
  lift_comp_coordinates : ∀ u y v, transform_relation_coeffs K dep τ u (relation_weight_transform K dep y v) ∘ exists_valuation_adapted_coordinates K dep τ =
    G.exists_fraction_of_adjoin_eq dep (fun l => y l * u ^ commute_or_bounded_common_multiple K τ l) (transform_relation_coeffs K dep τ u v ∘ exists_valuation_adapted_coordinates K dep τ)
  exists_integer_function : ∀ u β, ∃ f : (prime_place_data K dep → ℤ) → ℤ, ∀ v, transform_relation_coeffs K dep τ u v (exists_valuation_adapted_coordinates K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) * v (.inr (β, false))
structure PrimeFamilyEstimates : Prop where
  level_seven_fiber_relations : g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) (relation_witness_weight K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * g_of_lefschetz_and_symmetric_operators K.S (exists_polynomial_circuit_coefficients K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  derivation_estimate_le : ∀ ω, g_of_lefschetz_and_symmetric_operators K.S (exists_rational_intertwiner_of_weight_vanishing K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  restricted_weight_condition : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    g_of_lefschetz_and_symmetric_operators K.S (exists_rational_intertwiner_of_weight_vanishing K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  bounded_weight_comparison_1 : ∀ (N : ℕ) (s t : FilteredNilpotentGenerators dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    g_of_lefschetz_and_symmetric_operators K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def scaled_rounding_of_valuative_rank_one_bounds : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ScaledRoundingBounds K dep τ
def valuation_adapted_coordinate_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → AdaptedCoordinateCompatibility K dep τ
def finite_prime_family_condition_3 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → PrimeFamilyEstimates K dep τ
def prime_avoidance_and_weight_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (N : ℕ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : FiniteRelationWitnesses K dep × Fin n → ℝ≥0,
    (∀ α j, a (exists_valuation_adapted_coordinates K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (exists_valuation_adapted_coordinates K dep τ) → a x = 0) ∧
    g_of_lefschetz_and_symmetric_operators K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.affineHeight_1 (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ) (G.wt dep s t) - 2 * K.eval_append_rename_right 10 * K.lam * K.J) ≤
      ℓ * map_111 K.S (fun x => (a x : ℝ)) fun x => (exists_polynomial_circuit_coefficients K dep τ x : ℝ)
def finite_prime_family_condition_2 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → ValuativeRankOneBounds K dep τ → Nonempty (finite_matrix_family_condition K dep τ)
def prime_cardinality_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → ValuativeRankOneBounds K dep τ → ∀ (R : finite_matrix_family_condition K dep τ) (nonneg_of_nonneg_on_cuts : List (ι → ℝ≥0)) (M : ℤ), nonneg_of_nonneg_on_cuts.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ (q : Nat.Primes) (m : ℕ), Num_100 R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ nonneg_of_nonneg_on_cuts, R.matrix_family_prime_weight_condition q ω
def finite_prime_bound : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (q : Nat.Primes) (Z : FiniteRelationWitnesses K dep → augmented_index_sum) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : FilteredNilpotentGenerators dep) (i : ℕ), i + 1 ≤ commute_or_bounded_common_multiple K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) → orbit_approximation Z pt
    (fun v => Function.update v (scaled_filtration_equivariant_le K dep β (i + 1)) (v (scaled_filtration_equivariant_le K dep β (i + 1)) + u * v (scaled_filtration_equivariant_le K dep β i))) p δ) →
  orbit_approximation Z pt (transform_relation_coeffs K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def prime_family_finiteness_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ), Num_100 R q m → R.admissible_sequence_family q m ∧
  (∀ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π → dist (g • R.field_range_le_of_ratios_generate q m) (R.field_range_le_of_ratios_generate q m) ≤ m * (3 * K.eval_append_rename_right 60)) ∧
  prime_place_condition_1 K q (R.field_range_le_of_ratios_generate q m)
def finite_nilpotence_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ) (g : configuration_permutation_subgroup),
  uniform_polynomial_criterion (permute_configuration g R.Z) (cont_diff_at_complex_linear_apply (transform_relation_coeffs K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π / 4) → IntegralZeroSetBounds.IndependentTriple K.S R.I R.F g⁻¹ (10 * K.π) 1
def finite_prime_condition_11 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ), Num_100 R q m →
  IntegralZeroSetBounds.ApproximateInvariantBounds K.S R.I (fun y => -prime_local_weight_1 d q (R.field_range_le_of_ratios_generate q m) y) ((K.Q : ℝ) ^ 8 * K.lam * K.J) (K.eval_append_rename_right 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def finite_type_prime_condition_1 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ), Num_100 R q m → prime_distribution_condition_3 K q (R.field_range_le_of_ratios_generate q m) R.F
def prime_counting_hypothesis : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ), Num_100 R q m → normalized_weight_condition K q (R.field_range_le_of_ratios_generate q m) R.F (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ)
def finite_prime_family_estimate_1 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ), Num_100 R q m → number_field_prime_condition_9 K q (fun l => m * commute_or_bounded_common_multiple K τ l) (R.field_range_le_of_ratios_generate q m) R.F
def prime_family_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ), Num_100 R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.matrix_family_prime_weight_condition q ω →
  weighted_point_condition K q (R.field_range_le_of_ratios_generate q m) R.F ω (R.theta_subobject q m ω)
def prime_average_bound : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ), Num_100 R q m → ∀ (ω : ι → ℝ≥0) (z : ι → ℤ) (g : configuration_permutation_subgroup), (∀ l, ω l ≠ τ l → z l = 0) →
  uniform_polynomial_criterion (permute_configuration g R.Z) (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.theta_subobject q m ω) (R.theta_subobject q m ω) ≤ K.eval_append_rename_right 10 * K.J
def prime_density_hypothesis : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.ScaleSeparationBounds_1 → ValuativeRankOneBounds K dep τ → ∀ (R : finite_matrix_family_condition K dep τ) (q : Nat.Primes) (m : ℕ), Num_100 R q m → (∀ l, τ l * K.J ≤ (m * commute_or_bounded_common_multiple K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * commute_or_bounded_common_multiple K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → ℤ) → configuration_permutation_subgroup, mv 0 = 1 ∧
  ∀ z, embedding_exponent_bound K q (fun l => m * commute_or_bounded_common_multiple K τ l) z →
    uniform_polynomial_criterion (permute_configuration (mv z) R.Z) (cont_diff_at_complex_linear_apply (relation_shift_1 K dep τ z) R.Z) K.π ∧ uniform_polynomial_criterion (permute_configuration (mv z) R.F) (G.exists_fraction_of_adjoin_eq dep z R.F) K.π
def finite_prime_condition_2 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : BlockMatrixModel d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → ValuativeRankOneBounds K dep τ → ∀ (nonneg_of_nonneg_on_cuts : List (ι → ℝ≥0)) (M : ℤ), nonneg_of_nonneg_on_cuts.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) →
  ∃ a : PrimeTestData K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ nonneg_of_nonneg_on_cuts, (∀ l, ω l = τ l ∨ ω l = 0) → a.admissible_prime_weights ω

end w_arith.E.RationalUltrascale
