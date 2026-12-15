module
public import P.Positivity_M36938
public import P.ConeTangentCoordinates_M52403
public import P.SliceIntersectionDimensionBound_M19729

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open w_arith.V.EffectiveForm_1 PolynomialRelations_11

structure SmoothCenterResolutionWithNormalizedGap (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (G : ℕ → ℕ) : Prop where
  growth_duality_hypotheses_of_size_bounds : GrowthDualityHypotheses G
  frobenius_lift_approximation : polynomial_specialization_condition_14 G
  sections : number_field_valuation_condition_159 G
  pow_dvd_of_mem_sup_span : V.EffectiveHeightBounds.nat_function_growth_condition_1 G
  cones : field_degree_bound_condition G M₁
  frames : degree_bound_compatible M₂ fun g n M d => G (g + n + M) * d
  separates : arithmetic_polynomial_degree_bound M₃
  harmonic : number_field_height_condition_16 M₃ G
  integral_lattice_1 : theta_matrix_log_height_comparison M₃ G

structure ModelLiftingPrinciples : Prop where
  exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws
  diagonal : theta_value_rank_two_factorization
  invertible : symmetric_span_nonsingularity
  volume : global_valuation_condition_2
  form : evaluation_condition_of_lift
  number_field_abs_val : number_field_solution_bound
  point : siegel_generator_of_lift
  chain : frobenius_derivation_aeval_formula
  minor : local_relation_bound
  exists_glued_residue_data : arithmetic_valuation_bound
  dedekind_extension_condition_holds_10 : derivative_remainder_divisibility
  filtered_piece_le_homogeneous_image : valuation_growth_bound
  projection : local_bound_of_relation_and_growth
  levelZero : bound_on_number_field_valuations
  sections : weighted_index_of_valuation_comparison
  kernel : cone_polynomial_condition_2
  pow_dvd_of_mem_sup_span : valuation_comparison_bound_2
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : local_valuation_condition_11
  step : cone_tangent_specialization_condition
  all : real_log_bound_of_vojta_and_ratio_bounds
  evaluation : prime_matrix_condition_10
  prime_matrix_property_of_derivation_data : frobenius_lift_compatibility_1
  exists_supported_symplectic_reduction : is_invertible_mod_prime
  shape : prime_bound_of_prime_matrix_condition
  change : has_prime_rank_condition
  flat : prime_hypothesis_of_matrix_property
  rank : has_full_rank_mod_prime
  polynomial_data_8 : projective_chart_coordinate_regularity
  roots : cone_indexed_coordinates
  positivity : skolem_bound_condition
  local_section_differential : positivity_polynomial_height_condition
  sized : positivity_arithmetic_degree_bound
  reduction_number_field_polynomial_condition : equivariant_radial_contraction_condition
  fderiv_eq_quadratic_integral : composite_growth_bound
  indexed_block_matrix : positivity_number_field_evaluation_condition
  complex : intermediate_field_integrality_condition_3
  points : lifted_complexity_bound
  top : uniform_matrix_bound_of_lift

def generator_index (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  let N := height_margin_inequality (max g 2) n
  M₁ (max g 2) * (M₂ (max g 2) N * M₃ (max g 2) N * M₃ (max g 2) (arithmetic_degree_bound_1 (max g 2) N))

theorem generator_index_bound_of_prime_power_window (S : ModelLiftingPrinciples) {M₁ : ℕ → ℕ} {M₂ M₃ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : Num_100 G)
    (h : StableLiftFamily G (SmoothCenterResolutionWithNormalizedGap M₁ M₂ M₃)) :
    uniform_matrix_bound (generator_index M₁ M₂ M₃) fun g n M d => jump_1^[6] G (g + n + M + d) := by
  have good : ∀ i, Num_100 (jump_1^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (S.exists_bihomogeneous_coordinates _ ih).2.2.1
  have J : ∀ i j, theta_locus_at 1 (jump_1^[i] G) (jump_1^[1 + j + i] G) := fun i j => by
    rw [Function.iterate_add_apply]; exact (S.exists_bihomogeneous_coordinates _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  have L : ∀ i j, Lift (jump_1^[i] G) (jump_1^[1 + j + i] G) := fun i j =>
    ((S.exists_bihomogeneous_coordinates _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ (J i j)).1
  have I : ∀ i, SmoothCenterResolutionWithNormalizedGap M₁ M₂ M₃ (jump_1^[i] G) := fun i =>
    h _ (by simpa using ((S.exists_bihomogeneous_coordinates _ hG).2.2.2.2.2.2.2.2.2.1 0 i).2)
  have A : ∀ i, polynomial_growth_condition_2 (jump_1^[i] G) := fun i => ⟨(I i).growth_duality_hypotheses_of_size_bounds.1, (I i).growth_duality_hypotheses_of_size_bounds.2.1, (I i).growth_duality_hypotheses_of_size_bounds.2.2.1⟩
  have zero := S.levelZero (S.filtered_piece_le_homogeneous_image (S.exists_glued_residue_data S.chain) S.dedekind_extension_condition_holds_10) _ _ (L 1 0) (I 1).growth_duality_hypotheses_of_size_bounds (I 1).sections
    (S.projection S.minor _ _ (J 0 0) (I 0).growth_duality_hypotheses_of_size_bounds)
  have point := S.point _ _ (L 2 0) (S.volume _ _ (L 0 1)) (S.number_field_abs_val _ _ (L 1 0) (S.form S.invertible _ _ (L 0 0)))
  have step := S.step _ _ (L 3 0) (I 3).growth_duality_hypotheses_of_size_bounds point (S.kernel (S.sections S.chain) _ _ (L 2 0) (I 2).growth_duality_hypotheses_of_size_bounds zero)
    (S.pow_dvd_of_mem_sup_span _ _ (L 0 2) (I 0).growth_duality_hypotheses_of_size_bounds (I 0).pow_dvd_of_mem_sup_span) (S.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ _ (L 0 2) (I 0).growth_duality_hypotheses_of_size_bounds)
  have indexed_block_matrix := S.indexed_block_matrix S.polynomial_data_8 (finite_prime_condition_of_full_rank (S.exists_supported_symplectic_reduction S.evaluation) (S.shape S.evaluation) S.change
    (S.flat S.prime_matrix_property_of_derivation_data) S.rank) S.roots _ _ (L 1 3) (A 1) (S.fderiv_eq_quadratic_integral _ _ (L 0 0) (A 0) (I 0).frobenius_lift_approximation)
  have points := S.points S.complex _ _ _ _ _ (L 1 3) (I 1).frames (I 1).integral_lattice_1
    (S.positivity _ _ _ (L 0 0) (I 0).separates (I 0).harmonic (I 0).integral_lattice_1)
  exact S.top S.diagonal S.reduction_number_field_polynomial_condition _ _ _ _ (L 5 0) (fun g n hg => Nat.mul_pos (Nat.mul_pos ((I 0).frames g hg n).1
    ((I 0).separates g n hg).1) ((I 0).separates g _ hg).1) (I 5).cones (S.local_section_differential _ _ (L 0 4)) (S.sized _ _ (L 0 4))
    indexed_block_matrix points (S.all _ _ (J 4 0) step)

end w_arith.AbelianHeights_1.GradedOperatorExpansion
