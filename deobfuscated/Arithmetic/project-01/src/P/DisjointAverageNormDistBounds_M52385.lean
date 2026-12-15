import P.HomogeneousEliminationData_M64548

noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def toC (A : upper_half_plane_relation g ℝ) : upper_half_plane_relation g ℂ := A.map ofReal
def exists_uniform_bound_of_small_sq_integral (𝔩 : Lie g) : Submodule ℂ (upper_half_plane_relation g ℂ) := Submodule.span ℂ ((fun A => toC (toR A)) '' (𝔩 : Set (upper_half_plane_relation g ℚ)))
def finite_type_of_open_fiber_point (τ : WittCoordinateLift g) : upper_half_plane_relation g ℝ := -(J (Fin g) ℝ * complex_of_rooted_direction_system τ)
def disjoint_average_norm_dist_bounds (τ : WittCoordinateLift g) : WittCoordinateLift g := τ.map (starRingEnd ℂ)
def co (τ₀ τ : WittCoordinateLift g) : WittCoordinateLift g := (τ - disjoint_average_norm_dist_bounds τ₀)⁻¹ - (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹
def translate_witt_lift (τ₀ s : WittCoordinateLift g) : WittCoordinateLift g := disjoint_average_norm_dist_bounds τ₀ + ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s)⁻¹
def hermitian_pairing_eq_twice_norm_sq (τ₀ s : WittCoordinateLift g) : upper_half_plane_relation g ℂ := stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) * s * derivation_to_triples (disjoint_average_norm_dist_bounds τ₀)
def siegel_transition_matrix (τ₀ s : WittCoordinateLift g) : upper_half_plane_relation g ℝ := (hermitian_pairing_eq_twice_norm_sq τ₀ s).map fun z => 2 * z.re
open scoped ComplexOrder in
def scaled_ball_mean_le_integral (τ₀ : WittCoordinateLift g) : Set (WittCoordinateLift g) := {s | s.IsSymm ∧
  ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s).PosDef}
def slice (𝔩 : Lie g) (τ₀ : WittCoordinateLift g) : Submodule ℂ (WittCoordinateLift g) := Submodule.span ℂ {s | s.IsSymm ∧ hermitian_pairing_eq_twice_norm_sq τ₀ s ∈ exists_uniform_bound_of_small_sq_integral 𝔩}
def HomogeneousMetricData (𝔩 : Lie g) (N : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) : Prop := 0 < N ∧
  ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A)) * Y).trace = 0
def RationalAndLocalMatrixData (α : upper_half_plane_relation g ℚ) (𝔩 h_arg_6425 : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ α * A * α⁻¹ ∈ h_arg_6425
def aeval_zero_of_universal_vanishing (S : Matrix (Fin g) (Fin g) ℝ) : upper_half_plane_relation g ℝ := fromBlocks 0 S 0 0

def coefficientNorm_1 : Prop := ∀ g, (∀ τ ∈ exi_130 g, complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = -1 ∧ PlaceSpecialization (complex_of_rooted_direction_system τ) ∧ (finite_type_of_open_fiber_point τ).PosDef ∧ (finite_type_of_open_fiber_point τ).det = 1 ∧
  ∀ A, is_compatible_complex_structure_1 τ A ↔ A = complex_of_rooted_direction_system τ) ∧ Set.InjOn complex_of_rooted_direction_system (exi_130 g) ∧ ContinuousOn complex_of_rooted_direction_system (exi_130 g) ∧ (exi_130 g).Nonempty
def nondegenerate_matrix_conditions : Prop := ∀ g, (∀ (γ : upper_half_plane_relation g ℤ) τ, arithmeticAction_1 γ τ = upper_half_plane_action (exists_derivation_over_algebraic_extension γ) τ) ∧
  (∀ γ : GermExpressionBound g, exists_derivation_over_algebraic_extension γ.1 ∈ symplecticGroup (Fin g) ℚ ∧ ∀ τ ∈ exi_130 g, (den γ.1 τ).det ≠ 0 ∧
    ∀ δ : GermExpressionBound g, den (δ * γ).1 τ = den δ.1 (arithmeticAction_1 γ.1 τ) * den γ.1 τ) ∧
  (∀ τ : WittCoordinateLift g, upper_half_plane_action 1 τ = τ ∧ upper_half_plane_action (-1) τ = τ) ∧
  ∀ α ∈ symplecticGroup (Fin g) ℚ, ContinuousOn (upper_half_plane_action α) (exi_130 g) ∧ ∀ τ ∈ exi_130 g, upper_half_plane_action α τ ∈ exi_130 g ∧
    complex_of_rooted_direction_system (upper_half_plane_action α τ) = toR α * complex_of_rooted_direction_system τ * (toR α)⁻¹ ∧
    ∀ β ∈ symplecticGroup (Fin g) ℚ, upper_half_plane_action (β * α) τ = upper_half_plane_action β (upper_half_plane_action α τ)
def period_coordinate_list : Prop := ∀ g, (∀ U : Submodule ℚ (upper_half_plane_relation g ℚ), Module.finrank ℝ (real_span_of_rational_matrices (U : Set (upper_half_plane_relation g ℚ))) = Module.finrank ℚ U ∧
    ∃ T : Finset (upper_half_plane_relation g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0) ∧
  (∀ (T : Set (upper_half_plane_relation g ℚ)) (Y : upper_half_plane_relation g ℝ), Y ∈ real_span_of_rational_matrices {A | ∀ B ∈ T, (B * A).trace = 0} ↔
    ∀ B ∈ T, (toR B * Y).trace = 0) ∧
  ∀ (𝔩 : Lie g), (∀ Y Z : upper_half_plane_relation g ℝ, toC Y + I • toC Z ∈ exists_uniform_bound_of_small_sq_integral 𝔩 ↔ Y ∈ derivation_residue_set 𝔩 ∧ Z ∈ derivation_residue_set 𝔩) ∧
    (∀ A, toR A ∈ derivation_residue_set 𝔩 ↔ A ∈ 𝔩) ∧ (∀ Y ∈ derivation_residue_set 𝔩, ∀ Z ∈ derivation_residue_set 𝔩, Y * Z - Z * Y ∈ derivation_residue_set 𝔩) ∧
    derivation_residue_set 𝔩 ≤ (derivation_residue_set 𝔩).topologicalClosure ∧ (derivation_residue_set 𝔩 : Set (upper_half_plane_relation g ℝ)) ⊆ closure (toR '' (𝔩 : Set (upper_half_plane_relation g ℚ)))
def exponential_coordinate_list : Prop := ∀ g, (∀ 𝒮 : Set (Lie g), derivation_residue_set (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, derivation_residue_set 𝔥) ∧
  (∃ 𝔰 : Lie g, (∀ A, A ∈ 𝔰 ↔ PlaceSpecialization A) ∧ ∀ Y, Y ∈ derivation_residue_set 𝔰 ↔ PlaceSpecialization Y) ∧
  (∀ (𝔩 : Lie g) Y, Y ∈ derivation_residue_set 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ derivation_residue_set 𝔩) ∧
  (∀ T : Set (upper_half_plane_relation g ℚ), ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
    ∀ Y, Y ∈ derivation_residue_set 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y) ∧
  ∀ τ ∈ exi_130 g, SmallRangeSequence (subobject_of_weighted_submodule τ) τ ∧ ∀ 𝔥, complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥 → subobject_of_weighted_submodule τ ≤ 𝔥
def lie_trace_nondegeneracy : Prop := ∀ g (𝔩 : Lie g) τ, lie_subspace_compatible 𝔩 τ → (∀ Y ∈ derivation_residue_set 𝔩, complex_of_rooted_direction_system τ * Y * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩) ∧
  (∀ Y ∈ derivation_residue_set 𝔩, (∀ Z ∈ derivation_residue_set 𝔩, (Y * Z).trace = 0) → Y = 0) ∧ (∃ N, subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N) ∧
  (∀ N, subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N ↔ ∃ v, HomogeneousMetricData 𝔩 N v) ∧
  (∃ A ∈ derivation_residue_set 𝔩, ∀ Y ∈ derivation_residue_set 𝔩, (complex_of_rooted_direction_system τ - A) * Y = Y * (complex_of_rooted_direction_system τ - A) ∧ ((complex_of_rooted_direction_system τ - A) * Y).trace = 0) ∧
  ∀ N v, HomogeneousMetricData 𝔩 N v → let e := cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ))
    (∀ Y, e Y ∈ derivation_residue_set 𝔩) ∧ (∀ Y ∈ derivation_residue_set 𝔩, e Y = (N : ℝ) • Y) ∧ (∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) ∧
    ∀ Y, e (complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ) = complex_of_rooted_direction_system τ * e Y - e Y * complex_of_rooted_direction_system τ
def mv_polynomial_continuity_condition : Prop := ∀ g, ∀ τ₀ ∈ exi_130 g, (∀ τ ∈ exi_130 g, co τ₀ τ ∈ scaled_ball_mean_le_integral τ₀ ∧ translate_witt_lift τ₀ (co τ₀ τ) = τ) ∧
  (∀ s ∈ scaled_ball_mean_le_integral τ₀, translate_witt_lift τ₀ s ∈ exi_130 g ∧ co τ₀ (translate_witt_lift τ₀ s) = s ∧ ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s).det ≠ 0) ∧
  co τ₀ τ₀ = 0 ∧ Convex ℝ (scaled_ball_mean_le_integral τ₀) ∧ (∃ O, IsOpen O ∧ scaled_ball_mean_le_integral τ₀ = O ∩ {s | s.IsSymm}) ∧
  ContinuousOn (co τ₀) (exi_130 g) ∧ ContinuousOn (translate_witt_lift τ₀) (scaled_ball_mean_le_integral τ₀)
def PadicLieComparison : Prop := ∀ g, ∀ τ₀ ∈ exi_130 g, (∀ s : WittCoordinateLift g, s.IsSymm → PlaceSpecialization (siegel_transition_matrix τ₀ s) ∧ siegel_transition_matrix τ₀ s ∈ dist_le_of_approximates_linear τ₀) ∧
  (∀ Y ∈ dist_le_of_approximates_linear τ₀, PlaceSpecialization Y → ∃! s : WittCoordinateLift g, s.IsSymm ∧ siegel_transition_matrix τ₀ s = Y) ∧
  (∀ s ∈ scaled_ball_mean_le_integral τ₀, complex_of_rooted_direction_system (translate_witt_lift τ₀ s) * (1 + siegel_transition_matrix τ₀ s) = (1 + siegel_transition_matrix τ₀ s) * complex_of_rooted_direction_system τ₀ ∧
    (finite_type_of_open_fiber_point τ₀ * (1 - siegel_transition_matrix τ₀ s * siegel_transition_matrix τ₀ s)).PosDef) ∧
  ∀ 𝔩 : Lie g, lie_subspace_compatible 𝔩 τ₀ → (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ siegel_transition_matrix τ₀ s ∈ derivation_residue_set 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ hermitian_pairing_eq_twice_norm_sq τ₀ s ∈ exists_uniform_bound_of_small_sq_integral 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = dyadic_quadratic_valuation_bound 𝔩 τ₀ ∧ Module.finrank ℝ ↥(derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ₀) = 2 * dyadic_quadratic_valuation_bound 𝔩 τ₀
def mv_polynomial_continuity : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Q Y : Matrix κ κ ℝ), Q.PosDef → (Q * Y).IsSymm →
  (Q * (1 - Y * Y)).PosDef → ∃ q : Polynomial ℝ,
    Y = ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) * Polynomial.aeval ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) q
def continuous_polynomial_bound : Prop := ∀ g (𝔩 : Lie g) τ₀, lie_subspace_compatible 𝔩 τ₀ → ∀ τ ∈ exi_130 g, τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ↔ co τ₀ τ ∈ slice 𝔩 τ₀
def polynomial_continuity_condition_17 : Prop := ∀ g (𝔩 : Lie g) τ₀, lie_subspace_compatible 𝔩 τ₀ → τ₀ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ∧
  (∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, lie_subspace_compatible 𝔩 τ ∧ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ∧ dyadic_quadratic_valuation_bound 𝔩 τ = dyadic_quadratic_valuation_bound 𝔩 τ₀) ∧
  (∀ τ ∈ exi_130 g, τ ∈ closure (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) → τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) ∧
  (∀ h_arg_6425, lie_subspace_compatible h_arg_6425 τ₀ → (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ⊆ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ₀ ↔ derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ₀ ≤ derivation_residue_set h_arg_6425) ∧
    (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ⊆ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ₀ → dyadic_quadratic_valuation_bound 𝔩 τ₀ ≤ dyadic_quadratic_valuation_bound h_arg_6425 τ₀ ∧ (dyadic_quadratic_valuation_bound h_arg_6425 τ₀ ≤ dyadic_quadratic_valuation_bound 𝔩 τ₀ → analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ₀))) ∧
  ∀ (O : Set (WittCoordinateLift g)) (𝒳 : Set (Set (WittCoordinateLift g))), IsOpen O → τ₀ ∈ O → 𝒳.Finite →
    (∀ X ∈ 𝒳, ∃ h_arg_6425 τ', lie_subspace_compatible h_arg_6425 τ' ∧ X = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ') → O ∩ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ⊆ ⋃₀ 𝒳 → ∃ X ∈ 𝒳, analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ⊆ X
def lie_normalizer_reduction_2 : Prop := ∀ g (𝔩 : Lie g) τ, (lie_subspace_compatible 𝔩 τ → ∃ h_arg_5483 ≤ 𝔩, ultrafilter_bounded h_arg_5483 τ ∧ analytic_sequence_of_auxiliary_hypotheses h_arg_5483 τ = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ∧ 𝔩 ≤ h_arg_5483.normalizer) ∧
  (ultrafilter_bounded 𝔩 τ → (∀ τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, ultrafilter_bounded 𝔩 τ₁) ∧
    (∀ A ∈ 𝔩, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}) ∧
    ∀ h_arg_6425 τ', lie_subspace_compatible h_arg_6425 τ' → analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ⊆ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' → 𝔩 ≤ h_arg_6425)
def small_range_lie_subspace_laws : Prop := ∀ g (τ : WittCoordinateLift g), (∀ 𝔥 : Lie g, τ ∈ exists_uniform_specialization_bounds 𝔥 → ∃ h_arg_9587, SmallRangeSequence h_arg_9587 τ ∧ exists_uniform_specialization_bounds h_arg_9587 = exists_uniform_specialization_bounds 𝔥) ∧
  (∀ 𝔥 : Lie g, SmallRangeSequence 𝔥 τ → lie_subspace_compatible 𝔥 τ ∧ exists_uniform_specialization_bounds 𝔥 = analytic_sequence_of_auxiliary_hypotheses 𝔥 τ ∧ (∀ τ', τ' ∈ exists_uniform_specialization_bounds 𝔥 ↔ lie_subspace_compatible 𝔥 τ') ∧
    (∀ τ', τ' ∈ exists_uniform_specialization_bounds 𝔥 ↔ SmallRangeSequence 𝔥 τ') ∧ sd τ ≤ dyadic_quadratic_valuation_bound 𝔥 τ ∧ (dyadic_quadratic_valuation_bound 𝔥 τ ≤ sd τ → slice 𝔥 τ = slice (subobject_of_weighted_submodule τ) τ)) ∧
  (∀ 𝔩 : Lie g, lie_subspace_compatible 𝔩 τ → ∃ 𝔥, SmallRangeSequence 𝔥 τ ∧ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ ⊆ exists_uniform_specialization_bounds 𝔥 ∧ subobject_of_weighted_submodule τ ≤ 𝔥 ∧
    dyadic_quadratic_valuation_bound 𝔥 τ + Module.finrank ℂ ↥(slice 𝔩 τ ⊓ slice (subobject_of_weighted_submodule τ) τ) = sd τ + dyadic_quadratic_valuation_bound 𝔩 τ) ∧
  (τ ∈ exi_130 g → lie_subspace_compatible ⊥ τ ∧ analytic_sequence_of_auxiliary_hypotheses ⊥ τ = {τ} ∧ ∃ 𝔰, SmallRangeSequence 𝔰 τ ∧ exists_uniform_specialization_bounds 𝔰 = exi_130 g ∧ dyadic_quadratic_valuation_bound 𝔰 τ = g * (g + 1) / 2)
def continuous_polynomial_condition_36 : Prop := ∀ g, ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ 𝔩, ∃ h_arg_6425, RationalAndLocalMatrixData α 𝔩 h_arg_6425) ∧
  (∀ τ ∈ exi_130 g, RationalAndLocalMatrixData α (subobject_of_weighted_submodule τ) (subobject_of_weighted_submodule (upper_half_plane_action α τ)) ∧ sd (upper_half_plane_action α τ) = sd τ ∧ (complex_matrix_function_condition τ → complex_matrix_function_condition (upper_half_plane_action α τ))) ∧
  ∀ 𝔩 h_arg_6425, RationalAndLocalMatrixData α 𝔩 h_arg_6425 → Module.finrank ℚ h_arg_6425 = Module.finrank ℚ 𝔩 ∧
    (∀ γ : GermExpressionBound g, α = exists_derivation_over_algebraic_extension γ.1 → ∀ N, subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N → subalgebra_compatibility (h_arg_6425 : Set (upper_half_plane_relation g ℚ)) N) ∧
    ∀ τ ∈ exi_130 g, (lie_subspace_compatible 𝔩 τ → lie_subspace_compatible h_arg_6425 (upper_half_plane_action α τ)) ∧ (ultrafilter_bounded 𝔩 τ → ultrafilter_bounded h_arg_6425 (upper_half_plane_action α τ)) ∧
      (SmallRangeSequence 𝔩 τ → SmallRangeSequence h_arg_6425 (upper_half_plane_action α τ)) ∧ upper_half_plane_action α '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 (upper_half_plane_action α τ) ∧ dyadic_quadratic_valuation_bound h_arg_6425 (upper_half_plane_action α τ) = dyadic_quadratic_valuation_bound 𝔩 τ
def average_norm_continuous_polynomial_condition : Prop := ∀ g (𝔩 : Lie g) N v τ₀, lie_subspace_compatible 𝔩 τ₀ → HomogeneousMetricData 𝔩 N v → ∀ τ ∈ exi_130 g,
  (weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) τ ↔ lie_subspace_compatible 𝔩 τ)
def siegel_locus_condition : Prop := ∀ g (𝔩 : Lie g) τ (S : Matrix (Fin g) (Fin g) ℝ), lie_subspace_compatible 𝔩 τ → aeval_zero_of_universal_vanishing S ∈ derivation_residue_set 𝔩 →
  ∀ z : ℂ, τ + z • S.map ofReal ∈ exi_130 g → τ + z • S.map ofReal ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ
def polynomial_continuity_condition_4 : Prop := ∀ g (𝔥 : Lie g) τ, SmallRangeSequence 𝔥 τ → τ ∈ closure {x ∈ exists_uniform_specialization_bounds 𝔥 | complex_matrix_function_condition x}
def continuous_polynomial_condition_17 : Prop := ∀ g, {τ : WittCoordinateLift g | complex_matrix_function_condition τ}.Countable ∧ ∀ τ : WittCoordinateLift g, complex_matrix_function_condition τ → sd τ = 0

end SiegelGeometry
