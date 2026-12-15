module
public import P.WeightedNormMulLe_M87218

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

def polynomial_transfer_condition_2 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (i : F.Open) (E : Fin g → F.rank_condition_eq) (h : R), h ≠ 0 → F.den i * F.minor E ∣ h →
      ∃ π : CompatibleCoordinateModel F (localization_relation_of_weighted_sum_eq_zero K h), π.base = E

def polynomial_family_condition_2 : Prop :=
  polynomial_bound_substitution_condition → polynomial_bound_condition_3 → admissible_coordinates_base_change → evaluation_ideal_and_point_localization → dual_frame_extension_condition →
    rank_le_of_finrank_eq_base_change → scaled_coordinate_derivations_localization → multivariate_relation_condition_3 → polynomial_transfer_condition_2

def polynomial_point_of_reduction_compatibility : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (k : Type) [Field k] (ρ : F.ResidueFieldSpecialization k) (i : F.Open) (h : R) (L : Type) [Field L]
    [Algebra ρ.Red L] [IsFractionRing ρ.Red L] [Algebra (localization_relation_of_weighted_sum_eq_zero K h) L], h ≠ 0 → F.den i ∣ h →
    (∀ r, algebraMap (localization_relation_of_weighted_sum_eq_zero K h) L (algebraMap R _ r) = algebraMap ρ.Red L (ρ.red r)) →
      chart_ratios_regular_after_base_change (localization_relation_of_weighted_sum_eq_zero K h) L F.coord

def polynomial_degree_condition_70 : Prop := polynomial_bound_substitution_condition → polynomial_bound_condition_3 → polynomial_point_of_reduction_compatibility

def chart_den_pow_mem_span_minors : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (i : F.Open), ∃ m : ℕ, F.den i ^ m ∈ Ideal.span (Set.range F.minor)

def matrix_polynomial_condition_6 : Prop := polynomial_bound_substitution_condition → chart_den_pow_mem_span_minors

def polynomial_degree_growth : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (k : Type) [Field k] (ρ : F.ResidueFieldSpecialization k) (L : Type) [Field L] [Algebra ρ.Red L]
    [IsFractionRing ρ.Red L] (z : L), (∀ i E, ρ.red (F.minor E) ≠ 0 → ∃ (n : ℕ) (w : ρ.Red),
      algebraMap ρ.Red L (ρ.red (F.den i * F.minor E)) ^ n * z = algebraMap ρ.Red L w) →
      ∃ w, algebraMap ρ.Red L w = z

def polynomial_coefficient_condition_6 : Prop := chart_den_pow_mem_span_minors → polynomial_degree_growth

def large_parameter_data_of_filtration : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : CompatibleCoordinateModel F B), filtration_condition F B T → ∃ 𝒟 : approximate_root_translation_type F B T, π.LargeParameterHypotheses 𝒟

def polynomial_relation_condition_104 : Prop :=
  polynomial_method_condition_2 → nested_polynomial_condition_1 → coefficient_degree_condition_1 → polynomial_degree_condition_17 → large_parameter_data_of_filtration

def admissible_index_measure_of_large_parameters : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : CompatibleCoordinateModel F B) (𝒟 : approximate_root_translation_type F B T), filtration_condition F B T → π.LargeParameterHypotheses 𝒟 →
      ∃ μ : polynomial_index_translation_test_family 𝒟, π.admissible_index_measure μ

def adjoint_spectral_condition_of_filtration : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : CompatibleCoordinateModel F B) (𝒟 : approximate_root_translation_type F B T) (μ : polynomial_index_translation_test_family 𝒟), filtration_condition F B T →
    π.LargeParameterHypotheses 𝒟 → π.admissible_index_measure μ → μ.MatrixSplittingConditions

def polynomial_independence_condition_2 : Prop := minor_update_and_determinant_identities → adjoint_spectral_condition_of_filtration

def polynomial_fiber_condition_2 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : CompatibleCoordinateModel F B) (𝒟 : approximate_root_translation_type F B T) (μ : polynomial_index_translation_test_family 𝒟),
    π.LargeParameterHypotheses 𝒟 → π.admissible_index_measure μ → ∀ (s : local_sq_error_cutoff_estimate B F.coord F.order)
      (z : 𝒟.exists_polynomial_of_independent_ratios F.order), (z : T ⊗[B] witt_transform_of_linear_independent B F.coord) =
        (1 : T) ⊗ₜ[B] coordinate_estimate_map B F.coord F.origin F.order s → ∀ E j l,
      μ.form (E, j, l) (𝒟.translation_linear_map z) = algebraMap B T (π.form l
        ⟨_, π.polynomial_eq_1.mem_error_cutoff_succ F.selected_coordinate_ne_zero_of_minor_ne_zero E j F.origin s.2⟩)

def polynomial_specialization_condition_31 : Prop := minor_update_and_determinant_identities → polynomial_fiber_condition_2

def root_translation_of_admissible_measure : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : CompatibleCoordinateModel F B) (𝒟 : approximate_root_translation_type F B T) (μ : polynomial_index_translation_test_family 𝒟), filtration_condition F B T →
    π.LargeParameterHypotheses 𝒟 → π.admissible_index_measure μ → μ.root_translation_condition F.rank

def polynomial_vanishing_condition_15 : Prop := polynomial_fiber_condition_2 → root_translation_of_admissible_measure

def exists_independent_specialized_translates : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : CompatibleCoordinateModel F B) (𝒟 : approximate_root_translation_type F B T) (μ : polynomial_index_translation_test_family 𝒟), filtration_condition F B T →
    π.LargeParameterHypotheses 𝒟 → π.admissible_index_measure μ → ∀ (A : Type) [Field A] (x : T →+* A),
      (F.reduction_of_canonical_height_hypotheses : A) ≠ 0 → (∃ e : 𝒟.exists_chart_for_parameter_fiber 𝒟.origin →+* A, ∀ w, e (algebraMap _ _ w) = x w) ∧
        ∃ β : Fin F.rank → Fin F.order → F.index_type,
          LinearIndependent A fun b => μ.specialization_at_marked_point x (𝒟.translation_linear_map (μ.func (β b)))

def polynomial_generation_condition_2 : Prop := polynomial_fiber_condition_2 → polynomial_chart_coordinate_space → exists_independent_specialized_translates

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
