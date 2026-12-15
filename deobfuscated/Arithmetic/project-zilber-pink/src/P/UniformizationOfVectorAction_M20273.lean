module
public import P.ArithmeticMeasureData_M68006
public import P.SiegelUniformizationApply_M10850
public import P.UniformCompInjective_M74792
public import P.DifferentialCoverTransform_M59972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.ArithmeticIntegration

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition
  com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind}
  {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'} {h_arg_11765 : L ≃ₐ[ℚ] L} (has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765)

theorem complex_action_update (v : has_normalized_inverse_data.C) : ∃ g : residue_coordinate_space, ∀ γ, prime_power_lift_condition_reindex g (X γ) = Function.update X x (has_normalized_inverse_data.D.complex_vector_action v) γ := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := has_normalized_inverse_data.hD
  obtain ⟨g, hg1, hg2⟩ := ArithmeticIntegration_2.exists_uniform_pair_shift w X I.eventually_norm_sub_fderiv_le_second_variable I.hxy (has_normalized_inverse_data.D.ul v)
  refine ⟨g, fun γ => ?_⟩
  rcases eq_or_ne γ x with rfl | hγ
  · rw [Function.update_self, hg1]
    (simp only [ResidueMeasureParameters.complex_vector_action, ResidueMeasureParameters.Y, hXD, hUy]) <;> rfl
  · rw [Function.update_of_ne hγ, hg2 γ hγ]

theorem uniformization_of_vector_action (v : has_normalized_inverse_data.C) : siegel_uniformization_1 (has_normalized_inverse_data.D.complex_vector_action v) := by
  obtain ⟨g, hg⟩ := complex_action_update has_normalized_inverse_data v
  have h := siegel_uniformization_1.prime_power_lift_condition_reindex (ArithmeticIntegration_2.siegel_uniformization_apply w X I.eventually_norm_sub_fderiv_le_second_variable x) g
  rwa [hg, Function.update_self] at h

theorem conjugate_complex_action (v : has_normalized_inverse_data.C) : Loc (w.conjugate_integer_family 1 (has_normalized_inverse_data.D.complex_vector_action v)) := (uniformization_of_vector_action has_normalized_inverse_data v).1.comp (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1))

theorem orbit_range_eq_smul (v : has_normalized_inverse_data.C) : ∃ g : residue_coordinate_space, has_normalized_inverse_data.exists_real_separating_element v = g • Λ.field_range_le_of_ratios_generate X ∧ has_normalized_inverse_data.common_quadratic_bound v = g • has_normalized_inverse_data.number_field_identity.field_range_le_of_ratios_generate X := by
  obtain ⟨g, hg⟩ := complex_action_update has_normalized_inverse_data v
  exact ⟨g, (AdelicIntegration_4.invariant_siegel_family_comparison_2 Λ X _ (ArithmeticIntegration_2.siegel_uniformization_apply w X I.eventually_norm_sub_fderiv_le_second_variable) g hg).symm,
    (AdelicIntegration_4.invariant_siegel_family_comparison_2 has_normalized_inverse_data.number_field_identity X _ (ArithmeticIntegration_2.siegel_uniformization_apply w X I.eventually_norm_sub_fderiv_le_second_variable) g hg).symm⟩

theorem complex_action_center : has_normalized_inverse_data.D.complex_vector_action has_normalized_inverse_data.D.c₀ = X x := by
  obtain ⟨-, -, hXD, -⟩ := has_normalized_inverse_data.hD
  funext o
  simp [ResidueMeasureParameters.complex_vector_action, has_normalized_inverse_data.D.vanishes_at_base, hXD, translate_coordinates, com_125.Field.basis_coordinates_mod_zero]

theorem separating_element_range : has_normalized_inverse_data.exists_real_separating_element has_normalized_inverse_data.D.c₀ = Λ.field_range_le_of_ratios_generate X := by
  unfold ArithmeticMeasureData.exists_real_separating_element
  rw [complex_action_center, Function.update_eq_self]

theorem identity_field_range : has_normalized_inverse_data.common_quadratic_bound has_normalized_inverse_data.D.c₀ = has_normalized_inverse_data.number_field_identity.field_range_le_of_ratios_generate X := by
  unfold ArithmeticMeasureData.common_quadratic_bound
  rw [complex_action_center, Function.update_eq_self]

theorem injective_update_position (hpos : Function.Injective pos) (hy : y ∉ Set.range pos) :
    Function.Injective (Function.update pos α₀ y) := by
  intro a b hab
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    exact absurd ⟨b, hab.symm⟩ hy
  · rw [hb, Function.update_of_ne ha, Function.update_self] at hab
    exact absurd ⟨a, hab⟩ hy
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hpos hab

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.ArithmeticIntegration
