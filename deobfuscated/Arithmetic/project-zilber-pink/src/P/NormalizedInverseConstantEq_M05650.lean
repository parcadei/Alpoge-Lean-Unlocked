module
public import P.ArithmeticMeasureData_M68006

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GlobalMeasure_4

variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind}
  {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'} {h_arg_11765 : L ≃ₐ[ℚ] L} (has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765)

theorem normalized_inverse_constant_eq : has_normalized_inverse_data.common_quadratic_bound has_normalized_inverse_data.D.c₀ = has_normalized_inverse_data.number_field_identity.field_range_le_of_ratios_generate X := by
  have hX : has_normalized_inverse_data.D.complex_vector_action has_normalized_inverse_data.D.c₀ = X x := by
    funext o
    have h0 : has_normalized_inverse_data.D.ul has_normalized_inverse_data.D.c₀ = 0 := has_normalized_inverse_data.D.vanishes_at_base
    show translate_coordinates _ (has_normalized_inverse_data.D.integer_index_set.X o) (has_normalized_inverse_data.D.ul has_normalized_inverse_data.D.c₀ * _) = X x o
    rw [h0, zero_mul, has_normalized_inverse_data.hD.2.2.1]
    funext j
    simp [translate_coordinates, basis_coordinates_mod]
  show has_normalized_inverse_data.number_field_identity.field_range_le_of_ratios_generate (Function.update X x (has_normalized_inverse_data.D.complex_vector_action has_normalized_inverse_data.D.c₀)) = has_normalized_inverse_data.number_field_identity.field_range_le_of_ratios_generate X
  rw [hX, Function.update_eq_self]

end GlobalMeasure_4

end com_125.Field.Quantitative_1.subspace_bound_condition
