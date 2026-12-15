import P.MeasureBoundCondition_M96749

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace bounded_coordinate_comparison

variable (A : MaskedCoefficientBounds)

theorem step_extension (y : A.A₀.M.F) (a : ℝ) : (A.B.extend_derivation_fraction_field y).step a = A.B.ext (y.step a) := rfl

theorem weight_parity_of_derivation_extension {y : A.A₀.M.F} (hy : A.A₀.type_a_weight_parity_condition y) : A.type_a_weight_parity_condition (A.B.extend_derivation_fraction_field y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [step_extension]
    exact A.B.unit_differential_membership _ (hy.2 a)

theorem bounded_filtration_of_extension {y : A.A₀.M.F} {R : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration y R) : weighted_atlas_transform.is_bounded_integral_filtration (A.B.extend_derivation_fraction_field y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top,
    (congrArg A.B.ext h.2.2).trans (Mri_100.map_bot_eq_bot A.B.ext A.B.prime_parameter_eq)⟩

theorem extension_preserves_degree {y : A.A₀.M.F} (hy : A.A₀.type_a_weight_parity_condition y) : A.D (A.B.extend_derivation_fraction_field y) = A.d₀.D y := by
  simp only [MaskedCoefficientBounds.D, SubspaceDegree.D, MaskedCoefficientBounds.finrank_adjoin_le_card_of_galois_labels, step_extension]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a =>
      A.dg.degree_ext_eq _ (hy.2 a))

end bounded_coordinate_comparison

theorem coordinate_comparison_1 : bounded_coordinate_comparison := fun A _ _ hy h =>
  ⟨bounded_coordinate_comparison.weight_parity_of_derivation_extension A hy, bounded_coordinate_comparison.bounded_filtration_of_extension A h, (bounded_coordinate_comparison.extension_preserves_degree A hy).le⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
