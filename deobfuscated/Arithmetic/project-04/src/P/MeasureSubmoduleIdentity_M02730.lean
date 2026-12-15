import P.MemOfMemDiffDiff_M27470
import P.IntegralDerivationCoordinates_M52945

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem measure_submodule_identity : auxiliary_condition_1 := by
  intro sh map_tensor_action_1 co rem ch cm n X _ U V J hU h
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  have hme_109 : ∀ B, U.SeparatedBasisData B → V.SeparatedBasisData B := fun B ⟨r, W, hW, hB⟩ =>
    ⟨r, W, fun i => h.2.2.2.1 _ (hW i), fun x hx => hB x (domain_subset_of_unit_multiplier h hx)⟩
  refine ⟨hV, hme_109, fun φ hφ => Submodule.span_mono hme_109 hφ, fun X' _ π d hπ => ?_⟩
  obtain ⟨hπ', -, -, hm⟩ := hc X' π d hπ
  have r := ContinuousMeasureMaps_2.dense_flag_restriction_pullback sh co ch cm hU h hπ
  exact ⟨hπ', fun f hf => r.integral_of_derivation_valuation_bounds hf, hm, r.weight_integral_eq_double_sum, fun φ hφ => ⟨fun f hf => r.exists_extension_mul_of_dense_restriction sh rem hφ hf,
    fun f hf => r.integral_derivation_coordinates sh rem hφ hf, r.spanning_space_dimension_eq sh map_tensor_action_1 rem hφ, r.coordinate_space_dimension_eq sh map_tensor_action_1 rem hφ⟩⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
