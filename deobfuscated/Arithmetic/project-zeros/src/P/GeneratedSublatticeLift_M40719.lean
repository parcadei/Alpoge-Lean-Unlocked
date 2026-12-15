module

public import P.MapPolynomialFamilyComp_M57794
public import P.BlockEquivInrInl_M26859
public import P.LiftSubspaceDouble_M56562
public import P.PermutationMatrixAction_M72056

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open Ari_102 com_125 com_125.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem siegel_geometry_generated {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.type_a_weight_parity_condition (z v)) (b : ℕ) : h.W.GeneratedSublattice (siegel_geometry_of_analytic_data h z b) :=
  GaloisInvariants_1.saturated_weighted_sublattice h.toExt _ fun p => (hf p.1).2 _

theorem generated_sublattice_lift {k : ℕ} (E : h.IntegralUnimodularLifts k) (z : Fin k → h.W.M.F) (hf : ∀ v, h.type_a_weight_parity_condition (z v)) (b : ℕ) :
    h.W.GeneratedSublattice (lift_subspace_1 h E z b) :=
  int_102.GeneratedSublattice.comap _ (int_102.GeneratedSublattice.comap _ (siegel_geometry_generated h z hf b))

theorem coordinate_derivative_double {k : ℕ} (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (u v) b) (hf : ∀ v, h.type_a_weight_parity_condition (u v)) :
    det_linear_evaluations_eq_det_mul_det h E u (2 * b) = det_linear_evaluations_eq_det_mul_det h E u b := by
  obtain ⟨h_arg_13092, hV⟩ := NumberFieldMeasure_20.middle_siegel_subspace_eq h u b hu
  obtain ⟨index_permutation, hG⟩ := NumberFieldMeasure_20.lift_subspace_double h E h₀ u b hu
  have h_mem_587 := siegel_geometry_generated h u hf b
  have witt_polynomial_component := generated_sublattice_lift h E u hf b
  unfold det_linear_evaluations_eq_det_mul_det
  rw [hV, hG, h.statistic_reindex h_arg_13092 _ (int_102.GeneratedSublattice.sum_index_submodule (int_102.GeneratedSublattice.bot _) (int_102.GeneratedSublattice.sum_index_submodule h_mem_587 (int_102.GeneratedSublattice.top _))),
    h.statistic_reindex index_permutation _ (int_102.GeneratedSublattice.sum_index_submodule (int_102.GeneratedSublattice.top _) (int_102.GeneratedSublattice.sum_index_submodule witt_polynomial_component (int_102.GeneratedSublattice.bot _))),
    h.finite_model_statistic_sum _ _ (int_102.GeneratedSublattice.bot _) (int_102.GeneratedSublattice.sum_index_submodule h_mem_587 (int_102.GeneratedSublattice.top _)), h.finite_model_statistic_sum _ _ h_mem_587 (int_102.GeneratedSublattice.top _),
    h.finite_model_statistic_sum _ _ (int_102.GeneratedSublattice.top _) (int_102.GeneratedSublattice.sum_index_submodule witt_polynomial_component (int_102.GeneratedSublattice.bot _)), h.finite_model_statistic_sum _ _ witt_polynomial_component (int_102.GeneratedSublattice.bot _)]
  simp only [h.sublattice_weight_top, h.submodule_measure_bot]
  ring

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
