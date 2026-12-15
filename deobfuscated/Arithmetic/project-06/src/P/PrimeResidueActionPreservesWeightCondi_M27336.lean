import P.WeightedChartCondition_M98472

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (prime_measure_space_2)

theorem prime_residue_action_preserves_weight_condition : configuration_action_preservation := by
  intro p _ _ W h
  refine ⟨fun x y => NormalizedMeasureAction.action_map_add _ h x y, fun n x hu hd hx => ?_⟩
  have local_derivation_defect_le := Fin_101.map_weighted_matrix_condition _ (W.ratio_multiplier_eq h Unit) n.adj_100 hx
  change Mri_100.weighted_witt_matrix_condition (h • n.up) (h • n.exi_145) (h • x) at local_derivation_defect_le
  rwa [hu, hd] at local_derivation_defect_le

end w_arith.AllDegreesForm_1.ExactFibreBounds.discriminant_error_bound
