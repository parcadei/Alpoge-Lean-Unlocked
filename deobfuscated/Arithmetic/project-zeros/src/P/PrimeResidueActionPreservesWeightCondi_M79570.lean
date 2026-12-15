module

public import P.WeightedChartCondition_M85788
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.ArithmeticAction_M35644
public import P.MapPreservesBilinearForm_M69934
public import P.SmulEqLeftMulMatrix_M44585

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (prime_measure_space_2)

theorem prime_residue_action_preserves_weight_condition : configuration_action_preservation := by
  intro p _ _ W h
  refine ⟨fun x y => NormalizedMeasureAction.action_map_add _ h x y, fun n x hu hd hx => ?_⟩
  have local_derivation_defect_le := Fin_101.map_weighted_matrix_condition _ (W.ratio_multiplier_eq h Unit) n.adj_100 hx
  change Mri_100.weighted_witt_matrix_condition (h • n.up) (h • n.exi_145) (h • x) at local_derivation_defect_le
  rwa [hu, hd] at local_derivation_defect_le

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
