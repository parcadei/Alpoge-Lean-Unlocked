module
public import P.PairingResidueWeights_M05742
public import P.FiniteFiberMapEqModification_M81457
public import P.ExistsIntermediateFieldWithIndepGenera_M67832
public import P.AffineRelationSystem_M23717

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}

def marked_geometric_fiber.field_range_le_of_ratios_generate (p : ℕ) [Fact p.Prime] (v : marked_geometric_fiber) : OnePoint (padic_matrix_set_transform p) := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p v)

structure FixedResidueParameters (n : ℕ) (U : Set ℝ) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (v₀ : ℤ)
    (c : Fin (r + 1) → ℕ → ℝ≥0) (η : scalar_extension_condition_1 p W.M) : Prop where
  frobenius_scaling_of_admissible : η.transcendental_parameter_condition
  fix : ∀ s, bou_100 Z (η.exi_113 s)
  pos : ∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η
  neg : ∀ B : FilteredNilpotentGenerators, -sign_weight p n (eq_zero_of_forall_lie_eq_zero c U) ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) η
  norm_sq_eq_step_sum : isi_100 η ^ 2 = sign_order_distance p n (eq_zero_of_forall_lie_eq_zero c U) (eq_zero_of_forall_lie_eq_zero c U)
  con : ∀ y, coefficient_level_condition n y → sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U) →
    sign_order_distance p n (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) ≤ TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v₀)) (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v₀) η
  fib : sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero c U) → η.exi_113 (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v₀)) = theta_signed_value S n (eq_zero_of_forall_lie_eq_zero c U) Z v₀
  dg : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero c U) → η.coefficient_bound_of_algebraic_independence ≤ sign_order_measure p n (eq_zero_of_forall_lie_eq_zero c U)
  unit_interval_condition : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero c U) → ∀ x : ℝ≥0, x ≤ 1 →
    x * sign_order_distance p n (sign_order_data r n (recursive_weight_bound U)) (eq_zero_of_forall_lie_eq_zero c U) ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (x • signed_theta_value S n (sign_order_data r n (recursive_weight_bound U)) Z) η
  recursive_weight_step : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero c U) → ∀ y, coefficient_level_condition n y → denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U) → sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U) →
    sign_order_distance p n (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero y U) Z) η
  gen : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero c U) → ∀ y, coefficient_level_condition n y → denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U) → ∀ v : marked_geometric_fiber,
    matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (optional_residue_weight S n (eq_zero_of_forall_lie_eq_zero y U) Z v)) η = sign_order_pairing p n (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U)
  fiber_weight_eq : prime_sign_condition p (eq_zero_of_forall_lie_eq_zero c U) → ∀ v : marked_geometric_fiber, η.exi_113 (marked_geometric_fiber.field_range_le_of_ratios_generate p v) = optional_residue_weight S n (eq_zero_of_forall_lie_eq_zero c U) Z v
  integer_weight_condition_1 : prime_sign_condition p (eq_zero_of_forall_lie_eq_zero c U) → ∀ (v : ℤ) y, coefficient_level_condition n y → sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U) →
    sign_order_distance p n (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) ≤ TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero y U) Z v) η

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
