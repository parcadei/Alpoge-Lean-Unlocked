module
public import P.ScalarFiberConditions_M61046
public import P.SiegelUniformizationMinor_M72757
public import P.EventuallyCofiniteOfOnePoint_M10311

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ) {ξ : local_measure_index W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem coefficient_level_lift_estimate (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hX : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) (hc : coefficient_level_condition (m + 1) c)
    {η : scalar_extension_condition_1 p W.M} (hη : ScalarFiberConditions S ι hφ (X := X) (U := U) ξ c η) (hfc : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero c U)) :
    ∀ y, coefficient_level_condition (m + 1) y → denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U) → sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U) →
      sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) ≤
        TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω)) η := by
  intro y hy hfy hgy
  obtain ⟨w, hsplit, h_le_3285, com_102⟩ :=
    PrimeMeasure_8.coefficient_lift_of_denominator_growth S ι hφ hU hUI ok hX hc hfc hy hfy hgy
  have hcst := PrimeMeasure_8.witt_lift_coefficient_estimate S ι hφ hU hUI ok hξ hX hc hη h_le_3285
  have height_bound_scaled_monomial := TranscendentalParameter.estimate_add_limit_le_translate η OnePoint.infty (indexed_signed_level_realization hφ (X := X) r).exi_145 w
  rw [hη.recursive_weight_step, ← hsplit, hcst] at height_bound_scaled_monomial
  linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11
