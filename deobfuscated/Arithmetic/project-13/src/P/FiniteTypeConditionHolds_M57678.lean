import P.ResidueMeasureCondition_M94441
import P.FiniteMeasureSpec_M51753
import P.DistLeOfRareResidueError_M48730

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RelationTerm
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E

private theorem permuted_configuration_ne_iff {σ : Type} (g : configuration_permutation_subgroup) (Z Z' : σ → augmented_index_sum) (ω : characteristic_locus) :
    (prime_power_lift_condition_reindex g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, permute_configuration g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl

private theorem configuration_condition_of_permuted_agreement {σ : Type} [Fintype σ] (g : configuration_permutation_subgroup) (Z Z' : σ → augmented_index_sum) (π : ℝ)
    (h : IntegralFieldRealization.real {ω | prime_power_lift_condition_reindex g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : uniform_polynomial_criterion (permute_configuration g Z) Z' π := by
  unfold uniform_polynomial_criterion thi_100
  have e : {ω | ∃ α, permute_configuration g Z α ω ≠ Z' α ω} = {ω | prime_power_lift_condition_reindex g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (permuted_configuration_ne_iff g Z Z' ω).symm
  rw [e]
  exact h

theorem finite_index_condition_holds : residue_mass_condition_2 := by
  intro σ _ Z Z' I π int_109 hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set prime_measure_index) := fun ω ω' e => funext fun α => int_109 α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set prime_measure_index) := fun ω ω' e => funext fun α => hZ' α e
  have m := measurable_of_loc (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := measurable_of_loc (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (exists_computable_theta_level Z) := is_probability_measure_map_1 m
  haveI : IsProbabilityMeasure (exists_computable_theta_level Z') := is_probability_measure_map_1 m'
  obtain ⟨g, hg, hoff⟩ := PrimeLocalAnalysis.exists_residue_coupling_1 d d' (ε := π) fun A => by
    have := abs_measure_sub_le_bound (exists_computable_theta_level Z) (exists_computable_theta_level Z') A
    unfold exists_computable_theta_level at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, configuration_condition_of_permuted_agreement g Z Z' π hoff⟩

theorem residue_filtration_condition_holds : residue_filtration_condition := by
  intro σ _ Z Z' π int_109 hZ' hπ
  obtain ⟨g, hg⟩ := disagreement_measure_le_weight (PrimeLocalAnalysis.Loc.wei_100 int_109) (PrimeLocalAnalysis.Loc.wei_100 hZ')
  exact ⟨g, configuration_condition_of_permuted_agreement g Z Z' π (hg.trans hπ)⟩

theorem finite_type_condition_holds : residue_measure_approximation_1 := by
  intro σ _ Z Z' z π π' int_109 hZ'
  have m := measurable_of_loc (PrimeLocalAnalysis.Loc.wei_100 int_109.1)
  have m' := measurable_of_loc (PrimeLocalAnalysis.Loc.wei_100 hZ'.1)
  haveI : IsProbabilityMeasure (exists_computable_theta_level Z) := is_probability_measure_map_1 m
  haveI : IsProbabilityMeasure (exists_computable_theta_level Z') := is_probability_measure_map_1 m'
  have ht : valuation_bound_weighted_family (exists_computable_theta_level Z) (exists_computable_theta_level Z') ≤ π + π' := by
    refine (valuation_bound_triangle (exists_computable_theta_level Z) (Measure.pi fun α => exists_threshold_for_log_bound (z α)) (exists_computable_theta_level Z')).trans ?_
    rw [measure_pair_bound_comm (Measure.pi fun α => exists_threshold_for_log_bound (z α)) (exists_computable_theta_level Z')]
    exact add_le_add int_109.2 hZ'.2
  exact residue_filtration_condition_holds Z Z' (π + π') int_109.1 hZ'.1 ht

theorem residue_measure_condition_holds : residue_action_condition_3 := by
  intro X x π hX hx
  have analytic_at_of_local_condition := scale_lift_block_sum_laws.loc_exp_real x
  have m0 := measurable_of_loc analytic_at_of_local_condition
  have mem_span_variables_of_constant_coeff_zero := measurable_of_loc hX.1
  haveI : IsProbabilityMeasure (IntegralFieldRealization.map (PrimeLocalAnalysis.sized_of_auxiliary_bounds x 0)) :=
      is_probability_measure_map_1 m0
  haveI : IsProbabilityMeasure (IntegralFieldRealization.map X) := is_probability_measure_map_1 mem_span_variables_of_constant_coeff_zero
  obtain ⟨g, hg⟩ := disagreement_measure_le_weight analytic_at_of_local_condition hX.1
  refine ⟨g, ?_⟩
  have ht : valuation_bound_weighted_family (IntegralFieldRealization.map (PrimeLocalAnalysis.sized_of_auxiliary_bounds x 0)) (IntegralFieldRealization.map X) ≤ π := by
    refine (valuation_bound_triangle _ (exists_threshold_for_log_bound x) _).trans ?_
    rw [measure_pair_bound_comm (exists_threshold_for_log_bound x) (IntegralFieldRealization.map X)]
    linarith [scale_lift_block_sum_laws.local_realization_nonpos hx, hX.2]
  exact hg.trans ht

end w_arith.E.RelationTerm
