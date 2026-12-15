import P.SiegelFamilyBounds_M63113
import P.ExistsUniformAdjointResidualBound_M84161
import P.DistLeOfRareResidueError_M48730

open MeasureTheory
noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition

def finite_measure_condition_15 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → residue_measure) (I : Finset prime_measure_index)
  (π : ℝ), (∀ α, DependsOn (Z α) (I : Set prime_measure_index)) → (∀ α, DependsOn (Z' α) (I : Set prime_measure_index)) →
  valuation_bound_weighted_family (integer_tuple_measure Z) (integer_tuple_measure Z') ≤ π →
  ∃ g : configuration_permutation_subgroup, Renaming g.1 I ∧ residue_family_comparison_1 (permute_configuration_1 g Z) Z' π

def residue_family_condition_1 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → residue_measure) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → valuation_bound_weighted_family (integer_tuple_measure Z) (integer_tuple_measure Z') ≤ π →
  ∃ g : configuration_permutation_subgroup, residue_family_comparison_1 (permute_configuration_1 g Z) Z' π

def measure_comparison_condition_5 : Prop := ∀ (X : residue_measure) (x π : ℝ), SiegelFamilyBounds X x π → 0 ≤ x →
  ∃ g : configuration_permutation_subgroup, thi_100 (fun ω => prime_power_lift_condition_reindex g (PrimeLocalAnalysis.sized_of_auxiliary_bounds x 0) ω ≠ X ω) ≤ π

def permuted_measure_condition : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → residue_measure)
  (z : σ → ℝ) (π π' : ℝ), modular_profile_condition Z z π → modular_profile_condition Z' z π' →
  ∃ g : configuration_permutation_subgroup, residue_family_comparison_1 (permute_configuration_1 g Z) Z' (π + π')

private theorem residue_comparison_of_permuted_bound {σ : Type} (g : configuration_permutation_subgroup) (Z Z' : σ → residue_measure) (π : ℝ)
    (h : IntegralFieldRealization.real {ω | prime_power_lift_condition_reindex g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) :
    residue_family_comparison_1 (permute_configuration_1 g Z) Z' π := by
  unfold residue_family_comparison_1 thi_100
  refine le_of_eq_of_le (congrArg IntegralFieldRealization.real (Set.ext fun ω => ?_)) h
  simp only [Set.mem_ofPred_eq, Ne, funext_iff, not_forall]
  rfl

private instance integer_tuple_probability {σ : Type} (Z : σ → residue_measure) :
    IsProbabilityMeasure (integer_tuple_measure Z) := by
  unfold integer_tuple_measure
  infer_instance

theorem finite_measure_condition_5 : finite_measure_condition_15 := by
  intro σ _ Z Z' I π int_109 hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set prime_measure_index) := fun _ _ e => funext fun α => int_109 α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set prime_measure_index) := fun _ _ e => funext fun α => hZ' α e
  have m := measurable_of_loc ⟨I, d⟩
  have m' := measurable_of_loc ⟨I, d'⟩
  obtain ⟨g, hg, hoff⟩ := PrimeLocalAnalysis.exists_residue_coupling_1 d d' (ε := π) fun A => by
    have := abs_measure_sub_le_bound (integer_tuple_measure Z) (integer_tuple_measure Z') A
    rw [integer_tuple_measure, integer_tuple_measure, map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, residue_comparison_of_permuted_bound g Z Z' π hoff⟩

theorem finite_family_measure_estimate : residue_family_condition_1 := by
  intro σ _ Z Z' π int_109 hZ' hπ
  obtain ⟨g, hg⟩ := disagreement_measure_le_weight (PrimeLocalAnalysis.Loc.wei_100 int_109) (PrimeLocalAnalysis.Loc.wei_100 hZ')
  exact ⟨g, residue_comparison_of_permuted_bound g Z Z' π (hg.trans hπ)⟩

theorem finite_set_measure_bound_2 : measure_comparison_condition_5 := by
  intro X x π hX hx
  have analytic_at_of_local_condition := scale_lift_block_sum_laws.loc_exp_real x
  obtain ⟨g, hg⟩ := disagreement_measure_le_weight analytic_at_of_local_condition hX.1
  refine ⟨g, hg.trans ?_⟩
  refine (valuation_bound_triangle _ (exists_threshold_for_log_bound x) _).trans ?_
  rw [measure_pair_bound_comm (exists_threshold_for_log_bound x)]
  linarith [scale_lift_block_sum_laws.local_realization_nonpos hx, hX.2]

theorem permuted_measure_condition_holds : permuted_measure_condition := by
  intro σ _ Z Z' z π π' int_109 hZ'
  refine finite_family_measure_estimate Z Z' (π + π') int_109.1 hZ'.1 ?_
  refine (valuation_bound_triangle _ (Measure.pi fun α => exists_threshold_for_log_bound (z α)) _).trans ?_
  rw [measure_pair_bound_comm (Measure.pi fun α => exists_threshold_for_log_bound (z α))]
  exact add_le_add int_109.2 hZ'.2

end ExplicitBounds_1
