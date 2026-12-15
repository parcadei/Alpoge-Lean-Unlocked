module

public import P.NonnegOfInvariantApproximation_M69628
import P.DifferentialHeightData_M19465

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation dep)
theorem chart_value_bounds (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.Pol_101 S.P ≤ S.weighted_threshold_event z T θ ∧ S.weighted_threshold_event z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.polynomial_atlas_le⟩
theorem weighted_measure_bounds (ω : ι → ℝ≥0) (γ : ℝ) : S.X.Pol_101 S.P ≤ S.weighted_threshold_subspace ω γ ∧ S.weighted_threshold_subspace ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.polynomial_atlas_le⟩
theorem integral_ratio_gradient_estimate {t C₀} (h : S.GeneralPosition_1 t C₀) (φ : PolynomialElimination_2.Pol_101 (preserves_product_and_polynomial S.p) dep) {Z : S.Ω.Sub Unit} (int_109 : S.X.Pol_101 S.P ≤ Z)
    (hφ : (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.one_le_valuation_of_integral_ratios t).homogeneous_gradient_estimate (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.exists_compact_nonvanishing_control_1 t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have sta_101 : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.eq_of_ad_eq_on_basis]
    exact S.h.bas.sum_equivFun _
  have nonproportional_of_distinct_unit_residues : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ PolynomialMeasure_5.lie_comparison_of_sequence_inclusion S t (S.m.lift (S.X.Pol_101 S.P)) := by
    refine PolynomialMeasure_5.unit_weight_filtration_le_lie h ((S.h.dist.ker _ S.dimension_le_prime).le ?_)
    rw [LinearMap.mem_ker, map_sub, sta_101, sub_self]
  have h_mem_2207 : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ PolynomialMeasure_5.lie_comparison_of_sequence_inclusion S t (S.m.lift Z) := le_trans nonproportional_of_distinct_unit_residues (S.m.mono int_109)
  exact PolynomialMeasure_5.homogeneous_gradient_le (((PolynomialMeasure_5.lie_comparison_of_sequence_inclusion S t (S.m.lift Z)).sub_mem_iff_right hφ).1 h_mem_2207)
private theorem weighted_subobject_of_general_position {t C₀} (h : S.GeneralPosition_1 t C₀) {U : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.Pol_101 (preserves_product_and_polynomial S.p) dep)}
    {Z : S.Ω.Sub Unit} (int_109 : S.X.Pol_101 S.P ≤ Z) (hU : U ≤ PolynomialMeasure_5.lie_comparison_of_sequence_inclusion S t (S.m.lift Z)) :
    S.subobject_of_weighted_submodule t (U.map (S.h.π S.P.N)) ≤ S.exists_compact_nonvanishing_control_1 t Z := by
  refine exists_multiplier_of_le_of_subset.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.integral_ratio_gradient_estimate h φ int_109 (hU hφ)
theorem compact_control_bound {t C₀} (h : S.GeneralPosition_1 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.subobject_of_weighted_submodule t (S.weighted_elimination_submodule z T (θ - 3 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)) ≤ S.exists_compact_nonvanishing_control_1 t (S.weighted_threshold_event z T θ) := by
  rw [weighted_elimination_submodule, ← S.h.dist.finite_set_estimate_10 _ S.dimension_le_prime]
  exact S.weighted_subobject_of_general_position h (S.chart_value_bounds z T θ).1 (PolynomialMeasure_5.map_mul_left_relation_le h z T θ)
theorem weighted_compact_control_bound {t C₀} (h : S.GeneralPosition_1 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.subobject_of_weighted_submodule t (S.weighted_height_submodule ω γ) ≤ S.exists_compact_nonvanishing_control_1 t (S.weighted_threshold_subspace ω γ) := by
  rw [weighted_height_submodule, ← S.h.dist.nonproportional_of_distinct_unit_residues _ S.dimension_le_prime _ fun l => (ω l).coe_nonneg]
  exact S.weighted_subobject_of_general_position h (S.weighted_measure_bounds ω γ).1 (PolynomialMeasure_5.weight_filtration_le_lie h ω γ)
theorem exists_bounded_relation_multiplier (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : eta_100 (S.weighted_threshold_event z T θ) - eta_100 (S.X.Pol_101 S.P) ≤ (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real
    (S.P.arithmetic_families_of_functions (EquivariantDomainMap (fun β => exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β) (θ + Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) S.P.N)) :=
  PolynomialMeasure_5.equivariant_family_estimate S.X S.P (by linarith [S.eight_le_delta]) _ _ θ
theorem exists_weighted_ratio_multiplier (ω : ι → ℝ≥0) (γ : ℝ) : eta_100 (S.weighted_threshold_subspace ω γ) - eta_100 (S.X.Pol_101 S.P) ≤
    S.X.analytic_at_of_local_condition S.P - (admissible_polynomial_family_estimate (transform_germ_unique dep) S.κ).real (S.P.arithmetic_families_of_functions (EquivariantDomainMap (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  PolynomialMeasure_5.intersection_measure_difference_bound S.X S.P _ γ
end LocalMatrixApproximation
theorem uniformization_general_position (dep : ι → ℕ) (C₀ : ℝ) : AbelianUniformization dep fun S C => ∀ t, S.GeneralPosition_1 t C₀ → ∀ z T θ, (exists_field_extension_of_integral dep T).Nonempty →
    Con_101.is_term_conditional_prod (S.exists_compact_nonvanishing_control_1 t (S.weighted_threshold_event z T θ)) (S.subobject_of_weighted_submodule t (S.weighted_elimination_submodule z T θ)) ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, exists_compact_nonvanishing_control_1⟩ := analytic_chart_error_bound dep C₀
  obtain ⟨C₂, hC₂, linear_functional_bound_of_thresholds⟩ := PolynomialMeasure_5.exists_local_approximation_bound dep
  obtain ⟨C₃, h_loc_13037, count⟩ := PolynomialMeasure_5.relation_card_bound dep C₀
  refine ⟨C₁ + 20 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := PolynomialMeasure_5.differential_height_eliminant hT
  have wide : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * 1 ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ with h_loc_10794
  have below := S.compact_control_bound h z T θ
  have h_le_5795 := PolynomialMeasure_5.weighted_subobject_mono S t (PolynomialMeasure_5.weighted_elimination_submodule_mono S z T (show θ' ≤ θ by linarith))
  have exi_200 := Con_101.symm_rel_triangle (S.exists_compact_nonvanishing_control_1 t (S.weighted_threshold_event z T θ)) (S.subobject_of_weighted_submodule t (S.weighted_elimination_submodule z T θ')) (S.subobject_of_weighted_submodule t (S.weighted_elimination_submodule z T θ))
  rw [Con_101.controlled_product_with_indicator_comm _ (S.subobject_of_weighted_submodule t (S.weighted_elimination_submodule z T θ')), Con_101.relative_value_eq_sub_of_le below, Con_101.relative_value_eq_sub_of_le h_le_5795] at exi_200
  simp only [val_eq_ratio_multiplier, PolynomialMeasure_5.valuation_multiplier_product, PolynomialMeasure_5.finrank_weighted_elimination_submodule] at exi_200
  have len := (abs_le.1 (exists_compact_nonvanishing_control_1 S hε t h _ (S.chart_value_bounds z T θ).1 (S.chart_value_bounds z T θ).2)).2
  have thr_101 := S.exists_bounded_relation_multiplier z T θ
  have flat := (abs_le.1 (PolynomialMeasure_5.measure_error_le S (fun β => exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β) (θ + Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ))).2
  have cut := (PolynomialMeasure_5.linear_forms_mono S _ (c := θ + Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (linear_functional_bound_of_thresholds S _ θ' hτ)
  have low := PolynomialMeasure_5.linear_forms_le_of_general_position h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
theorem uniformization_weighted_general_position (dep : ι → ℕ) (C₀ : ℝ) : AbelianUniformization dep fun S C => ∀ t, S.GeneralPosition_1 t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : PolynomialElimination_2.RelationTerm dep, 1 / 2 ≤ ω β.1.1) →
    Con_101.is_term_conditional_prod (S.exists_compact_nonvanishing_control_1 t (S.weighted_threshold_subspace ω γ)) (S.subobject_of_weighted_submodule t (S.weighted_height_submodule ω γ)) ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, exists_compact_nonvanishing_control_1⟩ := analytic_chart_error_bound dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := lie_word_functional_of_graph_condition dep C₀
  obtain ⟨C₃, h_loc_13037, count⟩ := PolynomialMeasure_5.relation_card_bound dep C₀
  refine ⟨C₁ + 20 * Fintype.card (PolynomialElimination_2.RelationTerm dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω mat_110 => ?_⟩
  have hτ : PolynomialMeasure_5.DifferentialHeightData fun β : PolynomialElimination_2.RelationTerm dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mat_110.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * 1 ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mat_110.choose⟩)
  rw [Con_101.controlled_product_with_indicator_comm, Con_101.relative_value_eq_sub_of_le (S.weighted_compact_control_bound h ω γ), val_eq_ratio_multiplier, val_eq_ratio_multiplier, PolynomialMeasure_5.valuation_multiplier_product]
  have len := (abs_le.1 (exists_compact_nonvanishing_control_1 S (hε.trans (min_le_left _ _)) t h _ (S.weighted_measure_bounds ω γ).1 (S.weighted_measure_bounds ω γ).2)).2
  have thr_101 := S.exists_weighted_ratio_multiplier ω γ
  have flat := (abs_le.1 (PolynomialMeasure_5.measure_error_le S (fun β => ω β.1.1) (γ - 1))).1
  have exists_int_of_linear_tests := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (PolynomialMeasure_5.card_le_sum_embedding_bounds S ω γ) (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (S.one_le_valuation_of_integral_ratios t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [val_eq_ratio_multiplier] at dim
  linarith

end Ari_102.Pri_101.prime_power_bound_condition
