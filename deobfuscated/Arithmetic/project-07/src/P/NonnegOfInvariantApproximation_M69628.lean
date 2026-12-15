module

public import P.OneLeValuationOfIntegralRatios_M06566
import P.TransformSubmoduleEq_M30928

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace LocalMatrixApproximation
variable (S : LocalMatrixApproximation dep) (t : PolynomialElimination_2.RelationTerm dep → ℕ)
theorem compact_control_inf (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.Pol_101 S.P ≤ Z') :
    S.exists_compact_nonvanishing_control_1 t (Z ⊓ Z') = S.exists_compact_nonvanishing_control_1 t Z ⊓ S.exists_compact_nonvanishing_control_1 t Z' := by
  rw [exists_compact_nonvanishing_control_1, S.m.lift_inf Z Z' (S.matrix_submodule_le_atlas.trans h), (PolynomialCoefficientMeasures.matrix_image_galois_connection S.relation_witness_row).u_inf, inf_inf_distrib_left]
  rfl
theorem card_relation_witnesses : (Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) : ℝ) =
    (homogeneous_system_of_integral_extension (fun β : PolynomialElimination_2.RelationTerm dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => PolynomialCoefficientMeasures.mem_homogeneous_system_iff.symm))

private theorem GeneralPosition_1.nonneg_of_invariant_approximation {S : LocalMatrixApproximation dep} {t : PolynomialElimination_2.RelationTerm dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition_1 t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

private theorem lift_value_bounds {Z : S.Ω.Sub Unit} (h : S.X.Pol_101 S.P ≤ Z) :
    eta_100 (Z ⊓ S.X.M S.P) - eta_100 (S.X.matrix_submodule S.P) ≤ eta_100 (S.m.lift Z) ∧
      eta_100 (S.m.lift Z) ≤ eta_100 (Z ⊓ S.X.M S.P) - eta_100 (S.X.matrix_submodule S.P) + 2 * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  have lower := S.m.value_le_lift Z
  have upper := S.m.multiplier_le_cubic Z
  rw [inf_eq_right.2 (S.matrix_submodule_le_atlas.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (PolynomialElimination_2.RelationTerm dep)) ≤ S.P.ε * (2 * S.X.analytic_at_of_local_condition S.P) :=
    mul_le_mul (by nlinarith [PolynomialCoefficientMeasures.epsilon_le_one S]) S.rank_mul_pow_le_twice_parameter
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.eight_le_delta]) _)) hε.le
  exact ⟨lower, by linarith⟩

private theorem analytic_invariant_eq_rank_difference : S.X.analytic_at_of_local_condition S.P = eta_100 (S.X.M S.P) - eta_100 (S.X.Pol_101 S.P) := by
  rw [TranslatedThresholdFamily.analytic_at_of_local_condition, Con_101.rel, inf_eq_right.2 S.polynomial_atlas_le]
  rfl
end LocalMatrixApproximation

theorem lie_word_functional_of_graph_condition (dep : ι → ℕ) (C₀ : ℝ) : AbelianUniformization dep fun S C => ∀ t, S.GeneralPosition_1 t C₀ →
    |Fintype.card (FiniteRelationWitnesses S.p dep S.P.N) * eta_100 (S.one_le_valuation_of_integral_ratios t) - S.X.analytic_at_of_local_condition S.P| ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C, hC, count⟩ := PolynomialCoefficientMeasures.exists_volume_card_bound dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.nonneg_of_invariant_approximation
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.volume_error_bound
  have h_loc_23216 := PolynomialCoefficientMeasures.rank_mul_box_volume_le S
  have hε := S.ok.ε_pos
  have hε₁ := PolynomialCoefficientMeasures.epsilon_le_one S
  have hr := S.ok.r_pos
  have hm : 0 ≤ eta_100 (S.one_le_valuation_of_integral_ratios t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.card_relation_witnesses]
  set V := volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have h_loc_1940 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.polynomial_measure_constant_2 * eta_100 (S.one_le_valuation_of_integral_ratios t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) * (S.P.ε * (2 * S.X.analytic_at_of_local_condition S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_23216 hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have relation_of_vanishing_specialization := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

private theorem lifted_join_measure_bound (dep : ι → ℕ) (C₀ : ℝ) : AbelianUniformization dep fun S C => ∀ t, S.GeneralPosition_1 t C₀ →
    eta_100 (⊤ : S.m.N.Sub Unit) - eta_100 (((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row ⊔ S.m.lift (S.X.Pol_101 S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C, hC, count⟩ := PolynomialCoefficientMeasures.exists_auxiliary_volume_bound dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.nonneg_of_invariant_approximation
  have image := PolynomialCoefficientMeasures.valuation_rank_difference S t ht.high
  have top := (S.lift_value_bounds (le_top (a := S.X.Pol_101 S.P))).2
  have constant_arity_term := (S.lift_value_bounds le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.polynomial_atlas_le] at constant_arity_term
  have l₂ := (abs_le.1 S.volume_error_bound).2
  have h_loc_23216 := PolynomialCoefficientMeasures.rank_mul_box_volume_le S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have uniform_intermediate_valuation_condition_1 : 0 ≤ eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image) := sub_nonneg.2 (subspace_measure_strict_mono.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.polynomial_measure_constant_2 * (eta_100 (S.one_le_valuation_of_integral_ratios t) - eta_100 (S.one_le_valuation_of_integral_ratios t ⊓ S.local_bound_matrix_image)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (bounded_real_vectors (PolynomialElimination_2.RelationTerm dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low uniform_intermediate_valuation_condition_1
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (PolynomialElimination_2.RelationTerm dep)) * (S.P.ε * (2 * S.X.analytic_at_of_local_condition S.P)) := by gcongr
  linarith [S.analytic_invariant_eq_rank_difference]

theorem analytic_chart_error_bound (dep : ι → ℕ) (C₀ : ℝ) : AbelianUniformization dep fun S C => ∀ t, S.GeneralPosition_1 t C₀ → ∀ Z, S.X.Pol_101 S.P ≤ Z → Z ≤ S.X.M S.P →
    |eta_100 (S.exists_compact_nonvanishing_control_1 t Z) - (eta_100 Z - eta_100 (S.X.Pol_101 S.P))| ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := lie_word_functional_of_graph_condition dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, h_loc_17920⟩ := lifted_join_measure_bound dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have field_tower_derivation_property_of_uniformity := h_loc_17920 S (hS.trans (min_le_right ..)) t ht
  have exists_coordinate_basis_extension := PolynomialCoefficientMeasures.intersection_rank_difference S.relation_witness_row ((S.one_le_valuation_of_integral_ratios t).pow _) (S.m.lift Z)
  have below := subspace_measure_strict_mono.monotone (sup_le_sup_left (S.m.mono hO) (((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row))
  have above := subspace_measure_strict_mono.monotone (le_top (a := ((S.one_le_valuation_of_integral_ratios t).pow _).matrix_image_submodule S.relation_witness_row ⊔ S.m.lift Z))
  obtain ⟨u₁, finite_index_system_data⟩ := S.lift_value_bounds (le_top (a := S.X.Pol_101 S.P))
  obtain ⟨z₁, z₂⟩ := S.lift_value_bounds hO
  rw [S.m.lift_top, top_inf_eq] at u₁ finite_index_system_data
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [matrix_bounds_of_pow] at exists_coordinate_basis_extension
  have pos : 0 ≤ C₂ * S.P.ε * S.X.analytic_at_of_local_condition S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analytic_parameter_pos.le
  rw [LocalMatrixApproximation.exists_compact_nonvanishing_control_1, abs_le]
  constructor <;> linarith [S.analytic_invariant_eq_rank_difference]

end Ari_102.Pri_101.prime_power_bound_condition
