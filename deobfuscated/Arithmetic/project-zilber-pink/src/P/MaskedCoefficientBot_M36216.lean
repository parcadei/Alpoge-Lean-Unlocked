import P.NumberFieldPrimeSplittingCondition_M98263
import P.FiltrationSumProjection_M65838
import P.AevalPreservesCongruence_M34102

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets Ari_102.weighted_atlas_transform

namespace padic_tuple_weight_lower_bound

variable (A : MaskedCoefficientBounds) {k : ℕ} (E : A.B.IntegralUnimodularTuple k)

theorem masked_coefficient_bot (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.local_subspace_mass ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 ℓ).local_image_bot, Closed_1.measure_bot_eq_zero n.pt.2]

theorem top_coeff_eq_zero_of_density_eq_zero (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.exi_101 ℓ).compact_chart_density_gluing n = 0) :
    A.B.local_subspace_mass ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed_1.measure_pow_eq_card_mul (ι := Unit) n.pt.2
  rw [Closed_1.pow_unit_1] at top
  rw [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq, (A.exi_101 ℓ).image_top_eq_power, top]
  exact mul_eq_zero_of_right _ hn

theorem local_mass_eq_sum_steps (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : is_bounded_integral_filtration y R) {n : A.X ℓ} (hn : (A.exi_101 ℓ).compact_chart_density_gluing n = 0) :
    (A.exi_101 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.local_subspace_mass ℓ (y.step i) n := by
  rw [(A.exi_101 ℓ).coefficient_eq_step_integral y ((scale_radius_one_iff.2 hy).finite_range_of_map_mem_finset one_pos) n hn]
  simp only [← A.B.pointwise_eq]
  exact hy.integral_step_eq_sum_1 (fun S => A.B.local_subspace_mass ℓ S n) (masked_coefficient_bot A ℓ n) (top_coeff_eq_zero_of_density_eq_zero A ℓ hn)

theorem eval_matrix_eq_binary_row (u : ℤ) (e : ℕ) : cast_int_matrix A.F (PolynomialMatrixMethods.ev u e) = binary_monomial_row ((u : A.F), 1) e := by
  ext r i
  simp [binary_monomial_row]

theorem sum_reindex_successor (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons, f (E.exists_common_coordinate_indexing i) =
    ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.arithmetic_compatibility_of_three_comparisons - i).toNat) (fun e => E.arithmetic_compatibility_of_three_comparisons - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data_1.exists_common_coordinate_indexing, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_local_contributions_eq : ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), E.lie_representation_of_adjoint_generation (e + 1) = E.arithmetic_compatibility_of_three_comparisons + ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average := by
  have fil_101 := E.weighted_sum_bound_2 0
  have zero : Fin_101.eta_100 (E.map_111 0) = 0 := by rw [int_102.Sub.sub_eq_of_is_empty (E.map_111 0) ⊥, Fin_101.bottom_weight_eq_zero]
  rw [zero_add (2 * E.arithmetic_compatibility_of_three_comparisons)] at fil_101
  refine (Finset.sum_range_sub (fun e => Fin_101.eta_100 (E.map_111 e)) _).trans ?_
  rw [zero, fil_101, A.paired_integrals_eq_diagonal, Finset.sum_add_distrib]
  simp [Data_1.arithmetic_compatibility_of_three_comparisons, add_comm]

theorem matrix_action_weight_zero_level (z : A.M.F) (R : ℕ) : (E.model_at_level 0).matrix_action_weight 1 z R = 0 := by
  have e : E.model_at_level 0 = SaturatedSiegelFamilyData.const ⊥ := SaturatedSiegelFamilyData.ext (funext fun e' => (E.filtered_piece_zero_eq_bot e').trans (SaturatedSiegelFamilyData.const_bot_apply e').symm)
  rw [e, SaturatedSiegelFamilyData.matrix_action_weight, SaturatedSiegelFamilyData.glue_const _ (by simp), SaturatedSiegelFamilyData.const_rank_eq, submodule_sum_bot, bot_inf_eq, Fin_101.bottom_weight_eq_zero, Fin_101.bottom_weight_eq_zero,
    mul_zero, sub_zero]

theorem matrix_action_weight_eq_projection {z : A.M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) {e : ℕ} (he : 2 * E.arithmetic_compatibility_of_three_comparisons < e) :
    (E.model_at_level e).matrix_action_weight 1 z R = z.mul_volume_ball_le_lintegral_of_circle_average := by
  have top : E.model_at_level e = SaturatedSiegelFamilyData.const ⊤ := SaturatedSiegelFamilyData.ext (funext fun e' => (E.degree_map_eq_top he e').trans (SaturatedSiegelFamilyData.const_top_apply e').symm)
  rw [top, SaturatedSiegelFamilyData.matrix_action_weight, SaturatedSiegelFamilyData.glue_const _ (by simp), SaturatedSiegelFamilyData.const_rank_eq, product_top_eq_top, top_inf_eq, exists_common_integral_basis, rank_direct_sum_eq_sum,
    Fin.sum_univ_eq_sum_range fun i => Fin_101.eta_100 (z.step (R - i)), ← hz.projection_coloring_eq, Fin_101.paired_integrals_eq_diagonal, add_sub_cancel_right]

theorem matrix_action_weight_error_bound {z : A.M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) : (E.h A.paired_integrals_eq_diagonal).matrix_action_weight 1 z R =
    ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (E.model_at_level (e + 1)).matrix_action_weight 1 z R - E.arithmetic_compatibility_of_three_comparisons * z.mul_volume_ball_le_lintegral_of_circle_average := by
  have ae : (fun a : ℝ => (E.model_at_level (E.exists_common_coordinate_indexing a)).matrix_action_weight 1 z R - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) =ᵐ[volume]
      fun a => (E.model_at_level (E.exists_common_coordinate_indexing a)).matrix_action_weight 1 z R - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons, (if (i : ℝ) ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) = E.arithmetic_compatibility_of_three_comparisons * z.mul_volume_ball_le_lintegral_of_circle_average := by
    have : (Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_step_eq_sum one_pos (r := E.arithmetic_compatibility_of_three_comparisons) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_reindex_successor A E fun e => (E.model_at_level e).matrix_action_weight 1 z R]
  · simp only [div_one, one_mul, Data_1.exists_common_coordinate_indexing, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [matrix_action_weight_eq_projection A E hz (by rw [Data_1.exists_common_coordinate_indexing]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.arithmetic_compatibility_of_three_comparisons : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.exists_common_coordinate_indexing a = 0 by rw [Data_1.exists_common_coordinate_indexing]; omega, matrix_action_weight_zero_level,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end padic_tuple_weight_lower_bound

open padic_tuple_weight_lower_bound in
theorem prime_distribution_of_splitting (h : number_field_prime_splitting_condition) : padic_tuple_weight_lower_bound := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have scaled_pair_sum := E.integral_filtration_at_infty hoff.1
  rw [E.fiber_value_eq_of_criterion hoff] at scaled_pair_sum
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [local_mass_eq_sum_steps A ℓ scaled_pair_sum ((A.exi_101 ℓ).filtration_projection_properties _ 0).2.1]
  simp only [E.step_eq_map_binary_monomial hoff, ← eval_matrix_eq_binary_row]
  rw [sum_reindex_successor A E fun e => A.B.local_subspace_mass ℓ ((E.map_111 e).map (cast_int_matrix A.F (PolynomialMatrixMethods.ev u e))) _, matrix_action_weight_error_bound A E hz, local_tuple_weight]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_local_contributions_eq A E]
  ring

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
