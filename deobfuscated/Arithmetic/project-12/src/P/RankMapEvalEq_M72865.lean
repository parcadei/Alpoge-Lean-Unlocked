module

public import P.GeneratedSublatticeOfWeightParity_M54562
public import P.EvApplyEqEvProj_M54162
import P.RelNeTopOfGenericFiberwise_M93406
import P.ResidueWeightEqSucc_M71103
import P.NormKroneckerEqMul_M07387
import P.FiltrationSumProjection_M65838

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.PolynomialMatrixMethods
open int_102 int_102.Sub Closed_1 weighted_atlas_transform DenseRationalPlaceSystem MetricCone

section Place_1
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏) {z : Mri_100 𝔏}

theorem step_le_smul_step (z : Mri_100 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [MetricCone.zero_smul', NNReal.coe_zero, zero_mul, Mri_100.zero_step, ite_eq_left le_rfl]
    exact le_top
  · rw [Mri_100.smul_step_bounds hq, mul_div_cancel_left₀ a (NNReal.coe_ne_zero.2 hq)]

theorem scaled_step_le_filtration_point (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.exists_uniform_valuation_bound_of_is_algebraic (i * q) (v.disjoint_average_norm_dist_bounds (z.step (R - i))) ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic (R * q) (v.filtration_point (q • z)).pt.1 := by
  have mem : ∀ S, v.disjoint_average_norm_dist_bounds S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h := (v.finite_range_condition _ (Mri_100.finite_range_step_smul hz q)).1 ⟨q * (R - i), rfl⟩
  rw [show i * q = R * q + -(q * (R - i)) by ring, matrix_pow_prod_add_single _ _ (mem _),
    transform_le_transform_iff _ (v.T.iterate_mem_ratio_closure _ _ (mem _)) (v.T.matrix_card_le _ (v.filtration_point (q • z)).pt.2)]
  exact ((transform_le_transform_iff _ (mem _) (mem _)).2 (v.disjoint_average_norm_dist_bounds.mono (step_le_smul_step z q _))).trans h

theorem principal_part_real_le_weight {S : v.T.Sub Unit} (hS : v.T.PrincipalPartBasis S) (z : Mri_100 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.mul_volume_ball_le_lintegral_of_circle_average) * q * v.T.exi_111 S - (v.T.rel S (v.T.exists_uniform_valuation_bound_of_is_algebraic (R * q) (v.filtration_point (q • z)).pt.1)).toReal ≤
      v.T.relative_subobject_weight S (v.exists_fixed_tripotent_of_idempotent (q • z)).pt.1 := by
  have hL := (v.filtration_point (q • z)).pt.2
  have h_loc_14661 := transform_mem_of_mem (R * q) hL
  have h := relative_index_le_subobject_weight hS h_loc_14661 (φ := 0) (X := S ⊓ v.T.exists_uniform_valuation_bound_of_is_algebraic (R * q) (v.filtration_point (q • z)).pt.1)
    (inf_le_right.trans_eq (Closed_1.pow_unit_1 _).symm) (by rw [neg_zero, zero_stage_eq_self hS.1]; exact inf_le_left)
    (by rw [v.T.rel_inf_right]; exact FiniteMatrixIntegration.rel_ne_top_of_generic_fiberwise hS.1 h_loc_14661)
  rw [FiniteMatrixIntegration.relative_dimension_of_le inf_le_left, v.T.rel_inf_right] at h
  rw [v.filtration_point_bound, Mri_100.residue_weight_eq_succ, show q * z.mul_volume_ball_le_lintegral_of_circle_average = -((R - z.mul_volume_ball_le_lintegral_of_circle_average) * q) + R * q by ring, matrix_pow_prod_add_single _ _ (v.T.matrix_card_le _ hL),
    relative_weight_shift hS h_loc_14661]
  linarith
end Place_1

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (E : IntegralUnimodularTuple A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem truncation_map_le_level_model (e n : ℕ) : prime_degree_bounds_map_cast_int_matrix (trunc ℤ n e) (E.map_111 e) ≤ (E.model_at_level e).exists_glued_residue_data 1 n := by
  refine le_iSup_of_le e ?_
  rw [symmetric_power_matrix_one, comap_valuation_eq_one_iff_3, prime_degree_bounds_map_cast_int_matrix, cast_int_matrix_trunc_1]
  exact map_monomial_1 _ (E.degree_piece_le_of_le le_rfl)

theorem rank_map_eval_eq (h : E.uniform_polynomial_criterion (u, 1)) (e : ℕ) : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (ev u e) (E.map_111 e)) = E.lie_representation_of_adjoint_generation e := by
  rw [prime_degree_bounds_map_cast_int_matrix, cast_eval_eq_monomial_row]
  exact E.rank_map_eval_eq h e

include d in
theorem prime_subspace_weight_lower_bound (h₀ : E.uniform_polynomial_criterion (0, 1)) (hu : u ≠ 0) (hoff : E.uniform_polynomial_criterion (u, 1)) (fin : A.type_a_weight_parity_condition z) (hz : is_bounded_integral_filtration z R)
    (e : ℕ) : padicValInt ℓ u * ((E.model_at_level e).matrix_action_weight 1 z R - z.mul_volume_ball_le_lintegral_of_circle_average * E.lie_representation_of_adjoint_generation e) -
      2 * R * A.prime_subspace_weight ℓ (ev 0 e) (E.map_111 e) ≤
      A.local_subspace_mass ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) (E.map_111 e)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have det : (1 : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by simp
  have key := truncation_bound_of_evaluation_rank_equality ℓ hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (R * (padicValInt ℓ u : ℝ≥0)) ((A.pl ℓ).filtration_point ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.pointwise_eq]; exact scaled_step_le_filtration_point (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.map_111 e) (by rw [rank_map_eval_eq E hoff, rank_map_eval_eq E (by exact_mod_cast h₀)]) (truncation_map_le_level_model E e _)
    (by rw [prime_degree_bounds_map_cast_int_matrix, cast_shift_eq_coefficient_matrix]; exact (E.model_at_level e).analytic_expansion_mul det _ _)
  have h_loc_24201 := prime_bound_sum_ne_top ℓ (d.summable (ev 0 e) _ (generated_sublattice_of_weight_parity E.toData_1 E.fin e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * Fin_101.eta_100 S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1 S)
  have relation_fintype := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_loc_24201,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * Fin_101.eta_100 ((E.model_at_level e).exists_glued_residue_data 1 (2 * R)))⟩
  have commutator_of_weight_vector := ENNReal.toReal_mono relation_fintype key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top relation_fintype (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 relation_fintype).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, ← matrix_weight_eq_to_real, SaturatedSiegelFamilyData.rank_glued_eq_mul _ det,
    E.polynomial_rank_eq] at commutator_of_weight_vector
  have low := principal_part_real_le_weight (A.pl ℓ) (A.prime_congruence_1 ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) (E.map_111 e))).1 z (padicValInt ℓ u) R
  rw [(A.prime_congruence_1 ℓ _).2, rank_map_eval_eq E hoff] at low
  rw [SaturatedSiegelFamilyData.matrix_action_weight, exists_common_integral_basis, E.polynomial_rank_eq, local_subspace_mass]
  push_cast at commutator_of_weight_vector low
  linarith

theorem sum_reindex_successor (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons, f (E.exists_common_coordinate_indexing i) =
    ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.arithmetic_compatibility_of_three_comparisons - i).toNat) (fun e => E.arithmetic_compatibility_of_three_comparisons - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data_1.exists_common_coordinate_indexing, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_local_contributions_eq : ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), E.lie_representation_of_adjoint_generation (e + 1) = E.arithmetic_compatibility_of_three_comparisons + ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average := by
  have fil_101 := E.weighted_sum_bound_2 0
  have zero : Fin_101.eta_100 (E.map_111 0) = 0 := by rw [sub_eq_of_is_empty (E.map_111 0) ⊥, Fin_101.bottom_weight_eq_zero]
  rw [zero_add (2 * E.arithmetic_compatibility_of_three_comparisons)] at fil_101
  refine (Finset.sum_range_sub (fun e => Fin_101.eta_100 (E.map_111 e)) _).trans ?_
  rw [zero, fil_101, A.mass, Finset.sum_add_distrib]
  simp [Data_1.arithmetic_compatibility_of_three_comparisons, add_comm]

theorem matrix_action_weight_zero_level (z : A.M.F) (R : ℕ) : (E.model_at_level 0).matrix_action_weight 1 z R = 0 := by
  have e : E.model_at_level 0 = SaturatedSiegelFamilyData.const ⊥ := SaturatedSiegelFamilyData.ext (funext fun e' => (E.filtered_piece_zero_eq_bot e').trans (SaturatedSiegelFamilyData.const_bot_apply e').symm)
  rw [e, SaturatedSiegelFamilyData.matrix_action_weight, SaturatedSiegelFamilyData.glue_const _ (by simp), SaturatedSiegelFamilyData.const_rank_eq, submodule_sum_bot, bot_inf_eq, Fin_101.bottom_weight_eq_zero, Fin_101.bottom_weight_eq_zero,
    mul_zero, sub_zero]

theorem matrix_action_weight_eq_projection (hz : is_bounded_integral_filtration z R) {e : ℕ} (he : 2 * E.arithmetic_compatibility_of_three_comparisons < e) : (E.model_at_level e).matrix_action_weight 1 z R = z.mul_volume_ball_le_lintegral_of_circle_average := by
  have top : E.model_at_level e = SaturatedSiegelFamilyData.const ⊤ := SaturatedSiegelFamilyData.ext (funext fun e' => (E.degree_map_eq_top he e').trans (SaturatedSiegelFamilyData.const_top_apply e').symm)
  rw [top, SaturatedSiegelFamilyData.matrix_action_weight, SaturatedSiegelFamilyData.glue_const _ (by simp), SaturatedSiegelFamilyData.const_rank_eq, product_top_eq_top, top_inf_eq, exists_common_integral_basis, rank_direct_sum_eq_sum,
    Fin.sum_univ_eq_sum_range fun i => Fin_101.eta_100 (z.step (R - i)), ← hz.projection_coloring_eq, Fin_101.paired_integrals_eq_diagonal, add_sub_cancel_right]

theorem matrix_action_weight_error_bound (hz : is_bounded_integral_filtration z R) : (E.h A.mass).matrix_action_weight 1 z R =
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
    rw [Finset.sum_sub_distrib, count, sum_reindex_successor E fun e => (E.model_at_level e).matrix_action_weight 1 z R]
  · simp only [div_one, one_mul, Data_1.exists_common_coordinate_indexing, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [matrix_action_weight_eq_projection E hz (by rw [Data_1.exists_common_coordinate_indexing]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.arithmetic_compatibility_of_three_comparisons : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.exists_common_coordinate_indexing a = 0 by rw [Data_1.exists_common_coordinate_indexing]; omega, matrix_action_weight_zero_level,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

include d in
theorem projection_coloring_sum_estimate (h₀ : E.uniform_polynomial_criterion (0, 1)) (hu : u ≠ 0) (hoff : E.uniform_polynomial_criterion (u, 1)) (fin : A.type_a_weight_parity_condition z) (hz : is_bounded_integral_filtration z R) :
    padicValInt ℓ u * ((E.h A.mass).matrix_action_weight 1 z R - z.mul_volume_ball_le_lintegral_of_circle_average * ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average) -
      2 * R * ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), A.prime_subspace_weight ℓ (ev 0 (e + 1)) (E.map_111 (e + 1)) ≤
      (A.pl ℓ).b (E.exi_113 (u, 1)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have scaled_pair_sum := E.integral_filtration_at_infty hoff.1
  rw [E.fiber_value_eq_of_criterion hoff] at scaled_pair_sum
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons)) =>
    prime_subspace_weight_lower_bound d E ℓ h₀ hu hoff fin hz (e + 1)
  rw [local_mass_eq_sum_steps ℓ scaled_pair_sum _ ((A.pl ℓ).filtration_projection_properties _ 0).2.1]
  simp only [E.step_eq_map_binary_monomial hoff, ← cast_eval_eq_monomial_row]
  rw [sum_reindex_successor E fun e => A.local_subspace_mass ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) (E.map_111 e)) _, matrix_action_weight_error_bound E hz]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_local_contributions_eq]
  ring

end Ari_102.PolynomialMatrixMethods
