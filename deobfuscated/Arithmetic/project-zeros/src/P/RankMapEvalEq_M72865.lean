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
  · simp [Mri_100.zero_step]
  · rw [Mri_100.smul_step_bounds hq, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hq)]

theorem scaled_step_le_filtration_point (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.exists_uniform_valuation_bound_of_is_algebraic (i * q) (v.disjoint_average_norm_dist_bounds (z.step (R - i))) ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic (R * q) (v.filtration_point (q • z)).pt.1 := by
  have hC : ∀ S, v.disjoint_average_norm_dist_bounds S ∈ v.T.C Unit := fun S => (v.pure S).1
  refine ((Closed_1.transform_le_transform_iff _ (hC _) (hC _)).2 (v.disjoint_average_norm_dist_bounds.monotone (step_le_smul_step z q (R - i)))).trans ?_
  rw [show (i : ℝ) * q = R * q + -(q * (R - i)) by ring, Closed_1.matrix_pow_prod_add_single _ _ (hC _)]
  exact (Closed_1.transform_le_transform_iff _ (v.T.iterate_mem_ratio_closure _ _ (hC _)) (v.T.matrix_card_le Unit (v.filtration_point (q • z)).pt.2)).2
    ((v.finite_range_condition (q • z) (Mri_100.finite_range_step_smul hz q)).1 ⟨q * (R - i), rfl⟩)

theorem principal_part_real_le_weight {S : v.T.Sub Unit} (hS : v.T.PrincipalPartBasis S) (z : Mri_100 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.mul_volume_ball_le_lintegral_of_circle_average) * q * v.T.exi_111 S - (v.T.rel S (v.T.exists_uniform_valuation_bound_of_is_algebraic (R * q) (v.filtration_point (q • z)).pt.1)).toReal ≤
      v.T.relative_subobject_weight S (v.exists_fixed_tripotent_of_idempotent (q • z)).pt.1 := by
  set 𝔫 := v.T.exists_uniform_valuation_bound_of_is_algebraic (R * q) (v.filtration_point (q • z)).pt.1
  have hL : 𝔫 ∈ v.T.L Unit := Closed_1.transform_mem_of_mem _ (v.filtration_point (q • z)).pt.2
  have h := Closed_1.relative_index_le_subobject_weight (φ := 0) (X := S ⊓ 𝔫) hS hL
    (by rw [int_102.Sub.pow_unit_1]; exact inf_le_right) (by rw [neg_zero, Closed_1.zero_stage_eq_self hS.1]; exact inf_le_left)
    (by rw [RelativeSubmoduleMeasure.rel_inf_right]; exact FiniteMatrixIntegration.rel_ne_top_of_generic_fiberwise hS.1 hL)
  rw [FiniteMatrixIntegration.relative_dimension_of_le inf_le_left, RelativeSubmoduleMeasure.rel_inf_right] at h
  rw [Place_1.filtration_point_bound, Mri_100.residue_weight_eq_succ, show v.T.exists_uniform_valuation_bound_of_is_algebraic _ _ = v.T.exists_uniform_valuation_bound_of_is_algebraic (-((R - z.mul_volume_ball_le_lintegral_of_circle_average) * q)) 𝔫 by
    rw [← Closed_1.matrix_pow_prod_add_single _ _ (v.T.matrix_card_le Unit (v.filtration_point (q • z)).pt.2)]; ring_nf, Closed_1.relative_weight_shift hS hL]
  linarith
end Place_1

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (E : IntegralUnimodularTuple A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem truncation_map_le_level_model (e n : ℕ) : prime_degree_bounds_map_cast_int_matrix (trunc ℤ n e) (E.map_111 e) ≤ (E.model_at_level e).exists_glued_residue_data 1 n := by
  unfold prime_degree_bounds_map_cast_int_matrix weighted_atlas_transform.SaturatedSiegelFamilyData.exists_glued_residue_data
  rw [cast_int_matrix_trunc_1]
  refine le_trans ?_ (le_iSup _ e)
  rw [weighted_atlas_transform.symmetric_power_matrix_one, int_102.Sub.comap_valuation_eq_one_iff_3]
  exact int_102.Sub.map_le_iff_le_comap_1.2 ((E.degree_piece_le_of_le le_rfl).trans (int_102.Sub.le_comap_map_1 _ _))

theorem rank_map_eval_eq (h : E.uniform_polynomial_criterion (u, 1)) (e : ℕ) : Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (ev u e) (E.map_111 e)) = E.lie_representation_of_adjoint_generation e := by
  unfold prime_degree_bounds_map_cast_int_matrix; rw [cast_eval_eq_monomial_row]; exact E.rank_map_eval_eq h e

include d in
theorem prime_subspace_weight_lower_bound (h₀ : E.uniform_polynomial_criterion (0, 1)) (hu : u ≠ 0) (hoff : E.uniform_polynomial_criterion (u, 1)) (fin : A.type_a_weight_parity_condition z) (hz : is_bounded_integral_filtration z R)
    (e : ℕ) : padicValInt ℓ u * ((E.model_at_level e).matrix_action_weight 1 z R - z.mul_volume_ball_le_lintegral_of_circle_average * E.lie_representation_of_adjoint_generation e) -
      2 * R * A.prime_subspace_weight ℓ (ev 0 e) (E.map_111 e) ≤
      A.local_subspace_mass ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) (E.map_111 e)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z)) := by
  set q : ℝ≥0 := (padicValInt ℓ u : ℝ≥0)
  have hqr : (q : ℝ) = (padicValInt ℓ u : ℝ) := NNReal.coe_natCast _
  set U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have key := truncation_bound_of_evaluation_rank_equality (n := 2 * R) (U := U)
    (𝔫 := (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (R * q) ((A.pl ℓ).filtration_point (q • z)).pt.1) ℓ hu
    (fun i j hij => z.anti (sub_le_sub_left (Nat.cast_le.2 hij) _))
    (by simp only [U]; rw [← hz.2.1]; congr 1; push_cast; ring)
    (fun i => by rw [DenseRationalPlaceSystem.pointwise_eq, ← hqr]; exact scaled_step_le_filtration_point (A.pl ℓ) fin.1 q R i)
    (by rw [rank_map_eval_eq E hoff e, rank_map_eval_eq E (u := 0) (by exact_mod_cast h₀) e])
    (truncation_map_le_level_model E e _) (by unfold prime_degree_bounds_map_cast_int_matrix; rw [cast_shift_eq_coefficient_matrix]; exact weighted_atlas_transform.SaturatedSiegelFamilyData.analytic_expansion_mul _ (by simp) _ _)
  have h_loc_6126 : A.local_matrix_error ℓ (ev 0 e) (E.map_111 e) ≠ ∞ :=
    DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ (d.summable _ _ (DenseRationalPlaceSystem.generated_sublattice_of_weight_parity E.toData_1 E.fin e))
  have hfin := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_loc_6126,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * Fin_101.eta_100 ((E.model_at_level e).exists_glued_residue_data 1 (2 * R)))⟩
  have h_loc_17422 := ENNReal.toReal_mono hfin key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfin (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h_loc_6126) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1 _)),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1 _)),
    ENNReal.toReal_natCast, DenseRationalPlaceSystem.pointwise_eq, weighted_atlas_transform.SaturatedSiegelFamilyData.rank_glued_eq_mul _ (by simp), weighted_atlas_transform.Data_1.polynomial_rank_eq,
    ← hqr] at h_loc_17422
  have hb := principal_part_real_le_weight (A.pl ℓ) ((A.pl ℓ).pure (prime_degree_bounds_map_cast_int_matrix (ev u e) (E.map_111 e))) z q R
  rw [(A.pl ℓ).lift_value_eq, Fin_101.val_eq_ratio_multiplier, rank_map_eval_eq E hoff] at hb
  have hcon : exists_common_integral_basis z R = deriv_eq_sum_of_weighted_sum fun j : Fin (2 * R) => U j := rfl
  change _ ≤ (A.pl ℓ).T.relative_subobject_weight (A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) (E.map_111 e))) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (q • z)).pt.1
  rw [DenseRationalPlaceSystem.pointwise_eq, weighted_atlas_transform.SaturatedSiegelFamilyData.matrix_action_weight, hcon, weighted_atlas_transform.Data_1.polynomial_rank_eq, DenseRationalPlaceSystem.matrix_weight_eq_to_real, ← hqr]
  push_cast at h_loc_17422 hb ⊢
  linarith

theorem sum_reindex_successor (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons, f (E.exists_common_coordinate_indexing i) =
    ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), f (e + 1) := by
  refine Finset.sum_bij' (fun i _ => (E.arithmetic_compatibility_of_three_comparisons - i).toNat) (fun e _ => (E.arithmetic_compatibility_of_three_comparisons : ℤ) - e)
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢
  all_goals first | omega | (simp only [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing, Int.ceil_intCast]; congr 1; omega)

theorem sum_local_contributions_eq : ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), E.lie_representation_of_adjoint_generation (e + 1) = E.arithmetic_compatibility_of_three_comparisons + ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average := by
  have h0 : Fin_101.eta_100 (E.map_111 0) = 0 :=
    le_antisymm ((Fin_101.ratio_multiplier_mono le_top).trans (by simp [Fin_101.rank_top_eq_card])) (Fin_101.subspace_measure_nonneg_1 _)
  have hl := E.weighted_sum_bound_2 0
  rw [zero_add] at hl
  refine (Finset.sum_range_sub (fun e => Fin_101.eta_100 (E.map_111 e)) _).trans ?_
  simpa [h0, A.mass, Finset.sum_add_distrib, show E.arithmetic_compatibility_of_three_comparisons = ∑ v, E.R v from rfl, add_comm] using hl

theorem matrix_action_weight_zero_level (z : A.M.F) (R : ℕ) : (E.model_at_level 0).matrix_action_weight 1 z R = 0 := by
  have hrk : (E.model_at_level 0).exi_111 = 0 := by simp [weighted_atlas_transform.Data_1.polynomial_rank_eq, weighted_atlas_transform.Data_1.lie_representation_of_adjoint_generation]
  have h_loc_14253 := (E.model_at_level 0).rank_glued_eq_mul (g := 1) (by simp) (2 * R)
  simp only [weighted_atlas_transform.SaturatedSiegelFamilyData.matrix_action_weight, hrk, mul_zero, sub_zero] at h_loc_14253 ⊢
  exact le_antisymm ((Fin_101.ratio_multiplier_mono inf_le_left).trans h_loc_14253.le) (Fin_101.subspace_measure_nonneg_1 _)

theorem matrix_action_weight_eq_projection (hz : is_bounded_integral_filtration z R) {e : ℕ} (he : 2 * E.arithmetic_compatibility_of_three_comparisons < e) : (E.model_at_level e).matrix_action_weight 1 z R = z.mul_volume_ball_le_lintegral_of_circle_average := by
  have hb : E.model_at_level e = weighted_atlas_transform.SaturatedSiegelFamilyData.const ⊤ := by
    unfold weighted_atlas_transform.Data_1.model_at_level weighted_atlas_transform.SaturatedSiegelFamilyData.const
    congr 1
    funext e'
    rw [E.degree_map_eq_top he, weighted_atlas_transform.product_top_eq_top]
  rw [hb, weighted_atlas_transform.SaturatedSiegelFamilyData.matrix_action_weight, weighted_atlas_transform.SaturatedSiegelFamilyData.glue_const _ (by simp), weighted_atlas_transform.SaturatedSiegelFamilyData.const_rank_eq, weighted_atlas_transform.product_top_eq_top, top_inf_eq,
    weighted_atlas_transform.exists_common_integral_basis, weighted_atlas_transform.rank_direct_sum_eq_sum, Fin.sum_univ_eq_sum_range (fun i => Fin_101.eta_100 (z.step ((R : ℝ) - i))),
    ← hz.projection_coloring_eq]
  simp [Fin_101.paired_integrals_eq_diagonal]

theorem matrix_action_weight_error_bound (hz : is_bounded_integral_filtration z R) : (E.h A.mass).matrix_action_weight 1 z R =
    ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (E.model_at_level (e + 1)).matrix_action_weight 1 z R - E.arithmetic_compatibility_of_three_comparisons * z.mul_volume_ball_le_lintegral_of_circle_average := by
  set c : ℕ → ℝ := fun e => (E.model_at_level e).matrix_action_weight 1 z R with hc
  have hae : (fun a : ℝ => c (E.exists_common_coordinate_indexing a) - if a < 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0) =ᵐ[volume]
      fun a => c (E.exists_common_coordinate_indexing a) - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0 := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    simp [lt_iff_le_and_ne, show a ≠ 0 from ha]
  rw [show (E.h A.mass).matrix_action_weight 1 z R = ∫ a, c (E.exists_common_coordinate_indexing a) - if a ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0 from
    integral_congr_ae hae, integral_step_eq_sum one_pos (r := E.arithmetic_compatibility_of_three_comparisons)]
  · have hneg : Finset.filter (fun i : ℤ => (i : ℝ) ≤ 0) (Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) E.arithmetic_compatibility_of_three_comparisons) =
        Finset.Ioc (-(E.arithmetic_compatibility_of_three_comparisons : ℤ)) 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]; omega
    simp only [mul_one, one_mul, Finset.sum_sub_distrib, Finset.sum_ite, hneg, Int.card_Ioc,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, sum_reindex_successor E c]
    simp [hc]
  · intro a
    simp only [div_one, one_mul, weighted_atlas_transform.Data_1.exists_common_coordinate_indexing, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_le,
      Int.cast_zero]
  · intro a ha
    have hidx : 2 * E.arithmetic_compatibility_of_three_comparisons < E.exists_common_coordinate_indexing a := by
      have : ⌈a⌉ ≤ -(E.arithmetic_compatibility_of_three_comparisons : ℤ) := Int.ceil_le.2 (by push_cast; linarith)
      simp only [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing]; omega
    simp [hc, matrix_action_weight_eq_projection E hz hidx, show a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.arithmetic_compatibility_of_three_comparisons]]
  · intro a ha
    have hidx : E.exists_common_coordinate_indexing a = 0 := by
      have : (E.arithmetic_compatibility_of_three_comparisons : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; linarith)
      simp only [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing]; omega
    simp [hc, hidx, matrix_action_weight_zero_level, show ¬ a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.arithmetic_compatibility_of_three_comparisons]]

include d in
theorem projection_coloring_sum_estimate (h₀ : E.uniform_polynomial_criterion (0, 1)) (hu : u ≠ 0) (hoff : E.uniform_polynomial_criterion (u, 1)) (fin : A.type_a_weight_parity_condition z) (hz : is_bounded_integral_filtration z R) :
    padicValInt ℓ u * ((E.h A.mass).matrix_action_weight 1 z R - z.mul_volume_ball_le_lintegral_of_circle_average * ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average) -
      2 * R * ∑ e ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), A.prime_subspace_weight ℓ (ev 0 (e + 1)) (E.map_111 (e + 1)) ≤
      (A.pl ℓ).b (E.exi_113 (u, 1)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have hI : is_bounded_integral_filtration (E.exi_113 (u, 1)) E.arithmetic_compatibility_of_three_comparisons := E.fiber_value_eq_of_criterion hoff ▸ E.integral_filtration_at_infty hoff.1
  rw [DenseRationalPlaceSystem.local_mass_eq_sum_steps ℓ hI _ (((A.pl ℓ).filtration_projection_properties _ z).2.1)]
  have exists_square_parameter_configuration : ∀ i : ℤ, (E.exi_113 (u, 1)).step i = prime_degree_bounds_map_cast_int_matrix (ev u (E.exists_common_coordinate_indexing i)) (E.map_111 (E.exists_common_coordinate_indexing i)) :=
    fun i => by rw [E.step_eq_map_binary_monomial hoff, prime_degree_bounds_map_cast_int_matrix, cast_eval_eq_monomial_row]
  simp only [exists_square_parameter_configuration]
  rw [sum_reindex_successor E fun e => A.local_subspace_mass ℓ (prime_degree_bounds_map_cast_int_matrix (ev u e) (E.map_111 e)) ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ u : ℝ≥0) • z))]
  refine (le_of_eq ?_).trans (Finset.sum_le_sum fun e _ => prime_subspace_weight_lower_bound d E ℓ h₀ hu hoff fin hz (e + 1))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_local_contributions_eq, matrix_action_weight_error_bound E hz]
  ring

end Ari_102.PolynomialMatrixMethods
