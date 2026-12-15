module
public import P.DerivationExpansionComparison_M85044
public import P.SumLogBoundsLe_M55225
public import P.GeneratedSublatticeWeightedProduct_M32847
public import P.BasisCardPos_M08997
public import P.SublatticeWeightTop_M83406
public import P.MatrixNormScalingSmul_M79814
public import P.ExistsBoundAfterMatrixMap_M80787
public import P.IsUnitOfSpecializedBlockMatrix_M20613
public import P.ArithmeticCompatibilityOfThreeComparis_M54693
public import P.CompactChartDensityGluing_M69642

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field.AdelicMeasure_6.GaloisMeasure_2.GaloisIntegration.GaloisMeasure_6
open Ari_102

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

namespace GaloisAction_5

theorem generated_sublattice_of_lifts {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ) : h.W.GeneratedSublattice (E.map_111 e) := by
  unfold weighted_atlas_transform.Data_1.map_111
  exact weighted_atlas_transform.PolynomialMatrices_2.generated_sublattice_finset_inf fun v =>
    int_102.GeneratedSublattice.map _ (weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product fun _ => (E.fin v).2 _)

theorem integer_matrix_base_change_bound {ι κ : Type} (t : Matrix κ ι ℤ) {N : ℝ} (hN : 0 ≤ N) (ht : rational_matrix_height_bound (cast_int_matrix ℚ t) N) :
    rational_matrix_height_bound (derivation_frame_base_change h.b (toF (toPol_101 t : Matrix κ ι (𝓞 L)) : Matrix κ ι L)) N := by
  intro p q
  have e1 : (toF (toPol_101 t : Matrix κ ι (𝓞 L)) : Matrix κ ι L) p.1 q.1 = ((t p.1 q.1 : ℤ) : L) := by
    simp [toF, toPol_101]
  simp only [derivation_frame_base_change, e1]
  rw [← zsmul_eq_mul, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs
  · simpa using ht p.1 q.1
  · simpa using hN

theorem degree_filtration_average_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (e e' : ℕ) :
    h.A.local_component_lifting (derivation_frame_base_change h.ω (toPol_101 (PrimeMatrixEstimates.matrix_norm_scaling_smul e e') : Matrix _ _ (𝓞 L)))
        (h.e _ (int_102.Sub.wei_100 fun _ : Fin (e' - e + 1) => E.map_111 e)) / Fintype.card h.D ≤
      ((e' - e + 1 : ℕ) : ℝ) * -h.finite_model_statistic (E.map_111 e) +
        (2 * scaled_observable_preserves_invariant_tensors (e * (e' - e + 1) + e') +
          2 * (((e * (e' - e + 1) : ℕ) : ℝ) + (e' : ℝ)) * Real.log (Fintype.card h.D)) := by
  have hG := generated_sublattice_of_lifts h E e
  have hS : h.W.GeneratedSublattice (int_102.Sub.wei_100 fun _ : Fin (e' - e + 1) => E.map_111 e) := generated_sublattice_weighted_product_1 h _ fun _ => hG
  have hN := integer_matrix_base_change_bound h (PrimeMatrixEstimates.matrix_norm_scaling_smul e e') zero_le_one (PrimeMatrixEstimates.cast_scaled_matrix_height_bound e e')
  have wed_100 := h.toExt.finite_model_map_estimate _ hS (toPol_101 (PrimeMatrixEstimates.matrix_norm_scaling_smul e e') : Matrix _ _ (𝓞 L)) one_pos hN
  have hk := h.toExt.sublattice_weight_nonpos _ (int_102.GeneratedSublattice.inf hS (int_102.GeneratedSublattice.comap
    (toF (toPol_101 (PrimeMatrixEstimates.matrix_norm_scaling_smul e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) (int_102.GeneratedSublattice.bot _)))
  have hi := h.toExt.sublattice_weight_nonpos _ (int_102.GeneratedSublattice.map
    (toF (toPol_101 (PrimeMatrixEstimates.matrix_norm_scaling_smul e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) hS)
  have hpi := statistic_product_eq_sum h (fun _ : Fin (e' - e + 1) => E.map_111 e) fun _ => hG
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_prod, Fintype.card_fin] at wed_100
  rw [hpi] at wed_100
  linarith

theorem reciprocal_integral_le_log {m : ℕ} {n H : ℝ} (hm1 : 1 ≤ (m : ℝ)) (hm : (m : ℝ) ≤ 4 * n ^ 2) (hn : 1 ≤ n) (hH : 1 ≤ H) :
    scaled_observable_preserves_invariant_tensors m ≤ 3 * (m : ℝ) * Real.log (2 * H * n) := by
  unfold scaled_observable_preserves_invariant_tensors
  have h_loc_6888 : 0 < 2 * (m : ℝ) := by linarith
  have hn2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h_le_6175 : n ≤ H * n := by nlinarith
  have h_le_7600 : n ^ 3 ≤ (H * n) ^ 3 := pow_le_pow_left₀ (by linarith) h_le_6175 3
  have hb : 2 * (m : ℝ) ≤ (2 * H * n) ^ 3 := by
    have : (2 * H * n) ^ 3 = 8 * (H * n) ^ 3 := by ring
    rw [this]; nlinarith
  have hl := Real.log_le_log h_loc_6888 hb
  rw [Real.log_pow] at hl
  push_cast at hl
  have hm0 : (0 : ℝ) ≤ m := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hm0]

theorem rational_matrix_log_estimate {x e ld S RationalMatrixFamilyBounds m h_arg_8019 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (intertwine_transformed_operator : e ≤ 2 * x) (h_diff_61 : 0 ≤ ld)
    (hS : 0 ≤ S) (h_loc_21703 : 1 / 2 ≤ RationalMatrixFamilyBounds) (hm : m = e * (2 * x + 1) + (e + 2 * x)) (exists_homogeneous_specialization : h_arg_8019 ≤ 3 * m * RationalMatrixFamilyBounds) :
    2 * h_arg_8019 + 2 * m * ld ≤ (24 + 16 * ld) * (x + 1) * (S + (x + 1) ^ 2 * RationalMatrixFamilyBounds) := by
  set n := x + 1 with hn
  have hn1 : 1 ≤ n := by linarith
  have h_le_1907 : m ≤ 4 * n ^ 2 := by rw [hm]; nlinarith
  have hm0 : 0 ≤ m := by rw [hm]; nlinarith
  have h_loc_173 : 0 ≤ RationalMatrixFamilyBounds := by linarith
  have h1 : 2 * h_arg_8019 ≤ 24 * n ^ 2 * RationalMatrixFamilyBounds := by nlinarith [mul_le_mul_of_nonneg_right h_le_1907 h_loc_173]
  have h2 : 2 * m * ld ≤ 8 * n ^ 2 * ld := by nlinarith [mul_le_mul_of_nonneg_right h_le_1907 h_diff_61]
  have h_loc_7165 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : 24 * n ^ 2 * RationalMatrixFamilyBounds ≤ 24 * n ^ 3 * RationalMatrixFamilyBounds := by nlinarith [mul_le_mul_of_nonneg_right h_loc_7165 h_loc_173]
  have h4 : 8 * n ^ 2 * ld ≤ 16 * ld * n ^ 3 * RationalMatrixFamilyBounds := by
    have a : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right h_loc_7165 h_diff_61
    have b : 0 ≤ n ^ 3 * ld := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_loc_21703 b]
  have h5 : (24 + 16 * ld) * n ^ 3 * RationalMatrixFamilyBounds ≤ (24 + 16 * ld) * n * (S + n ^ 2 * RationalMatrixFamilyBounds) := by
    have c0 : 0 ≤ (24 + 16 * ld) * n := by positivity
    have : (24 + 16 * ld) * n * (S + n ^ 2 * RationalMatrixFamilyBounds) = (24 + 16 * ld) * n * S + (24 + 16 * ld) * n ^ 3 * RationalMatrixFamilyBounds := by
      ring
    rw [this]
    nlinarith [mul_nonneg c0 hS]
  nlinarith

end GaloisAction_5

open GaloisAction_5 in
theorem coordinate_product_estimate : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons →
    h.A.local_component_lifting (derivation_frame_base_change h.ω (toPol_101 (PrimeMatrixEstimates.matrix_norm_scaling_smul e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)) : Matrix _ _ (𝓞 L)))
        (h.e _ (int_102.Sub.wei_100 fun _ : Fin (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) => E.map_111 e)) / Fintype.card h.D ≤
      unimodular_lift_bound_3 h c E 1 := by
  obtain ⟨c0, hc0, hg⟩ := neg_model_statistic_le h
  have h_diff_61 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨2 * max 1 c0 + (24 + 16 * Real.log (Fintype.card h.D)), by positivity,
    fun {k} E e he1 intertwine_transformed_operator => ?_⟩
  have h_loc_9143 := degree_filtration_average_bound h E e (e + 2 * E.arithmetic_compatibility_of_three_comparisons)
  have hc : e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1 = 2 * E.arithmetic_compatibility_of_three_comparisons + 1 := by omega
  have blo_104 : ((e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1 : ℕ) : ℝ) = 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1 := by rw [hc]; push_cast; ring
  have hK : (((e * (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) : ℕ) : ℝ) + ((e + 2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ)) =
      (e : ℝ) * (2 * E.arithmetic_compatibility_of_three_comparisons + 1) + ((e : ℝ) + 2 * E.arithmetic_compatibility_of_three_comparisons) := by rw [hc]; push_cast; ring
  have hM : ((e * (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) + (e + 2 * E.arithmetic_compatibility_of_three_comparisons) : ℕ) : ℝ) =
      (e : ℝ) * (2 * E.arithmetic_compatibility_of_three_comparisons + 1) + ((e : ℝ) + 2 * E.arithmetic_compatibility_of_three_comparisons) := by rw [← hK]; push_cast; ring
  rw [blo_104, hK] at h_loc_9143
  have hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons := by omega
  have hx : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast hR
  have h_lt_922 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have h_loc_21604 : (e : ℝ) ≤ 2 * E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast intertwine_transformed_operator
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) := by nlinarith
  have h_loc_21703 : 1 / 2 ≤ Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have hm1 : (1 : ℝ) ≤ ((e * (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) + (e + 2 * E.arithmetic_compatibility_of_three_comparisons) : ℕ) : ℝ) := by
    rw [hM]; nlinarith
  have h_le_1907 : ((e * (e + 2 * E.arithmetic_compatibility_of_three_comparisons - e + 1) + (e + 2 * E.arithmetic_compatibility_of_three_comparisons) : ℕ) : ℝ) ≤ 4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 := by
    rw [hM]; nlinarith
  have exists_homogeneous_specialization := reciprocal_integral_le_log hm1 h_le_1907 (by linarith) hH
  rw [hM] at exists_homogeneous_specialization
  have h_loc_15008 := rational_matrix_log_estimate hx h_lt_922 h_loc_21604 h_diff_61 (sum_height_nonneg h E) h_loc_21703 rfl exists_homogeneous_specialization
  have length_condition := hg E e he1 intertwine_transformed_operator
  have hcop := log_term_le_lift_bound h (c := c0) E (Hp := 1) le_rfl
  have h_loc_16021 : (0 : ℝ) ≤ 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left length_condition h_loc_16021
  rw [← unimodular_lift_bound_add]
  have hb : unimodular_lift_bound_3 h (24 + 16 * Real.log (Fintype.card h.D)) E 1 =
      (24 + 16 * Real.log (Fintype.card h.D)) * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) *
        (∑ v, h.height_1 (E.z v) + ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1))) := by
    unfold unimodular_lift_bound_3; simp
  rw [hb]
  linarith

end com_125.Field.AdelicMeasure_6.GaloisMeasure_2.GaloisIntegration.GaloisMeasure_6
