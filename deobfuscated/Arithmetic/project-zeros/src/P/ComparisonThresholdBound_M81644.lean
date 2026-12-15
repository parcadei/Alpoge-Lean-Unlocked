module

public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.FiberConstantEqSqrt_M11857
public import P.EstimateAddLimitLeTranslate_M74262
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform MetricCone

theorem comparison_threshold_bound {A : DenseRationalPlaceSystem} {k : ℕ} (F : AdicLiftingConditions.IntegralNodeData A k) {ϱ : ℝ} (h_loc_1054 : ∀ v, isi_100 (F.E.z v) ≤ ϱ) :
    F.monodromy_comparison_condition ≤ (k * ϱ - isi_100 (F.E.exi_107.exi_113 ((1 : ℚ), 0))) * isi_100 (F.E.exi_107.exi_113 ((1 : ℚ), 0)) +
      (k * ϱ - isi_100 (F.E.exi_107.exi_113 ((1 : ℚ), 0))) ^ 2 / (2 * k) := by
  have valuation_condition_of_analytic_hypotheses : (2 : ℝ) ≤ k := by exact_mod_cast F.two_le
  have h_lt_380 : (0 : ℝ) < k := by linarith
  have hlo_133 : ∀ s : ℚ, isi_100 (F.E.exi_107.exi_113 (s, 1)) = isi_100 (F.E.exi_107.exi_113 ((1 : ℚ), 0)) := fun s => by
    rw [F.E.exi_107.fib_105 (p := (s, 1)) (by simp), F.E.exi_107.fib_105 (p := ((1 : ℚ), 0)) (by simp)]
  have h_loc_12061 : F.E.exi_107.polynomial_measure_constant F.E.exi_107 = isi_100 (F.E.exi_107.exi_113 ((1 : ℚ), 0)) ^ 2 :=
    F.E.exi_107.invariant_eq_square (p := ((1 : ℚ), 0)) (by simp)
  set η' := isi_100 (F.E.exi_107.exi_113 ((1 : ℚ), 0)) with complex_coordinates
  have hlt_103 : 0 ≤ η' := matrix_norm_nonneg _
  have h_loc_8439 : ∀ v, 0 ≤ isi_100 (F.E.z v) := fun v => matrix_norm_nonneg _
  have hip : ∀ v, matrix_family_bilinear_form (F.E.z v) (F.E.exi_107.exi_113 ((F.node v : ℚ), 1)) ≤ ϱ * η' := fun v => by
    refine (le_abs_self _).trans ((abs_bilinear_form_le_1 _ _).trans ?_)
    rw [hlo_133]
    exact mul_le_mul_of_nonneg_right (h_loc_1054 v) hlt_103
  have hsq : ∀ v, isi_100 (F.E.z v) ^ 2 ≤ ϱ ^ 2 := fun v => pow_le_pow_left₀ (h_loc_8439 v) (h_loc_1054 v) 2
  have hs1 : ∑ v, matrix_family_bilinear_form (F.E.z v) (F.E.exi_107.exi_113 ((F.node v : ℚ), 1)) ≤ k * (ϱ * η') := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp
  have det_eq_weight_two_minor : ∑ v, isi_100 (F.E.z v) ^ 2 ≤ k * ϱ ^ 2 := by
    refine (Finset.sum_le_sum fun v _ => hsq v).trans ?_
    simp
  have hc : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one h_lt_380]
    linarith
  have t1 := mul_le_mul_of_nonneg_left hs1 hc
  have t2 : 1 / 2 * ∑ v, isi_100 (F.E.z v) ^ 2 ≤ 1 / 2 * (k * ϱ ^ 2) := by linarith
  have local_valuation_transfer_of_variable_family : (1 - 1 / (k : ℝ)) * (k * (ϱ * η')) - (1 - 1 / (2 * k : ℝ)) * η' ^ 2 + 1 / 2 * (k * ϱ ^ 2) =
      (k * ϱ - η') * η' + (k * ϱ - η') ^ 2 / (2 * k) := by
    field_simp
    ring
  simp only [AdicLiftingConditions.IntegralNodeData.monodromy_comparison_condition]
  rw [h_loc_12061]
  linarith

theorem monodromy_comparison_bound {k lam P P' E₁ E₂ K η' : ℝ} (hk : 1 ≤ k) (homogeneous_pred : 0 ≤ lam) (hP' : 3 / 4 * P ≤ P') (h_loc_18133 : P' ≤ P)
    (h_loc_9427 : 0 ≤ E₁) (h_loc_11752 : 0 ≤ E₂) (hlt_103 : 0 ≤ η') (h_le_6294 : η' ≤ K) (hK : K ≤ lam * P + E₁) (hη : lam * P' - E₂ ≤ η') :
    (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤
      lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) + 4 * (E₁ + E₂) * (lam * P + E₁ + E₂) := by
  have hP0 : 0 ≤ P := by linarith
  have h_ne_zero_1206 : 0 ≤ P' := by linarith
  have h_loc_11775 : 0 ≤ lam * P := mul_nonneg homogeneous_pred hP0
  have matrix_comparison_of_local_data : 0 < 2 * k := by linarith
  have h_le_331 : (2 * k) ≠ 0 := matrix_comparison_of_local_data.ne'
  set E := E₁ + E₂ with hE
  have h_loc_1940 : 0 ≤ E := by linarith
  have h_loc_15793 : 0 ≤ lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) :=
    mul_nonneg (sq_nonneg lam) (add_nonneg (mul_nonneg (by linarith) h_ne_zero_1206) (div_nonneg (sq_nonneg _) matrix_comparison_of_local_data.le))
  have h_loc_5202 : 0 ≤ E * (lam * P + E₁ + E₂) := mul_nonneg h_loc_1940 (by linarith)
  by_cases h_loc_2946 : lam * P + E₁ ≤ 2 * (lam * P' - E₂)
  · set m := lam * P' - E₂ with hm
    have hm0 : 0 ≤ m := by linarith
    have h_le_6180 : K ≤ 2 * m := hK.trans h_loc_2946
    have h1 : (η' - m) * (K - η' - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (η' - m) * (2 * K - η' - m) / (2 * k) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) matrix_comparison_of_local_data.le
    have key : (K - η') * η' + (K - η') ^ 2 / (2 * k) - ((K - m) * m + (K - m) ^ 2 / (2 * k)) =
        (η' - m) * (K - η' - m) - (η' - m) * (2 * K - η' - m) / (2 * k) := by
      field_simp
      ring
    have s1 : (K - η') * η' + (K - η') ^ 2 / (2 * k) ≤ (K - m) * m + (K - m) ^ 2 / (2 * k) := by linarith
    set D₀ := lam * (P - P') + E with h_loc_8654
    have has_matrix_derivative_at_ratio : 0 ≤ K - m := by linarith
    have h_loc_20489 : K - m ≤ D₀ := by linarith
    have s2 : (K - m) * m ≤ D₀ * m := mul_le_mul_of_nonneg_right h_loc_20489 hm0
    have mul_vec_eq_zero_of_det_ne_zero : (K - m) ^ 2 / (2 * k) ≤ D₀ ^ 2 / (2 * k) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ has_matrix_derivative_at_ratio h_loc_20489 2) matrix_comparison_of_local_data.le
    have hD0 : 0 ≤ D₀ := has_matrix_derivative_at_ratio.trans h_loc_20489
    have determinant_product_equations_of_pos : D₀ * m ≤ D₀ * (lam * P') := mul_le_mul_of_nonneg_left (by linarith) hD0
    have hx : 0 ≤ 2 * (lam * (P - P')) * E + E ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg homogeneous_pred (by linarith))) h_loc_1940) (sq_nonneg E)
    have det_102 : D₀ ^ 2 / (2 * k) =
        (lam * (P - P')) ^ 2 / (2 * k) + (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) := by
      rw [h_loc_8654]; ring
    have dominates_ackermann_of_graded_generators : (2 * (lam * (P - P')) * E + E ^ 2) / (2 * k) ≤ (2 * (lam * (P - P')) * E + E ^ 2) / 2 :=
      div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
    have inv_seven_mem_valuation_subring : (lam * (P - P')) ^ 2 / (2 * k) = lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    have h_loc_5823 : D₀ * (lam * P') = lam ^ 2 * ((P - P') * P') + E * (lam * P') := by rw [h_loc_8654]; ring
    have h_loc_9688 : E * (lam * P') + (2 * (lam * (P - P')) * E + E ^ 2) / 2 ≤ E * (lam * P + E₁ + E₂) := by
      have : E ^ 2 = E * E := sq E
      nlinarith
    have h_loc_12594 : lam ^ 2 * ((P - P') * P' + (P - P') ^ 2 / (2 * k)) =
        lam ^ 2 * ((P - P') * P') + lam ^ 2 * ((P - P') ^ 2 / (2 * k)) := by ring
    linarith
  · push_neg at h_loc_2946
    have h_loc_19092 : lam * (3 / 4 * P) ≤ lam * P' := mul_le_mul_of_nonneg_left hP' homogeneous_pred
    have polynomial_extension : K ≤ 4 * E := by linarith
    have hK0 : 0 ≤ K := hlt_103.trans h_le_6294
    have t1 : (K - η') ^ 2 / (2 * k) ≤ (K - η') ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have t2 : (K - η') * η' + (K - η') ^ 2 / 2 ≤ K ^ 2 / 2 := by nlinarith
    have matrix_submodule_bound_combined : K ^ 2 ≤ 4 * E * (lam * P + E₁ + E₂) := by nlinarith
    nlinarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound
