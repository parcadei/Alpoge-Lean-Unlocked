import P.ChartComplexityBound_M65151

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

theorem abs_norm_maximal_ideal_ne_zero (v : FinitePlace F) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot

theorem finite_place_weight_eq_sum_log_norm (T : Finset (FinitePlace F)) :
    Real.log (finite_place_finset_weight T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
  unfold finite_place_finset_weight
  exact Real.log_prod fun v _ => abs_norm_maximal_ideal_ne_zero v

theorem log_finite_place_weight_nonneg (T : Finset (FinitePlace F)) : 0 ≤ Real.log (finite_place_finset_weight T) := by
  rw [finite_place_weight_eq_sum_log_norm]
  exact Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _

theorem log_norm_sub_log_weight_le {N : ℕ} (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) -
        Real.log (finite_place_finset_weight T) ≤ finite_place_weight_sum T a := by
  rw [finite_place_weight_eq_sum_log_norm, ← Finset.sum_sub_distrib]
  unfold finite_place_weight_sum
  refine Finset.sum_le_sum fun v _ => ?_
  have hl := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hs : (∑ i, (a v i : ℝ)) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have h : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast h
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hs hl
  linarith

theorem ideal_independence_estimate : linear_independence_condition_12 := by
  intro complex_transform_condition hle_101 N q d t u hN F _ _ hd B hB T h_loc_6440 arithmetic_parameter_bound_3 y hy c a J hc hw wed_100 hvol blo_104 ξ hξ h_loc_14558
  simp only [chart_complexity_bound, transformed_degree_bound_1] at blo_104
  push_cast at blo_104
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have hT := log_finite_place_weight_nonneg T
  have hB1 : 0 ≤ Real.log (integral_matrix_family_height B) := Real.log_nonneg (le_max_left _ _)
  have h_le_1161 : 0 ≤ finite_place_matrix_height T B := by unfold finite_place_matrix_height; linarith
  have log_height_linear_family : packing_matrix_height B ≤ finite_place_matrix_height T B := by unfold packing_matrix_height finite_place_matrix_height; linarith
  have h_loc_2794 : Real.log (finite_place_finset_weight T) ≤ finite_place_matrix_height T B := by unfold finite_place_matrix_height; linarith
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) ≤ (complex_transform_condition N q d (2 * t + 1) u : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 := mul_nonneg hA h_le_1161
  have h2 := mul_le_mul_of_nonneg_left h_loc_2794 (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
  have h3 := mul_le_mul_of_nonneg_left log_height_linear_family hA
  have h5 := mul_le_mul_of_nonneg_left h_loc_2794 (Nat.cast_nonneg (α := ℝ) (packing_count_1 N q (2 * t + 1)))
  have abv_100 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (packing_count_1 N q (2 * t + 1))) h_le_1161
  have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1)) h_le_1161
  have h_loc_16021 : 0 ≤ J := by linarith
  have h_loc_5449 : J ≤ (d : ℝ) * J := le_mul_of_one_le_left h_loc_16021 exists_normalized_moment_derivative
  have polynomial_relation_iff : Real.log (finite_place_finset_weight T) ≤ (d : ℝ) * J / (2 * ((t : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine hle_101 N q d (2 * t + 1) u hN F hd B hB T h_loc_6440 arithmetic_parameter_bound_3 y hy c a J hc hw wed_100 ?_ (by linarith)
      (by linarith) ξ hξ h_loc_14558
  · have hden : ((2 * t + 1 : ℕ) : ℝ) + 1 = 2 * ((t : ℝ) + 1) := by push_cast; ring
    rw [hden]
    have hX : (d : ℝ) * J / ((t : ℝ) + 1) = 2 * ((d : ℝ) * J / (2 * ((t : ℝ) + 1))) := by
      rw [show (2 : ℝ) * ((t : ℝ) + 1) = ((t : ℝ) + 1) * 2 by ring, ← div_div]
      ring
    rw [hX] at hvol
    have hex := log_norm_sub_log_weight_le T a
    linarith

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
