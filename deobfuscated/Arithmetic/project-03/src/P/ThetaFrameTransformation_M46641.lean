import P.OrbitTermInr_M08914
import P.ValuationReductionInTower_M27034

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

variable {g N : ℕ}

private theorem coefficient_product_eq_indicator_mul {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (a b : V (Fin g)) (l : Fin g → ℤ) :
    ex (2 * (exists_uniform_model_threshold b l ⬝ᵥ eve_101 Ω a)) * term Ω b l =
      ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) * ex (sym b a) * term Ω (a + b) l := by
  rw [mul_assoc, theta_term_translate_2 h.1, ← mul_assoc, ← ex_add, neg_add_cancel, ex_zero_3, one_mul]

private theorem complex_relation_valuation_comparison {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (a : V (Fin g)) (b : FiniteRelationWitnesses (Fin g) N) :
    theta_value_derivative_vector N (Ω, eve_101 Ω a) (.inr b) (.inl (.inl true)) =
      ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) * complex_relation_coefficient b * valuation_comparison_of_linear_forms N Ω a b none := by
  simp only [orbit_term_inr (P := (Ω, eve_101 Ω a)) h, Pi.smul_apply, smul_eq_mul, theta_summand_1, quadratic_feature_vector, coefficient_product_eq_indicator_mul h, valuation_comparison_of_linear_forms,
    of_apply, residue_coordinate_eq, Option.elim_none, ite_true, one_mul, tsum_mul_left]
  ring

private theorem complex_relation_expansion {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (a : V (Fin g)) (b : FiniteRelationWitnesses (Fin g) N)
    (j : Fin g) : theta_value_derivative_vector N (Ω, eve_101 Ω a) (.inr b) (.inl (.inr j)) =
      ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) * complex_relation_coefficient b * (valuation_comparison_of_linear_forms N Ω a b (some j) - a.1 j * valuation_comparison_of_linear_forms N Ω a b none) := by
  have e : ∑' l, exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l j * term Ω (a + field_range_le_of_ratios_generate b) l =
      exists_glued_residue_data Ω (a + field_range_le_of_ratios_generate b) (some j) - a.1 j * exists_glued_residue_data Ω (a + field_range_le_of_ratios_generate b) none := by
    rw [residue_coordinate_eq, residue_coordinate_eq, ← tsum_mul_left, ← (summable_weighted_theta_term h.2 _ _).of_norm.tsum_sub
      ((summable_weighted_theta_term h.2 _ _).of_norm.mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [exists_uniform_model_threshold, Option.elim, Prod.fst_add, Pi.add_apply, ofReal_add]
    ring
  simp only [orbit_term_inr (P := (Ω, eve_101 Ω a)) h, Pi.smul_apply, smul_eq_mul, theta_summand_1, quadratic_feature_vector, coefficient_product_eq_indicator_mul h, valuation_comparison_of_linear_forms,
    of_apply, ite_true, mul_left_comm (exists_uniform_model_threshold _ _ _), tsum_mul_left, e]
  ring

theorem theta_frame_transformation {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (a : V (Fin g)) : ∃ d : ℂ, 1 ≤ ‖d‖ ∧
    (∀ b : FiniteRelationWitnesses (Fin g) N, the_102 N Ω (eve_101 Ω a) b = d * complex_relation_coefficient b * exi_109 N Ω a b) ∧
      ∀ f, theta_frame_value N f (Ω, eve_101 Ω a) = d ^ (g + 1) * (∏ i, complex_relation_coefficient (f i)) * tangent_1 N Ω a f := by
  refine ⟨ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)), ?_, fun b => ?_, fun f => ?_⟩
  · rw [norm_ex_2, eve_101, dotProduct_add, complexify_dot_product_1, neg_im, add_im, ofReal_im, add_zero, imaginary_part_real_dot_product,
      im_mul_vec_real_1, mul_neg, neg_neg, Real.one_le_exp_iff]
    exact mul_nonneg Real.pi_pos.le (by simpa using h.2.posSemidef.dotProduct_mulVec_nonneg a.1)
  · exact complex_relation_valuation_comparison h a b
  · rw [theta_frame_value, tangent_1, show ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) ^ (g + 1) * ∏ i, complex_relation_coefficient (f i) =
      ∏ i, ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) * complex_relation_coefficient (f i) by simp [Finset.prod_mul_distrib], ← det_mul_column,
      ← det_transpose, ← det_transpose (of _)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun t => t.elim 0 fun j => -(a.1 j : ℂ)) none rfl fun t i => ?_
    cases t with
    | none => simpa [exi_109] using complex_relation_valuation_comparison h a (f i)
    | some j =>
      simp only [transpose_apply, of_apply, submatrix_apply, Option.elim_some, id, complex_relation_expansion h]
      ring

theorem exists_theta_frame_lower_bound (hN : 2 * matrix_dimension_bound_1 g ≤ N) : ∃ r c : ℝ, 0 < c ∧
    4 ^ g * r < Real.pi / (32 * (g + 1).factorial) ∧ ∀ P : genus_index_1 g, Med_100 P.1 →
      ∃ f, c * Real.exp (-(r * period_matrix_bound P.1)) ≤ ‖theta_frame_value N f P‖ ^ 4 := by
  have L₀ : (0 : ℝ) < matrix_dimension_bound_1 g := by
    unfold matrix_dimension_bound_1
    positivity
  have hN' : 2 * (matrix_dimension_bound_1 g : ℝ) ≤ N := by exact_mod_cast hN
  have N₀ : (0 : ℝ) < N := by linarith
  refine ⟨4 * (4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2), (1 / (2 * N ^ g)) ^ 4, by positivity,
    lt_of_le_of_lt ?_ (matrix_dimension_error_lt g), fun P hP => ?_⟩
  · rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨E, hE⟩ := hP.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, ha⟩ := E.surjective P.2
  obtain ⟨d, d₁, -, hd⟩ := theta_frame_transformation (N := N) hP.exi_130 a
  obtain ⟨f, hf⟩ := hP.period_matrix_norm_bound (N := N) (by omega) a
  refine ⟨f, ?_⟩
  have e : ‖theta_frame_value N f P‖ = ‖d‖ ^ (g + 1) * ‖period_matrix_factor P.1 fun i => a + field_range_le_of_ratios_generate (f i)‖ := by
    have e₁ : tangent_1 N P.1 a f = (∏ i, ex (sym (field_range_le_of_ratios_generate (f i)) a)) * period_matrix_factor P.1 fun i => a + field_range_le_of_ratios_generate (f i) :=
      det_mul_column _ _
    rw [show P = (P.1, eve_101 P.1 a) by rw [← hE, ha], hd, e₁]
    simp [complex_relation_coefficient, complexify_dot_product_1, norm_ex_2]
  rw [mul_assoc 4, ← mul_neg, show (4 : ℝ) * _ = (4 : ℕ) * _ from rfl, Real.exp_nat_mul, ← mul_pow, e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hf.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d₁)) (by positivity))

end NumberFieldEmbeddings_1
