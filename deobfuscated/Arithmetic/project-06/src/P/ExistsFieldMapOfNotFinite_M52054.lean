import P.DerivedDegreeBound_M63155
import P.AuxiliaryQuadraticEstimate_M86733

namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm w_arith.D.ArithmeticCoordinateBounds

private lemma linear_le_recursive_degree_bound (a N : ℕ) : (64 : ℝ) * (a + N + 2) ≤ ternary_function_degree_bound a N := by
  have h : 64 * (a + N + 2) ≤ ternary_function_degree_bound a N := by
    unfold ternary_function_degree_bound
    have := Nat.le_self_pow (by norm_num : 8 ≠ 0) (a + N + 2)
    omega
  exact_mod_cast h

private lemma scaled_height_inequalities {a N : ℕ} {Λ E h K : ℝ} (ha : 1 ≤ a) (hΛ : 0 ≤ Λ) (hE : 1 ≤ E)
    (hK : 64 * ((a : ℝ) + N + 2) ≤ K) :
    4 * E + 2 ≤ K * (Λ + E) ∧ (N : ℝ) + Λ ≤ K * (Λ + E) ∧ Real.log 2 ≤ K * (Λ + E) ∧
      (N : ℝ) + a * N + Λ + a * (h + 2 * E + 1) ≤ a * (h + K * (Λ + E)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_le_7032 : 64 ≤ K := by linarith
  have hKN : 2 * (N : ℝ) + 3 ≤ K := by linarith
  have h_loc_1907 : 64 * E ≤ K * E := mul_le_mul_of_nonneg_right h_le_7032 (by linarith)
  have h_le_72 : Λ ≤ K * Λ := le_mul_of_one_le_left hΛ (by linarith)
  have hK1 : K ≤ K * E := le_mul_of_one_le_right (by linarith) hE
  have lambda_eq_neg_smul_inverse : K * (Λ + E) = K * Λ + K * E := by ring
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have s1 : (a : ℝ) * (2 * N + 3) * E ≤ a * K * E := by
    have := mul_le_mul_of_nonneg_left hKN (by linarith : (0 : ℝ) ≤ a)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have s2 : Λ ≤ a * K * Λ := le_mul_of_one_le_left hΛ (by nlinarith)
  have mul_vec_eq_zero_of_det_ne_zero : (N : ℝ) ≤ a * N := le_mul_of_one_le_left lie_103 ha'
  have determinant_product_equations_of_pos : (a : ℝ) * N ≤ a * N * E := le_mul_of_one_le_right (by positivity) hE
  have det_102 : (a : ℝ) ≤ a * E := le_mul_of_one_le_right (by linarith) hE
  have e1 : (a : ℝ) * (h + K * (Λ + E)) = a * h + a * K * Λ + a * K * E := by ring
  have e2 : (a : ℝ) * (2 * N + 3) * E = 2 * (a * N * E) + 2 * (a * E) + a * E := by ring
  rw [e1]
  linarith

theorem exists_field_map_of_not_finite : WeierstrassLevelStructure ternary_function_degree_bound := by
  intro a N F _ _ G s t Λ ha hN hG h1t exists_ad_nilpotent_eigenvector_of_row_pairings height_pair_one
  obtain ⟨x, z, hx0, hz, hxw, hnx, hI⟩ := exists_balanced_integral_coordinates t height_pair_one
  obtain ⟨m₀, u₁, finite_index_system_data, hm0, hrel, h_loc_24055⟩ := exists_small_nonzero_linear_combination x z hx0 hI
  have log_height_linear_family : 0 ≤ AbcStatement_1.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have number_field_polynomial_4 : 1 ≤ logarithmic_field_height F := one_le_logarithmic_field_height
  obtain ⟨h_le_2154, h_loc_12021, hlm, h_arg_7593, h_arg_7798⟩ := integral_coordinates_height_estimate t height_pair_one two_le_degree_exponential_bound log_height_linear_family number_field_polynomial_4 degree_bound_le_exp_height
    x z m₀ u₁ finite_index_system_data hz hxw h_loc_24055 hrel
  have hM : (1 : ℝ) ≤ Real.exp (AbcStatement_1.ht t + 2 * logarithmic_field_height F + 1) := Real.one_le_exp (by linarith)
  have h_loc_19113 : house (x : F) ≤ Real.exp (AbcStatement_1.ht t + 2 * logarithmic_field_height F + 1) :=
    (house_le_exp_height x).trans (Real.exp_le_exp.2 (by linarith))
  have h_le_8236 : house (z : F) ≤ Real.exp (AbcStatement_1.ht t + 2 * logarithmic_field_height F + 1) :=
    (house_le_exp_height z).trans (Real.exp_le_exp.2 h_loc_12021)
  obtain ⟨y, -, hy0, hyh⟩ := log_house_coefficient_le hG.form (by omega) hG.size exists_ad_nilpotent_eigenvector_of_row_pairings x z hz hM h_loc_19113 h_le_8236
  have h_loc_8379 := log_house_le_of_house_bound y hG.nonneg (by linarith) hyh
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := scaled_height_inequalities (h := AbcStatement_1.ht t) ha hG.nonneg number_field_polynomial_4 (linear_le_recursive_degree_bound a N)
  have ultrafilter_prime_weight : a * N ≤ polynomial_degree_bound_1 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ degree_sum_le_cubic_bound a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (degree_sum_le_cubic_bound a N)]
  have valuation_condition_of_analytic_hypotheses : 2 ≤ polynomial_degree_bound_1 a N := by
    have : 2 ≤ a * N := by nlinarith
    omega
  refine ⟨m₀, ![x, y, z, u₁, finite_index_system_data], ⟨fun i => ?_, by linarith, fun l => ?_, ?_, ⟨hm0, hx0⟩, ?_⟩⟩
  · fin_cases i
    · refine ⟨(total_degree_reindexed_block_le ha hG.form).trans ultrafilter_prime_weight,
        fun m => (log_house_reindex_block_coeff_le hG.form hG.nonneg hG.size m).trans mul_106, ?_⟩
      show MvPolynomial.eval _ (reindex_block_relation G) = 0
      rw [eval_reindexed_block]
      exact hy0
    · refine ⟨?_, fun m => (log_house_bilinear_relation_coeff_le m₀ m).trans (by linarith), ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination hrel
  · fin_cases l
    · show lie_hom_of_commutator x ≤ 1 * _
      linarith
    · show lie_hom_of_commutator y ≤ (a : ℝ) * _
      linarith
    · show lie_hom_of_commutator z ≤ 1 * _
      linarith
    · show lie_hom_of_commutator u₁ ≤ 1 * _
      linarith
    · show lie_hom_of_commutator finite_index_system_data ≤ 1 * _
      linarith
  · show _ ≤ log_residue_norm x
    linarith
  · have hΔ := specialization_eval_ne_zero (singular_etale_chart_of_integral_map hG.form) (by exact_mod_cast hx0 : (x : F) ≠ 0) h1t
    have hz' : (x : F) * t = (z : F) := by rw [hz, mul_comm]
    rw [hz'] at hΔ
    exact hΔ

end w_arith.AllDegreesForm_1
