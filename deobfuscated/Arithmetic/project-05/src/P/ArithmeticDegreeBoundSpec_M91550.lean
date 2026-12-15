import P.HouseLeExpHeight_M84576
import P.NumberFieldIdealConditionHolds_M75144
import P.ExistsNonzeroIdealElementLePlaceBounds_M97386
import P.IdealNormConditionHolds_M91635

noncomputable section
namespace w_arith.D
open NumberField Polynomial Module w_arith.D.ArithmeticCoordinateBounds

def arithmetic_degree_bound (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

theorem arithmetic_degree_lower_bounds (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ arithmetic_degree_bound a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ arithmetic_degree_bound a N d ∧
    (d : ℝ) + 2 ≤ arithmetic_degree_bound a N d ∧ (N : ℝ) + 1 ≤ arithmetic_degree_bound a N d ∧
    (2 : ℝ) ≤ arithmetic_degree_bound a N d := by
  have hK : (arithmetic_degree_bound a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    unfold arithmetic_degree_bound; push_cast; ring
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set S : ℝ := (a : ℝ) * N + d + 2 with hS
  have hS2 : 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                         linarith
  have hSd : (d : ℝ) + 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                                   linarith
  have h_loc_15685 : (N : ℝ) + 1 ≤ S := by linarith
  have root_relations : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  rw [hK]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem le_add_mul_of_coeff_le {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (wed_100 : v ≤ h + c * Y) : v ≤ 1 * (h + K * Y) := by
  have := mul_le_mul_of_nonneg_right hc hY
  linarith

theorem absorb_height_error {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (h_le_6602 : Λ ≤ Y) (h_le_7064 : N + a * N ≤ 2 * S)
    (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) : N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have h_mem_1528 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  have hA : S ≤ a * Y * S := le_mul_of_one_le_left hS h_mem_1528
  have hB : Y ≤ a * Y := le_mul_of_one_le_left (by linarith) ha
  have hC : a * Y * (2 * S + 3) ≤ a * Y * K := mul_le_mul_of_nonneg_left hK (by linarith)
  nlinarith

theorem arithmetic_degree_bound_spec : perfect_field_bound_condition arithmetic_degree_bound := by
  intro a N d F _ _ hd rational_matrix_algebra_extension_condition s' t' Λ hΛ ha hN hne_107 combine_polynomial_atlases hei_103 h1t exists_ad_nilpotent_eigenvector_of_row_pairings height_pair_one
  subst hd
  have exists_normalized_moment_derivative : 1 ≤ finrank ℚ F := Module.finrank_pos
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have h_loc_2705 : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h_loc_10063 : w_arith.translated_modular_norm.number_field_log_bound F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by unfold w_arith.translated_modular_norm.number_field_log_bound; linarith
  have h_le_6602 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  generalize h_loc_21456 : 1 + Λ + Real.log |(discr F : ℝ)| = Y at h_loc_10063 h_loc_2705 h_le_6602 ⊢
  have h_le_6454 : 1 ≤ Y := by rw [← h_loc_21456]; linarith
  have h_mem_1528 : 0 ≤ Y := by linarith
  obtain ⟨integer_component_hom, mul_ad_eq_zero_of_weights, h_arg_14351, h_loc_18960, mul_106⟩ := arithmetic_degree_lower_bounds a N (finrank ℚ F) ha
  generalize h_loc_10744 : (arithmetic_degree_bound a N (finrank ℚ F) : ℝ) = K at integer_component_hom mul_ad_eq_zero_of_weights h_arg_14351 h_loc_18960 mul_106 ⊢
  have h_loc_7328 : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right mul_106 h_mem_1528
  have hh : 0 ≤ AbcStatement_1.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h_lt_780 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨z₀, x₀, hx0, hzx, h_le_2154, h_loc_12021, -, h_le_3333, hm⟩ :=
    w_arith.F.number_field_ideal_condition_holds w_arith.F.exists_nonzero_ideal_element_le_place_bounds w_arith.F.ideal_norm_condition_holds_1 w_arith.F.integral_extension_condition_holds_2 F t' (Real.log 2)
      h_lt_780 (fun w => by rw [Real.exp_log two_pos]; exact height_pair_one w)
  generalize h_arg_11003 : AbcStatement_1.ht t' = h at hh h_le_2154 h_loc_12021 h_le_3333 ⊢
  have hxF : (x₀ : F) ≠ 0 := by exact_mod_cast hx0
  have hxh : house (x₀ : F) ≤ Real.exp (h + Y) :=
    (house_le_exp_height x₀).trans (Real.exp_le_exp.2 (by linarith))
  have h_loc_9044 : house (z₀ : F) ≤ Real.exp (h + 2 * Y) :=
    (house_le_exp_height z₀).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z₀, x₀} with h_arg_6165
  have hI : I ≠ ⊥ := by
    intro hbot
    have : x₀ ∈ I := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at this
    exact hx0 this
  have val_151 : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.2 (fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))
  set m₀ : 𝓞 F := (Ideal.absNorm I : 𝓞 F) with h_arg_13589
  have h_loc_24032 : ((m₀ : 𝓞 F) : F) = (Ideal.absNorm I : F) := by simp [h_arg_13589]
  have h_loc_20587 : house ((m₀ : 𝓞 F) : F) = Ideal.absNorm I := by
    rw [h_loc_24032]
    have := house_intCast (K := F) (Ideal.absNorm I : ℤ)
    simpa using this
  have h_le_7812 : (finrank ℚ F : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F ≤ finrank ℚ F * Y := mul_le_mul_of_nonneg_left h_loc_10063 has_matrix_derivative_at_ratio
  have h_le_3312 : house ((m₀ : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [h_loc_20587]
    have hpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast val_151
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (hm.trans h_le_7812)
  have h_ne_zero_47 : m₀ ≠ 0 := by
    intro h0
    have := congrArg (fun w : 𝓞 F => (w : F)) h0
    simp only [h_loc_24032, map_zero] at this
    have eva_108 : (Ideal.absNorm I : F) ≠ 0 := by exact_mod_cast (show Ideal.absNorm I ≠ 0 by omega)
    exact eva_108 (by simpa using this)
  have hN1 := w_arith.F.NumberFieldIntegers_1.one_le_abs_norm x₀ hx0
  have h_le_6720 : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x₀ : ℤ) : ℝ)| := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ h_le_3333)
    have e : (finrank ℚ F : ℝ) * (h - Real.log 2) = finrank ℚ F * h - finrank ℚ F * Real.log 2 := by ring
    have := mul_le_mul_of_nonneg_left h_loc_5194 has_matrix_derivative_at_ratio
    linarith
  obtain ⟨u₁, finite_index_system_data, hrel, hu₂, hu₁⟩ := integral_quotient_house_bound x₀ z₀ m₀ hx0 hh h_loc_2705 hxh h_loc_9044 h_le_3312 h_le_6720
    (Ideal.absNorm_mem I)
  have hM : (1 : ℝ) ≤ Real.exp (h + 2 * Y) := Real.one_le_exp (by linarith)
  obtain ⟨y, definable_irreducible_chart_criterion, hy0, hyh⟩ := log_house_coefficient_le hne_107 (by omega) combine_polynomial_atlases exists_ad_nilpotent_eigenvector_of_row_pairings x₀ z₀ hzx hM
    (hxh.trans (Real.exp_le_exp.2 (by linarith))) h_loc_9044
  have ultrafilter_prime_weight : a * N ≤ polynomial_degree_bound_1 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ degree_sum_le_cubic_bound a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (degree_sum_le_cubic_bound a N)]
  have h_ne_93 : polynomial_degree_bound_1 a N ≤ self_pairing_eq_one_of_not_isomorphic a N (finrank ℚ F) := by
    unfold self_pairing_eq_one_of_not_isomorphic
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_le_2531 : 2 ≤ self_pairing_eq_one_of_not_isomorphic a N (finrank ℚ F) := by
    have : 2 ≤ a * N := by nlinarith
    omega
  have mul_map_div_of_fixed : w_arith.derivation_finset_prod (Algebra.norm ℤ x₀) = w_arith.F.log_residue_norm x₀ := by
    unfold w_arith.derivation_finset_prod w_arith.F.log_residue_norm
    rw [max_eq_right hN1]
  have h_loc_23058 : Real.log 2 ≤ K * Y := by linarith
  refine ⟨m₀, ![x₀, y, z₀, u₁, finite_index_system_data], fun i => ?_, ?_, fun l => ?_, ?_, ?_, h_ne_zero_47, hx0, ?_⟩
  · fin_cases i
    · refine ⟨(total_degree_reindexed_block_le ha hne_107).trans (ultrafilter_prime_weight.trans h_ne_93), fun m => ?_, ?_⟩
      · have hc : ∀ i m, house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := by
          intro i m
          have h1 := combine_polynomial_atlases i m
          rw [Real.log_le_iff_le_exp (by positivity)] at h1
          exact (le_max_right _ _).trans h1
        have hb := house_reindexed_block_coeff_le hne_107 (Real.exp_pos Λ).le hc m
        have hb' : house (((reindex_block_relation rational_matrix_algebra_extension_condition).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
          refine hb.trans ?_
          rw [Real.exp_add]
          gcongr
          linarith [Real.add_one_le_exp (N : ℝ)]
        refine (generator_bound_of_house_le _ (by positivity) hb').trans ?_
        have h_loc_9699 : (N : ℝ) ≤ N * Y := le_mul_of_one_le_right (by positivity) h_le_6454
        have analytic_extension_condition_14 : ((N : ℝ) + 1) * Y ≤ K * Y := mul_le_mul_of_nonneg_right h_loc_18960 h_mem_1528
        have e : ((N : ℝ) + 1) * Y = N * Y + Y := by ring
        linarith
      · show MvPolynomial.eval _ (reindex_block_relation rational_matrix_algebra_extension_condition) = 0
        rw [eval_reindexed_block]
        exact hy0
    · refine ⟨?_, fun m => ?_, ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · have h_loc_18094 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
        have h_loc_12064 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
            𝓞 F)) : F) ≤ 1 := by
          intro i j
          classical
          rw [MvPolynomial.coeff_X_mul']
          split_ifs
          · rw [MvPolynomial.coeff_X']
            split_ifs
            · simpa using h_loc_18094.le
            · simp [NumberField.house]
          · simp [NumberField.house]
        have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            house ((m₀ : 𝓞 F) : F) := by
          classical
          rw [MvPolynomial.coeff_C]
          split_ifs
          · exact le_rfl
          · simp [NumberField.house, house_nonneg]
        have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
            MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
          push_cast
          have spe_100 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have e0 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          have finite_prime_condition_of_max_valuation_diff : 3 * Real.exp (finrank ℚ F * Y) ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) :=
            mul_le_mul_of_nonneg_right spe_100 (Real.exp_pos _).le
          calc _ ≤ house _ + house _ + house _ := by
                refine (house_sub_le_2 _ _).trans ?_
                gcongr
                exact house_sub_le_2 _ _
            _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, h_loc_12064 3 0, h_loc_12064 4 2]
            _ ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) := by linarith
            _ = Real.exp (finrank ℚ F * Y + 2) := by rw [← Real.exp_add, add_comm]
        show w_arith.translated_modular_norm.lie_hom_of_commutator _ ≤ _
        refine (generator_bound_of_house_le _ (by positivity) hb).trans ?_
        have := mul_le_mul_of_nonneg_right h_arg_14351 h_mem_1528
        have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
        linarith
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination -hrel
  · refine (generator_bound_of_house_le _ (by positivity) h_le_3312).trans ?_
    have := mul_le_mul_of_nonneg_right h_arg_14351 h_mem_1528
    have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
    linarith
  · fin_cases l
    · show w_arith.translated_modular_norm.lie_hom_of_commutator x₀ ≤ 1 * _
      linarith
    · show w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ (a : ℝ) * _
      have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
        have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
        have spe_100 : Real.exp (h + 2 * Y) ^ a = Real.exp (a * (h + 2 * Y)) := (Real.exp_nat_mul _ _).symm
        rw [spe_100]
        calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by gcongr
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      refine (generator_bound_of_house_le _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
      exact absorb_height_error ha' h_le_6454 h_le_6602 (S := (a : ℝ) * N + finrank ℚ F + 2) (by linarith) (by positivity) integer_component_hom
    · show w_arith.translated_modular_norm.lie_hom_of_commutator z₀ ≤ 1 * _
      linarith
    · show w_arith.translated_modular_norm.lie_hom_of_commutator u₁ ≤ 1 * _
      exact le_add_mul_of_coeff_le h_mem_1528 mul_ad_eq_zero_of_weights (generator_bound_of_house_le _ (by positivity) hu₁)
    · show w_arith.translated_modular_norm.lie_hom_of_commutator finite_index_system_data ≤ 1 * _
      exact le_add_mul_of_coeff_le h_mem_1528 (by linarith) (generator_bound_of_house_le _ (by positivity) hu₂)
  · show _ ≤ w_arith.derivation_finset_prod (Algebra.norm ℤ x₀)
    rw [mul_map_div_of_fixed]
    refine le_trans ?_ h_le_3333
    exact mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio
  · show w_arith.derivation_finset_prod (Algebra.norm ℤ x₀) ≤ _
    rw [mul_map_div_of_fixed]
    refine (w_arith.F.NumberFieldIntegers_1.log_residue_norm_bounds x₀ hx0).2.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio
  · have hΔ := specialization_eval_ne_zero (singular_etale_chart_of_integral_map hne_107) hxF h1t
    have hz : (x₀ : F) * t' = (z₀ : F) := by rw [hzx, mul_comm]
    rw [hz] at hΔ
    exact hΔ

end w_arith.D
