import P.HouseLeExpHeight_M90266
import P.LogAbsNormNonneg_M41860
import P.HouseLeOfForallInfinitePlace_M34463
import P.ModularSizeMulLe_M64882

noncomputable section

namespace ExplicitBounds_1.Curves_1

open NumberField Polynomial Module Ari_102 w_arith w_arith.D

def arithmetic_degree_bound (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

private theorem arithmetic_degree_lower_bounds (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ arithmetic_degree_bound a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ arithmetic_degree_bound a N d ∧
    (d : ℝ) + 2 ≤ arithmetic_degree_bound a N d ∧ (N : ℝ) + 1 ≤ arithmetic_degree_bound a N d ∧
    (2 : ℝ) ≤ arithmetic_degree_bound a N d := by
  have hN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left N.cast_nonneg (by exact_mod_cast ha)
  have h_mem_842 : (d : ℝ) + 2 ≤ a * N + d + 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have h_le_7064 : (N : ℝ) + 1 ≤ a * N + d + 2 := by linarith [d.cast_nonneg (α := ℝ)]
  have hK : (arithmetic_degree_bound a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    simp [arithmetic_degree_bound]
  rw [hK]
  generalize (a : ℝ) * N + d + 2 = S at h_mem_842 h_le_7064 ⊢
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hS : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem linear_bound_of_slope_le {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (wed_100 : v ≤ h + c * Y) :
    v ≤ 1 * (h + K * Y) := by
  nlinarith

private theorem absorb_height_terms {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (h_le_6602 : Λ ≤ Y)
    (h_le_7064 : N + a * N ≤ 2 * S) (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) :
    N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have h_le_8482 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ a * Y)]

private theorem quadratic_relation_total_degree_le {R : Type} [CommRing R] [Nontrivial R] (m : R) :
    (MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) R).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  all_goals exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem quadratic_relation_coeff_house_le {F : Type} [Field F] [NumberField F] (m : 𝓞 F)
    (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤
      house (m : F) + 2 := by
  have h_loc_12064 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X]
    split_ifs <;> simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤
      house (m : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs <;> simp [NumberField.house]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  push_cast
  refine (house_sub_le_2 _ _).trans ?_
  linarith [house_sub_le_2 (((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F)
    (((MvPolynomial.X 3 * MvPolynomial.X 0 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F),
    h_loc_12064 3 0, h_loc_12064 4 2]

theorem weighted_monic_degree_estimate :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N →
      WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition →
      (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
      MvPolynomial.eval ![1, t'] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 →
      (map_integral_polynomial rational_matrix_algebra_extension_condition).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 →
      (∀ w : InfinitePlace F, w t' ≤ 2) →
      ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
        (∀ i, (auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i).totalDegree ≤ polynomial_size_bound_by_degree a N d ∧
          (∀ m, Real.log (max 1 (house (((auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i).coeff m : 𝓞 F) : F))) ≤
            arithmetic_degree_bound a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
          MvPolynomial.eval z (auxiliary_polynomial_pair rational_matrix_algebra_extension_condition m0 i) = 0) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤
          arithmetic_degree_bound a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
          weight_vector a l *
            (AbcStatement_1.ht t' + arithmetic_degree_bound a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
        (d : ℝ) *
            (AbcStatement_1.ht t' - arithmetic_degree_bound a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤
          w_arith.derivation_finset_prod (Algebra.norm ℤ (z 0)) ∧
        w_arith.derivation_finset_prod (Algebra.norm ℤ (z 0)) ≤
          (d : ℝ) *
            (AbcStatement_1.ht t' + arithmetic_degree_bound a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
          (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 := by
  intro a N d F _ _ hd rational_matrix_algebra_extension_condition s' t' Λ hΛ ha hN hG hc _ h₁ exists_ad_nilpotent_eigenvector_of_row_pairings ht
  subst hd
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := (finrank ℚ F).cast_nonneg
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h_loc_10063 : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h_le_6602 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h_le_8600 : translated_modular_norm.number_field_log_bound F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by
    unfold translated_modular_norm.number_field_log_bound; linarith
  generalize 1 + Λ + Real.log |(discr F : ℝ)| = Y at h_loc_10063 h_le_6602 h_le_8600 ⊢
  have hY : 1 ≤ Y := by linarith
  obtain ⟨integer_component_hom, mul_ad_eq_zero_of_weights, h_arg_14351, h_loc_18960, mul_106⟩ := arithmetic_degree_lower_bounds a N (finrank ℚ F) ha
  generalize (arithmetic_degree_bound a N (finrank ℚ F) : ℝ) = K at integer_component_hom mul_ad_eq_zero_of_weights h_arg_14351 h_loc_18960 mul_106 ⊢
  have h_loc_7328 : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right mul_106 (by linarith)
  have h_le_1250 : (finrank ℚ F + 2) * Y ≤ K * Y := mul_le_mul_of_nonneg_right h_arg_14351 (by linarith)
  have hh : 0 ≤ AbcStatement_1.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨z, x, hx, hzx, h_le_2154, h_loc_12021, -, h_le_3333, hm⟩ :=
    NumberFieldIdeals_2.translated_height_bound t'
      (Real.log 2) (Real.log_nonneg one_le_two) (fun w => by rw [Real.exp_log two_pos]; exact ht w)
  generalize AbcStatement_1.ht t' = h at hh h_le_2154 h_loc_12021 h_le_3333 ⊢
  have hxh : house (x : F) ≤ Real.exp (h + Y) :=
    (house_le_exp_height x).trans (Real.exp_le_exp.2 (by linarith))
  have h_loc_9044 : house (z : F) ≤ Real.exp (h + 2 * Y) :=
    (house_le_exp_height z).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z, x}
  have hI : Ideal.absNorm I ≠ 0 := fun h0 =>
    hx <| (Ideal.mem_bot).1 <| Ideal.absNorm_eq_zero_iff.1 h0 ▸ Ideal.subset_span (by simp)
  have hm₀ : house ((Ideal.absNorm I : 𝓞 F) : F) = Ideal.absNorm I := by
    simpa using house_intCast (K := F) (Ideal.absNorm I : ℤ)
  have h_le_3312 : house ((Ideal.absNorm I : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hm₀, ← Real.exp_log (by positivity : (0 : ℝ) < Ideal.absNorm I)]
    exact Real.exp_le_exp.2 (hm.trans (mul_le_mul_of_nonneg_left h_le_8600 has_matrix_derivative_at_ratio))
  have hN1 := NumberFieldNorm_2.absolute_norm_at_least_one hx
  have h_le_6720 : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log (one_pos.trans_le hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ h_le_3333)
    nlinarith [mul_le_mul_of_nonneg_left h_loc_5194 has_matrix_derivative_at_ratio]
  obtain ⟨u₁, finite_index_system_data, hrel, hu₂, hu₁⟩ :=
    integral_quotient_house_bound x z _ hx hh h_loc_10063 hxh h_loc_9044 h_le_3312 h_le_6720 (Ideal.absNorm_mem I)
  obtain ⟨y, -, hy0, hyh⟩ := log_house_coefficient_le hG (by omega) hc exists_ad_nilpotent_eigenvector_of_row_pairings x z hzx
    (Real.one_le_exp (by linarith)) (hxh.trans (Real.exp_le_exp.2 (by linarith))) h_loc_9044
  have h_ne_93 : a * N ≤ polynomial_size_bound_by_degree a N (finrank ℚ F) := by
    have : a * N ≤ augmented_bidegree_bound a N := by
      unfold augmented_bidegree_bound
      nlinarith [Nat.zero_le (bidegree_bound a N), Nat.le_mul_of_pos_right (a * N) (by positivity :
        0 < a * N ^ 3)]
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h_le_2531 : 2 ≤ polynomial_size_bound_by_degree a N (finrank ℚ F) := le_trans (by nlinarith) h_ne_93
  have mul_map_div_of_fixed : w_arith.derivation_finset_prod (Algebra.norm ℤ x) = NumberFieldIdeals_2.log_residue_norm x := by
    rw [w_arith.derivation_finset_prod, NumberFieldIdeals_2.log_residue_norm, max_eq_right hN1]
  have h_loc_20888 : ∀ i m, house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hc i m))
  refine ⟨Ideal.absNorm I, ![x, y, z, u₁, finite_index_system_data], fun i => ?_, ?_, fun l => ?_, ?_, ?_,
    by exact_mod_cast hI, hx, ?_⟩
  · fin_cases i
    · refine ⟨(total_degree_reindexed_block_le ha hG).trans h_ne_93,
        fun m => ?_, by simpa [auxiliary_polynomial_pair, eval_reindexed_block]⟩
      have hb : house (((expand_to_five_variables rational_matrix_algebra_extension_condition).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
        refine (house_reindexed_block_coeff_le hG (Real.exp_pos Λ).le h_loc_20888 m).trans ?_
        rw [Real.exp_add]
        gcongr
        linarith [Real.add_one_le_exp (N : ℝ)]
      refine (generator_bound_of_house_le _ (by positivity) hb).trans ?_
      linarith [mul_le_mul_of_nonneg_right h_loc_18960 (by linarith : 0 ≤ Y),
        le_mul_of_one_le_right N.cast_nonneg hY]
    · refine ⟨(quadratic_relation_total_degree_le _).trans (by omega), fun m => ?_, ?_⟩
      · have hb : house (((auxiliary_polynomial_pair rational_matrix_algebra_extension_condition (Ideal.absNorm I : 𝓞 F) 1).coeff m : 𝓞 F) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          refine (quadratic_relation_coeff_house_le _ m).trans ?_
          have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have h1 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          rw [Real.exp_add]
          linarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ Real.exp (finrank ℚ F * Y))]
        refine (generator_bound_of_house_le _ (by positivity) hb).trans ?_
        linarith
      · simp [auxiliary_polynomial_pair]
        linear_combination -hrel
  · refine (generator_bound_of_house_le _ (by positivity) h_le_3312).trans ?_
    linarith
  · fin_cases l
    · change translated_modular_norm.lie_hom_of_commutator x ≤ 1 * _
      linarith
    · change translated_modular_norm.lie_hom_of_commutator y ≤ (a : ℝ) * _
      have hb : house (y : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        rw [← Real.exp_nat_mul]
        calc (N : ℝ) * ((a * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by
              gcongr
              · linarith [Real.add_one_le_exp (N : ℝ)]
              · exact Real.add_one_le_exp _
          _ = _ := by simp only [← Real.exp_add]; ring_nf
      refine (generator_bound_of_house_le _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact absorb_height_terms ha' hY h_le_6602 (S := (a : ℝ) * N + finrank ℚ F + 2)
        (by nlinarith) (by positivity) integer_component_hom
    · change translated_modular_norm.lie_hom_of_commutator z ≤ 1 * _
      linarith
    · exact linear_bound_of_slope_le (by linarith) mul_ad_eq_zero_of_weights (generator_bound_of_house_le _ (by positivity) hu₁)
    · exact linear_bound_of_slope_le (by linarith) (by linarith) (generator_bound_of_house_le _ (by positivity) hu₂)
  · change _ ≤ w_arith.derivation_finset_prod (Algebra.norm ℤ x)
    rw [mul_map_div_of_fixed]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio) h_le_3333
  · change w_arith.derivation_finset_prod (Algebra.norm ℤ x) ≤ _
    rw [mul_map_div_of_fixed]
    exact (NumberFieldIdeals_2.norm_le_finrank_mul x hx).2.trans
      (mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio)
  · simpa [hzx, mul_comm] using specialization_eval_ne_zero (singular_etale_chart_of_integral_map hG) (by exact_mod_cast hx) h₁

end ExplicitBounds_1.Curves_1
