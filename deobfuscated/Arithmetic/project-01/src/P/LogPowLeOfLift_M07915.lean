import Mathlib
import P.LogProductRatioLeMatrixBound_M49818
import P.IntegralMulShiftBound_M05344

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.NumberRingIdeals

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E Height

noncomputable section

theorem sum_log_inverse_finite_place_le_height (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : F) : ∑ w ∈ S, Real.log (Core.finite_place_absolute_value w b)⁻¹ ≤ Height.logHeight₁ b := by
  have h := residue_matrix_condition_6.G.modular_finite_set_bound F (S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding) b
  rw [Finset.sum_map] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) h
  simp [Core.finite_place_absolute_value, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

theorem local_log_power_bound (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (b t : F)
    (T : ℕ) (hT : 1 ≤ T) (hb : b ≠ 0) (h : Core.finite_place_absolute_value w b ≤ Core.finite_place_absolute_value w t ^ T) :
    (T : ℝ) * Real.log (Core.finite_place_absolute_value w t)⁻¹ ≤ Real.log (Core.finite_place_absolute_value w b)⁻¹ := by
  have analytic_polynomial_condition_of_special_linear : 0 < Core.finite_place_absolute_value w b := AbsoluteValue.pos _ hb
  have exc_101 : 0 < Core.finite_place_absolute_value w t := by
    by_contra hc
    have h0 : Core.finite_place_absolute_value w t = 0 := le_antisymm (not_lt.mp hc) (AbsoluteValue.nonneg _ _)
    rw [h0, zero_pow (by omega)] at h
    linarith
  rw [Real.log_inv, Real.log_inv, mul_neg, neg_le_neg_iff, ← Real.log_pow]
  exact Real.log_le_log analytic_polynomial_condition_of_special_linear h


theorem extended_coordinates_fin_succ {F : Type} [Field F] (y q : Fin 5 → F) :
    Core.paired_coordinate_vector y q = extend_coordinates_1 (coordinate_combination y q) ∘ finSuccEquiv 10 := by
  funext k
  fin_cases k <;> rfl

theorem log_height_aeval_of_complexity_bound (F : Type) [Field F] [NumberField F] (x ξ : Fin 10 → F)
    (L : Fin 10 → MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : 1 ≤ B) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hN : ∀ i, coefficient_complexity (L i) ≤ B) (hξ : ∀ i, ξ i = aeval x (L i)) :
    logHeight (extend_coordinates_1 ξ) ≤ logHeight (extend_coordinates_1 x) + (Module.finrank ℚ F : ℝ) * Real.log B := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h_loc_18321 : ∀ v : InfinitePlace F,
      (⨆ o, v (extend_coordinates_1 ξ o)) ≤ (B : ℝ) * ⨆ o, v (extend_coordinates_1 x o) := by
    intro v
    have hM := NumberFieldHeights.one_le_extended_coordinate_sup (fun z => v z) (map_one v) x
    refine NumberFieldHeights.extended_sup_le (fun z => v z) (map_one v) ξ _
      (one_le_mul_of_one_le_of_one_le hB' hM) (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (coefficient_complexity (L i) : ℝ) * (⨆ o, v (extend_coordinates_1 x o)) ^ (L i).totalDegree :=
          NumberFieldHeights.infinite_place_aeval_le v.val (fun z => (NumberFieldHeights.infinite_place_int_cast v z).le) x _ hM
            (fun i => NumberFieldHeights.coordinate_le_extended_sup (fun z => v z) x i) (L i)
      _ ≤ (B : ℝ) * (⨆ o, v (extend_coordinates_1 x o)) ^ 1 := by
          gcongr
          · exact_mod_cast hN i
          · exact hL i
      _ = _ := by rw [pow_one]
  have h_loc_8976 : ∀ v : FinitePlace F, (⨆ o, v (extend_coordinates_1 ξ o)) ≤ ⨆ o, v (extend_coordinates_1 x o) := by
    intro v
    have hM := NumberFieldHeights.one_le_extended_coordinate_sup (fun z => v z) (map_one v) x
    refine NumberFieldHeights.extended_sup_le (fun z => v z) (map_one v) ξ _ hM (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (⨆ o, v (extend_coordinates_1 x o)) ^ (L i).totalDegree :=
          NumberFieldHeights.finite_place_aeval_le v.val (NumberFieldHeights.finite_place_nonarchimedean_1 v) (fun z => NumberFieldHeights.finite_place_int_cast_le_one_1 v z) x _ hM
            (fun i => NumberFieldHeights.coordinate_le_extended_sup (fun z => v z) x i) (L i)
      _ ≤ (⨆ o, v (extend_coordinates_1 x o)) ^ 1 := pow_le_pow_right₀ hM (hL i)
      _ = _ := pow_one _
  have h_lt_849 : (0 : ℝ) < B := by linarith
  have h_loc_3471 : mulHeight (extend_coordinates_1 ξ) ≤ (B : ℝ) ^ Module.finrank ℚ F * mulHeight (extend_coordinates_1 x) := by
    rw [NumberField.mulHeight_eq (NumberFieldHeights.extend_coordinates_ne_zero ξ),
      NumberField.mulHeight_eq (NumberFieldHeights.extend_coordinates_ne_zero x)]
    have hA : ∏ v : InfinitePlace F, (⨆ o, v (extend_coordinates_1 ξ o)) ^ v.mult ≤
        (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (extend_coordinates_1 x o)) ^ v.mult := by
      calc _ ≤ ∏ v : InfinitePlace F, ((B : ℝ) * ⨆ o, v (extend_coordinates_1 x o)) ^ v.mult := by
            apply Finset.prod_le_prod₀
            · intro v _
              exact pow_nonneg (zero_le_one.trans (NumberFieldHeights.one_le_extended_coordinate_sup (fun z => v z) (map_one v) ξ)) _
            · intro v _
              exact pow_le_pow_left₀
                (zero_le_one.trans (NumberFieldHeights.one_le_extended_coordinate_sup (fun z => v z) (map_one v) ξ)) (h_loc_18321 v) _
        _ = _ := by
            simp_rw [mul_pow]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    have hF : ∏ᶠ v : FinitePlace F, (⨆ o, v (extend_coordinates_1 ξ o)) ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (extend_coordinates_1 x o)) :=
      NumberFieldHeights.finprod_le_finprod_of_finite_support (fun v => NumberFieldHeights.one_le_extended_coordinate_sup (fun z => v z) (map_one v) ξ)
        h_loc_8976 (NumberFieldHeights.finite_support_extended_sup x)
    have h0 : 0 ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (extend_coordinates_1 ξ o)) :=
      finprod_nonneg (fun v => zero_le_one.trans (NumberFieldHeights.one_le_extended_coordinate_sup (fun z => v z) (map_one v) ξ))
    have h1 : 0 ≤ (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (extend_coordinates_1 x o)) ^ v.mult :=
      mul_nonneg (pow_nonneg h_lt_849.le _) (Finset.prod_nonneg fun v _ =>
        pow_nonneg (zero_le_one.trans (NumberFieldHeights.one_le_extended_coordinate_sup (fun z => v z) (map_one v) x)) _)
    calc _ ≤ _ := mul_le_mul hA hF h0 h1
      _ = _ := by ring
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight (extend_coordinates_1 ξ))
      ≤ Real.log ((B : ℝ) ^ Module.finrank ℚ F * mulHeight (extend_coordinates_1 x)) :=
        Real.log_le_log (mulHeight_pos _) h_loc_3471
    _ = _ := by
        rw [Real.log_mul (pow_pos h_lt_849 _).ne' (mulHeight_pos _).ne', Real.log_pow]
        ring

theorem total_degree_le_one_of_homogeneous (P : MvPolynomial (Fin 10) ℤ) (h : P.IsHomogeneous 1) :
    P.totalDegree ≤ 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · exact (h.totalDegree hP).le

theorem log_pow_le_of_lift (n : ℕ) : Real.log ((2 ^ n : ℕ) : ℝ) ≤ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end

end residue_matrix_condition_6.X.NumberRingIdeals

namespace residue_matrix_condition_6.X

open MvPolynomial NumberField IsDedekindDomain residue_matrix_condition_6.G residue_matrix_condition_6.E Height

theorem number_field_height_one_condition_1 : dedekind_valuation_condition_9 := by
  intro F _ _ y q ξ δ lam mu hLP homogeneous_pred K padic_field_derivation T' ThetaLevelHypotheses S hK1 h_le_6700 hD0 hT' exists_weighted_homogeneous_monic_relation h_loc_16694 eva_108 hS
  have h_loc_9470 : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have pol_110 : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_ne_zero_818 : ThetaLevelHypotheses ≠ 0 := by
    rintro rfl
    exact eva_108 (by simp)
  have h1 : (T' : ℝ) * ∑ w ∈ S, Real.log (Core.finite_place_absolute_value w (q 0 - y 0))⁻¹ ≤
      Height.logHeight₁ (aeval ξ ThetaLevelHypotheses) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun w hw => NumberRingIdeals.local_log_power_bound F w _ _ T' pol_110 eva_108 (hS w hw)).trans
      (NumberRingIdeals.sum_log_inverse_finite_place_le_height F S _)
  have h2 := residue_matrix_condition_6.G.modular_height_bound F (Fin 10) ThetaLevelHypotheses ξ
  have hnorm : Real.log (coefficient_complexity ThetaLevelHypotheses) ≤ (reindexed_weighted_element δ : ℝ) := by
    have h_loc_21736 := NumberFieldHeights.one_le_coeff_norm_of_ne_zero ThetaLevelHypotheses h_ne_zero_818
    calc Real.log (coefficient_complexity ThetaLevelHypotheses) ≤ Real.log ((2 ^ reindexed_weighted_element δ : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast h_loc_16694.2)
      _ ≤ _ := NumberRingIdeals.log_pow_le_of_lift _
  have hξ : ∀ i, ξ i = aeval (coordinate_combination y q) (mu i) := by
    intro i
    have h := congrArg (aeval ξ) (hLP.2.2.1 i)
    rw [aeval_X, aeval_bind₁] at h
    rw [show (fun j => aeval ξ (lam j)) = coordinate_combination y q from funext homogeneous_pred] at h
    exact h.symm
  have h3 := NumberRingIdeals.log_height_aeval_of_complexity_bound F (coordinate_combination y q) ξ mu (2 ^ (δ ^ 2)) Nat.one_le_two_pow
    (fun i => NumberRingIdeals.total_degree_le_one_of_homogeneous _ (hLP.2.1 i).1) (fun i => (hLP.2.1 i).2) hξ
  have wed_100 : Height.logHeight (Core.paired_coordinate_vector y q) = Height.logHeight (extend_coordinates_1 (coordinate_combination y q)) := by
    rw [NumberRingIdeals.extended_coordinates_fin_succ, logHeight_comp_equiv]
  have hδ1 : 1 ≤ δ := le_trans hK1 h_le_6700
  have h_loc_12512 : Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) ≤ (reindexed_weighted_element δ : ℝ) := by
    refine (NumberRingIdeals.log_pow_le_of_lift _).trans ?_
    have : δ ^ 2 ≤ reindexed_weighted_element δ := by
      unfold reindexed_weighted_element
      exact Nat.pow_le_pow_right hδ1 (by omega)
    exact_mod_cast this
  have h_loc_10580 := logHeight_nonneg (extend_coordinates_1 ξ)
  have h_loc_21288 : (ThetaLevelHypotheses.totalDegree : ℝ) ≤ padic_field_derivation := by exact_mod_cast exists_weighted_homogeneous_monic_relation
  set field_absolute_value := ∑ w ∈ S, Real.log (Core.finite_place_absolute_value w (q 0 - y 0))⁻¹ with hI0
  set H := Height.logHeight (Core.paired_coordinate_vector y q) with hH
  set d := (Module.finrank ℚ F : ℝ) with hd
  set h_loc_1304 := (reindexed_weighted_element δ : ℝ) with hΘ
  set hx := logHeight (extend_coordinates_1 ξ) with hhx
  set ArithmeticCompatibility := Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) with h_ne_zero_1086
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have h_loc_9630 : (1 : ℝ) ≤ padic_field_derivation := by exact_mod_cast hD0
  have h_loc_9244 : (T' : ℝ) = K * padic_field_derivation := by rw [hT']; push_cast; ring
  have h_le_3767 : 0 ≤ h_loc_1304 := Nat.cast_nonneg _
  have e1 : (ThetaLevelHypotheses.totalDegree : ℝ) * hx ≤ padic_field_derivation * hx := mul_le_mul_of_nonneg_right h_loc_21288 h_loc_10580
  have e2 : (padic_field_derivation : ℝ) * hx ≤ padic_field_derivation * (H + d * h_loc_1304) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : d * ArithmeticCompatibility ≤ d * h_loc_1304 := mul_le_mul_of_nonneg_left h_loc_12512 h_loc_9470.le
    linarith
  have spe_100 : d * Real.log (coefficient_complexity ThetaLevelHypotheses) ≤ d * h_loc_1304 := mul_le_mul_of_nonneg_left hnorm h_loc_9470.le
  have key : (K : ℝ) * padic_field_derivation * field_absolute_value ≤ padic_field_derivation * H + padic_field_derivation * (d * h_loc_1304) + d * h_loc_1304 := by
    rw [← h_loc_9244]
    linarith
  have finite_prime_condition_of_max_valuation_diff : (padic_field_derivation : ℝ) * (d * h_loc_1304) ≤ K * padic_field_derivation * (d * h_loc_1304) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have integral_polynomial_hypothesis_of_aux_conditions : d * h_loc_1304 ≤ K * padic_field_derivation * (d * h_loc_1304) := by
    have : (1 : ℝ) ≤ K * padic_field_derivation := by nlinarith
    nlinarith [mul_nonneg h_loc_9470.le h_le_3767]
  rw [← Finset.sum_div]
  have hK0 : (0 : ℝ) < K := by linarith
  have h_loc_9954 : (0 : ℝ) < padic_field_derivation := by linarith
  have hdiff : field_absolute_value / d - (H / d / K + 2 * h_loc_1304) =
      (K * padic_field_derivation * field_absolute_value - (padic_field_derivation * H + 2 * (K * padic_field_derivation * (d * h_loc_1304)))) / (d * K * padic_field_derivation) := by
    field_simp
  have : (K * padic_field_derivation * field_absolute_value - (padic_field_derivation * H + 2 * (K * padic_field_derivation * (d * h_loc_1304)))) / (d * K * padic_field_derivation) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

end residue_matrix_condition_6.X
