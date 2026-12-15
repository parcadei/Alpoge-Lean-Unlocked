import P.CommonValuationCriteria_M26430

namespace w_arith.IntermediateFieldIndependence_2

namespace ArithmeticResidues_1

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_eq_exp_neg_order (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le
  simp only [P.R.zero_mem, ↓reduceIte]
  unfold Place_1.valuation_index
  rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
  rfl

theorem pole_order_interpolation_bound (hc : Bou_101) [IsCurveFunctionField k F] [CharZero k] (P : Place_1 k F) (z f : F)
    (D : Derivation k F F) (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (hDz : D z = 1) (hDf : D f ≠ 0)
    (hn : P.valuation_pow_degree_le_of_total_degree_le f ≠ 0) (hf : f ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le (D f) = P.valuation_pow_degree_le_of_total_degree_le f - 1 := by
  have h1 : P.valuation_pow_degree_le_of_total_degree_le (1 : F) = 0 := by simpa using hc.field_algebra_condition k F P 1 one_ne_zero
  have hc1 : P.exists_nonzero_coeff_expansion z 0 1 = 1 :=
    (hc.finite_field_data_2 k F P z 1 0 0 1 (fun _ => 1) hz (Or.inl rfl) zero_le_one
      (by rw [show Finset.Ico (0 : ℤ) 1 = {0} by ext; simp; omega]; simp)).2 0 (by simp)
  have has_deriv_at_radial_eval := (hc.field_finset_condition k F P z (D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 f
  simp only [Derivation.restrictScalars_apply, hDz, h1, Derivation.zero_apply, zero_add] at has_deriv_at_radial_eval
  have hei_109 : ∀ i < P.valuation_pow_degree_le_of_total_degree_le f - 1, P.exists_nonzero_coeff_expansion z i (D f) = 0 := by
    intro i hi
    rw [has_deriv_at_radial_eval i, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have htop : P.exists_nonzero_coeff_expansion z (P.valuation_pow_degree_le_of_total_degree_le f - 1) (D f) ≠ 0 := by
    rw [has_deriv_at_radial_eval, show P.valuation_pow_degree_le_of_total_degree_le f - 1 + 1 - P.valuation_pow_degree_le_of_total_degree_le f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
      hc1, show P.valuation_pow_degree_le_of_total_degree_le f - 1 - 0 + 1 = P.valuation_pow_degree_le_of_total_degree_le f by ring, one_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (hc.field_algebra_condition_21 k F P z f hz hf).2
  obtain ⟨hlt, eva_108⟩ := hc.field_algebra_condition_21 k F P z (D f) hz hDf
  rcases lt_trichotomy (P.valuation_pow_degree_le_of_total_degree_le (D f)) (P.valuation_pow_degree_le_of_total_degree_le f - 1) with h | h | h
  · exact absurd (hei_109 _ h) eva_108
  · exact h
  · exact absurd (hlt _ h) htop

theorem canonical_order_of_nonzero_order (hc : Bou_101) [IsCurveFunctionField k F] [CharZero k] (X : Frame k F) (P : Place_1 k F) (f : F)
    (hf : X.D f = 1) (hn : P.valuation_pow_degree_le_of_total_degree_le f ≠ 0) : X.K P = P.valuation_pow_degree_le_of_total_degree_le f - 1 := by
  obtain ⟨z, hz⟩ := hc.algebraic_extension_condition_3 k F P
  have bounded_integral_weighted_coeff : ∀ c : k, z ≠ algebraMap k F c := by
    rintro c rfl
    by_cases h0 : c = 0
    · rw [h0, map_zero, valuation_eq_exp_neg_order] at hz
      exact zero_ne_one hz
    · rw [hc.field_algebra_condition k F P c h0] at hz
      exact zero_ne_one hz
  obtain ⟨D', hD'⟩ := hc.continuous_polynomial_eq k F z bounded_integral_weighted_coeff
  have height_bound_prod : X.D z * D' f = 1 := by
    have := congrArg (fun E : Derivation k F F => E f) (hc.field_algebra_condition_10 k F D' X.D z hD')
    simpa [hf, Derivation.smul_apply] using this.symm
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hmul := hc.intermediate_field_polynomial_condition_holds_6 k F P _ _ (left_ne_zero_of_mul_eq_one height_bound_prod)
    (right_ne_zero_of_mul_eq_one height_bound_prod)
  rw [height_bound_prod, show P.valuation_pow_degree_le_of_total_degree_le (1 : F) = 0 by simpa using hc.field_algebra_condition k F P 1 one_ne_zero] at hmul
  have hd := pole_order_interpolation_bound hc P z f D' hz hD' (right_ne_zero_of_mul_eq_one height_bound_prod) hn eq_zero_of_rat_mul_integral
  rw [hc.field_extension_condition_11 k F X P z hz]
  omega

end ArithmeticResidues_1

open IntermediateField ArithmeticResidues_1

theorem frame_index_map : valued_field_tower_of_restriction := by
  intro hc hR _ L Ω _ _ _ t hb N π hπ X hX b
  have := hb.char
  have : IsCurveFunctionField L N.1 := (hR L Ω t hb N).1
  obtain ⟨-, -, h_loc_11950⟩ := hπ
  have key : ∀ c : L, eta_100 (b.1 (t - algebraMap L Ω c)) ≠ 0 →
      eta_100 (b.1 (t - algebraMap L Ω c)) = (X.K (π b) + 1) * b.exists_adjoin_coeffs_of_valuation_cover N := by
    intro c eva_108
    have hcoe : ((X.x - algebraMap L N.1 c : N.1) : Ω) = t - algebraMap L Ω c := by
      show (X.x : Ω) - algebraMap L Ω c = t - algebraMap L Ω c
      exact congrArg (· - algebraMap L Ω c) hX
    rw [← hcoe, h_loc_11950 b] at eva_108 ⊢
    have hn : (π b).valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap L N.1 c) ≠ 0 := by
      intro h
      rw [h] at eva_108
      simp at eva_108
    rw [canonical_order_of_nonzero_order hc X (π b) _ (by simp [X.hD]) hn]
    push_cast
    ring
  rcases b.2.2 with h | ⟨c, hc'⟩
  · have := key 0 (by simp [h])
    simp only [map_zero, sub_zero, h] at this
    rw [h, min_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    linarith
  · have := key c (by rw [hc']; norm_num)
    rw [hc'] at this
    have h_le_3549 : b.1 (t - algebraMap L Ω c) ≤ 1 := by
      by_contra hgt
      have : 0 < Real.log (b.1 (t - algebraMap L Ω c)) :=
        Real.log_pos (by exact_mod_cast not_le.mp hgt)
      simp only [eta_100] at hc'
      linarith
    have hcle : b.1 (algebraMap L Ω c) ≤ 1 := by
      by_cases h0 : c = 0
      · simp [h0]
      · rw [b.2.1 c h0]
    have hle : b.1 t ≤ 1 := by
      exact (congrArg b.1 (sub_add_cancel t (algebraMap L Ω c)).symm).le.trans
        ((b.1.map_add _ _).trans (max_le h_le_3549 hcle))
    have hlg : 0 ≤ eta_100 (b.1 t) := by
      simp only [eta_100, neg_nonneg]
      exact Real.log_nonpos (NNReal.coe_nonneg _) (by exact_mod_cast hle)
    rw [min_eq_left hlg]
    linarith

end w_arith.IntermediateFieldIndependence_2
