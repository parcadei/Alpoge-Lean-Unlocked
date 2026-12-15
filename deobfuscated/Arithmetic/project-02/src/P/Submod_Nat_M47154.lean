import P.CoefficientBoundOfAlgebraicIndependenc_M22060

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.FiniteScaleParameters

open Module

theorem first : field_degree_condition_of_degree_two := by
  intro hW K W N _ _ _ _ _ Z int_109 A hA η hη
  have : Module.Finite K W := int_109.fin
  obtain ⟨C, analytic_geometry, hC⟩ := hW K W N Z int_109 (finrank K W)
  set n : ℝ := (finrank K W : ℝ) with hn
  have form_nonneg_of_mem : 0 ≤ n := Nat.cast_nonneg _
  have scaled_minor_nonneg : ∀ A' A'' : Submodule K W, A' ≤ A'' → 0 ≤ exi_111 A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_mono h
    simp only [exi_111]; linarith
  have h_loc_23787 : ∀ A' A'' : Submodule K W, A' < A'' → 1 ≤ exi_111 A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) + 1 ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_lt_finrank_of_lt h
    simp only [exi_111]; linarith
  have algebraic_of_affine_coordinates : ∀ A' A'' : Submodule K W, exi_111 A' A'' ≤ n := by
    intro A' A''
    have h1 : (finrank K A'' : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast Submodule.finrank_le A''
    have h2 : (0 : ℝ) ≤ finrank K A' := Nat.cast_nonneg _
    simp only [exi_111]; linarith
  have h_loc_1750 : ∀ A' : Submodule K W, exi_111 A' A' = 0 := by intro A'; simp [exi_111]
  have h_loc_21742 : ∀ A' : Submodule K W, coefficient_bound_of_algebraic_independence Z 0 A' A' = 0 := by intro A'; simp [coefficient_bound_of_algebraic_independence]
  have valuation_control_of_series_evaluation : ∀ A' A'' : Submodule K W,
      coefficient_bound_of_algebraic_independence Z 0 A' A'' = Z.B Z.H (Z.c A'') - Z.B Z.H (Z.c A') := by
    intro A' A''; simp [coefficient_bound_of_algebraic_independence, map_sub]
  set d : ℝ := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c A) with hd
  have has_matrix_derivative_at_ratio : 0 ≤ d := by have := int_109.pos A; linarith
  have index_le_of_coeff_not_dvd : ∀ A'', coefficient_bound_of_algebraic_independence Z 0 A A'' ≤ d := by
    intro A''; rw [valuation_control_of_series_evaluation]; have := int_109.pos A''; linarith
  set S : Set ℝ := (fun A'' => coefficient_bound_of_algebraic_independence Z 0 A A'' / exi_111 A A'') '' {A'' | A < A''} with hS
  have h_ne_13 : A < ⊤ := lt_top_iff_ne_top.mpr hA
  have h_loc_22759 : S.Nonempty := ⟨_, ⊤, h_ne_13, rfl⟩
  have h_loc_3799 : BddAbove S := by
    refine ⟨d, ?_⟩
    rintro x ⟨A'', h_loc_22028, rfl⟩
    have h1 := h_loc_23787 A A'' h_loc_22028
    rw [div_le_iff₀ (by linarith)]
    have := index_le_of_coeff_not_dvd A''
    nlinarith
  set μs := sSup S with hμs
  have h_le_690 : 0 ≤ μs := by
    have h1 : coefficient_bound_of_algebraic_independence Z 0 A ⊤ / exi_111 A ⊤ ∈ S := ⟨⊤, h_ne_13, rfl⟩
    have h2 := le_csSup h_loc_3799 h1
    have h3 : 0 ≤ coefficient_bound_of_algebraic_independence Z 0 A ⊤ / exi_111 A ⊤ := by
      apply div_nonneg
      · rw [valuation_control_of_series_evaluation]; exact has_matrix_derivative_at_ratio
      · exact scaled_minor_nonneg A ⊤ le_top
    linarith
  have szp_100 : ∀ A'', A ≤ A'' → coefficient_bound_of_algebraic_independence Z 0 A A'' ≤ μs * exi_111 A A'' := by
    intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [h_loc_21742, h_loc_1750]; simp
    · have h1 : coefficient_bound_of_algebraic_independence Z 0 A A'' / exi_111 A A'' ∈ S := ⟨A'', h', rfl⟩
      have h2 := le_csSup h_loc_3799 h1
      have h3 := h_loc_23787 A A'' h'
      exact (div_le_iff₀ (by linarith)).mp h2
  set η' : ℝ := min (η / (n + 1)) (min 1 (η / (C * n ^ 4 + 1))) with complex_coordinates
  have h_le_1542 : 0 ≤ C * n ^ 4 := by positivity
  have h_lt_329 : 0 < η' := by
    simp only [complex_coordinates, lt_min_iff]
    refine ⟨by positivity, by norm_num, by positivity⟩
  have h_le_4479 : η' * (n + 1) ≤ η := by
    have : η' ≤ η / (n + 1) := min_le_left _ _
    rwa [le_div_iff₀ (by linarith)] at this
  have h_le_4433 : η' ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h_le_628 : η' * (C * n ^ 4 + 1) ≤ η := by
    have : η' ≤ η / (C * n ^ 4 + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have h_le_6200 : η' ≤ η := by nlinarith
  obtain ⟨x, ⟨A₁, hA₁, rfl⟩, hx⟩ :=
    exists_lt_of_lt_csSup h_loc_22759 (show μs - η' < μs by linarith)
  have hr1 := h_loc_23787 A A₁ hA₁
  set μ := coefficient_bound_of_algebraic_independence Z 0 A A₁ / exi_111 A A₁ with hμ
  have hx' : μs - η' < μ := hx
  have h_loc_1291 : coefficient_bound_of_algebraic_independence Z 0 A A₁ = μ * exi_111 A A₁ := by
    rw [hμ, div_mul_cancel₀]; linarith
  have h_le_122 : μ ≤ μs := by
    have := szp_100 A₁ hA₁.le
    rw [hμ, div_le_iff₀ (by linarith)]; exact this
  refine ⟨A₁, μ, hA₁, h_loc_1291, by linarith, ?_, ?_, ?_⟩
  · intro A'' h
    have h1 := szp_100 A'' h
    have h2 := scaled_minor_nonneg A A'' h
    nlinarith
  · intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [h_loc_21742, h_loc_1750]; simp
    · have h_loc_22028 : A ≤ A'' := le_trans hA₁.le h
      have h1 := szp_100 A'' h_loc_22028
      have h2 : coefficient_bound_of_algebraic_independence Z 0 A₁ A'' = coefficient_bound_of_algebraic_independence Z 0 A A'' - coefficient_bound_of_algebraic_independence Z 0 A A₁ := by
        rw [valuation_control_of_series_evaluation, valuation_control_of_series_evaluation, valuation_control_of_series_evaluation]; ring
      have h3 : exi_111 A₁ A'' = exi_111 A A'' - exi_111 A A₁ := by simp only [exi_111]; ring
      have h4 := h_loc_23787 A₁ A'' h'
      have h5 := algebraic_of_affine_coordinates A A₁
      rw [h2, h_loc_1291]
      have abv_100 : (μs - μ) * exi_111 A A₁ ≤ η' * n := by
        apply mul_le_mul (by linarith) h5 (by linarith) h_lt_329.le
      have h7 : (η - η') * 1 ≤ (η - η') * exi_111 A₁ A'' :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have h_loc_9582 : (η - η') * exi_111 A₁ A'' ≤ (μ + η - μs) * exi_111 A₁ A'' :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h_loc_102 : μs * exi_111 A A'' = μs * exi_111 A₁ A'' + μs * exi_111 A A₁ := by rw [h3]; ring
      nlinarith
  · have h_loc_16081 : ∀ A'', A ≤ A'' → A'' ≤ A₁ →
        exi_111 A A₁ * coefficient_bound_of_algebraic_independence Z 0 A A'' ≤ exi_111 A A'' * coefficient_bound_of_algebraic_independence Z 0 A A₁ + η' * n ^ 2 := by
      intro A'' h1 h2
      have g1 := szp_100 A'' h1
      have g2 := scaled_minor_nonneg A A'' h1
      have lift_compatibility_of_intertwining := algebraic_of_affine_coordinates A A''
      have level_subgroup_of_matrix_and_polynomial := algebraic_of_affine_coordinates A A₁
      have polynomial_bound_of_joint_filtration : exi_111 A A₁ * coefficient_bound_of_algebraic_independence Z 0 A A'' ≤ exi_111 A A₁ * (μs * exi_111 A A'') :=
        mul_le_mul_of_nonneg_left g1 (by linarith)
      have determinant_bounds_of_local_subgroups : μs * exi_111 A A₁ ≤ coefficient_bound_of_algebraic_independence Z 0 A A₁ + η' * exi_111 A A₁ := by
        rw [h_loc_1291]; nlinarith
      have continuous_polynomial_of_lie_reduction : exi_111 A A'' * (μs * exi_111 A A₁) ≤ exi_111 A A'' * (coefficient_bound_of_algebraic_independence Z 0 A A₁ + η' * exi_111 A A₁) :=
        mul_le_mul_of_nonneg_left determinant_bounds_of_local_subgroups g2
      have matrix_bound_of_auxiliary_estimates : exi_111 A A'' * exi_111 A A₁ ≤ n * n :=
        mul_le_mul lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial (by linarith) form_nonneg_of_mem
      have local_valuation_bound_holds_2 : η' * (exi_111 A A'' * exi_111 A A₁) ≤ η' * (n * n) :=
        mul_le_mul_of_nonneg_left matrix_bound_of_auxiliary_estimates h_lt_329.le
      nlinarith
    have key := hC 0 (η' * n ^ 2) le_rfl (by positivity) A A₁ hA₁.le (algebraic_of_affine_coordinates A A₁) h_loc_16081
    have e1 : C * (η' * n ^ 2) ^ 2 ≤ η' * (C * n ^ 4) := by
      have : C * (η' * n ^ 2) ^ 2 = η' * (η' * (C * n ^ 4)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ h_lt_329.le
      nlinarith
    simp only [mul_zero, zero_mul, add_zero] at key
    nlinarith

end w_arith.ValuedFieldExtensions_5.FiniteScaleParameters
