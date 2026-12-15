import P.IsDedekindOrder_M64888
import P.CoeffNatAbsSumEqOfSupportSubset_M68163
import P.FieldRangeLeOfRatiosGenerate_M56600

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.valued_extension_condition Module NumberField DynamicalSetting_1 MvPolynomial Height has_homogeneous_equations
open scoped Classical

theorem ideal_lattice_condition_holds : ideal_lattice_condition := by
  rintro ⟨c₀, scaled_matrix_product_expansion, hD⟩
  have h_loc_10404 : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × ℕ × eval_translated_entry => Fintype.card (FiniteRelationWitnesses p.2.1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    fun_prop
  have hc1 : ∀ d s : ℕ, (1 : ℝ) ≤ (Fintype.card (FiniteRelationWitnesses s) + 1) * (2 * d + 4) := fun d s =>
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have cartan_sum_bracket_generators : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × ℕ × eval_translated_entry => exi_112 (p.2.2.2.val / ((Fintype.card (FiniteRelationWitnesses p.2.1) + 1) * (2 * p.1 + 4))) :=
    SublatticeShiftAndTailConditions.bounded_sum_weighted (by fun_prop) ((h_loc_10404.derivation_valuation_bound_mono.bounded_sum_absolute_value_add (.const 1)).bounded_sum_absolute_value_mul (by fun_prop)) fun p => hc1 p.1 p.2.1
  refine ⟨fun p => c₀ (Fintype.card (FiniteRelationWitnesses p.2.1), max p.1 p.2.1, p.2.2.1 + 6,
    exi_112 (p.2.2.2.val / ((Fintype.card (FiniteRelationWitnesses p.2.1) + 1) * (2 * p.1 + 4)))),
    scaled_matrix_product_expansion.comp (h_loc_10404.exi_114 (SublatticeShiftAndTailConditions.exi_114 (by fun_prop) (SublatticeShiftAndTailConditions.exi_114 (by fun_prop) cartan_sum_bracket_generators))), fun d s A ε hε a₀ hA => ?_⟩
  have hc : (0 : ℝ) < (Fintype.card (FiniteRelationWitnesses s) + 1) * (2 * d + 4) := by positivity
  obtain ⟨Z, int_109, hZc, H⟩ := hD (FiniteRelationWitnesses s) (A.image (rename .inl) ∪
    Finset.univ.image (fun π : Fin s × Fin s => X (.inr (.inl π)) - (X (.inl π.1) - X (.inl π.2))) ∪
    Finset.univ.image fun τ : Fin s × Fin s × Fin s =>
      X (.inr (.inr τ)) * X (.inr (.inl (τ.1, τ.2.2))) - X (.inr (.inl (τ.1, τ.2.1)))) (max d s) _ (div_pos hε hc)
      (a₀ + 6) (fun p hp => by
        simp only [Finset.mem_union, Finset.mem_image] at hp
        rcases hp with (⟨q, hq, rfl⟩ | ⟨π, -, rfl⟩) | ⟨τ, -, rfl⟩
        · exact (PolynomialSpecialization_1.vanishing_bound_rename_le _ q).trans ((hA q hq).trans (Nat.le_add_right _ _))
        · refine (PolynomialSpecialization_1.vanishing_bound_sub_le _ _).trans ((Nat.add_le_add_left (PolynomialSpecialization_1.vanishing_bound_sub_le _ _) _).trans ?_)
          rw [PolynomialSpecialization_1.vanishing_bound_variable, PolynomialSpecialization_1.vanishing_bound_variable, PolynomialSpecialization_1.vanishing_bound_variable]
          omega
        · refine (PolynomialSpecialization_1.vanishing_bound_sub_le _ _).trans ((Nat.add_le_add_right (PolynomialSpecialization_1.variable_product_complexity_le _ _) _).trans ?_)
          rw [PolynomialSpecialization_1.vanishing_bound_variable]
          omega)
  refine ⟨Z, int_109, hZc, fun E _ _ b hd hb analytic_polynomial_condition_of_special_linear => ?_⟩
  have transformed_vector_eigenvalue := abs_val_form_ne_zero b hb
  obtain ⟨r, U, h1, h2, h3, h4, h5⟩ := H E (field_range_le_of_ratios_generate b) (hd.trans (le_max_left _ _)) (by
    rintro (i | π | τ)
    exacts [analytic_polynomial_condition_of_special_linear i, transformed_vector_eigenvalue π, div_ne_zero (transformed_vector_eigenvalue _) (transformed_vector_eigenvalue _)])
  have e1 : ∀ a (π : Fin s × Fin s), π.1 ≠ π.2 →
      arithmetic_function_family_of_intertwining b (fun i => U a (.inl i)) π = U a (.inr (.inl π)) / field_range_le_of_ratios_generate b (.inr (.inl π)) := fun a π hπ => by
    have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ π))))
      (by simp [field_range_le_of_ratios_generate, abs_val_form_le, hπ])
    change det_linear_evaluations_eq_det_mul_det _ _ _ = 0 at this
    rw [bounded_transcendence_sub, bounded_transcendence_sub, coordinate_derivative_var, coordinate_derivative_var, coordinate_derivative_var, sub_eq_zero] at this
    simp [arithmetic_function_family_of_intertwining, this, field_range_le_of_ratios_generate, abs_val_form_le, hπ]
  have e0 : ∀ a (π : Fin s × Fin s), π.1 = π.2 → arithmetic_function_family_of_intertwining b (fun i => U a (.inl i)) π = 0 := fun a π hπ => by
    simp [arithmetic_function_family_of_intertwining, hπ]
  have e2 : ∀ a i j l, j ≠ i → l ≠ i → arithmetic_function_family_of_intertwining b (fun i => U a (.inl i)) (i, j) - arithmetic_function_family_of_intertwining b (fun i => U a (.inl i)) (i, l) =
      U a (.inr (.inr (i, j, l))) / field_range_le_of_ratios_generate b (.inr (.inr (i, j, l))) := fun a i j l hj hl => by
    have := h1 a _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, l))))
      (by simp [field_range_le_of_ratios_generate, transformed_vector_eigenvalue])
    change det_linear_evaluations_eq_det_mul_det _ _ _ = 0 at this
    rw [bounded_transcendence_sub, bounded_transcendence_mul, coordinate_derivative_var, coordinate_derivative_var, coordinate_derivative_var, sub_eq_zero, aeval_X, aeval_X] at this
    rw [e1 a (i, j) hj.symm, e1 a (i, l) hl.symm, ← this]
    have := transformed_vector_eigenvalue (i, j)
    have := transformed_vector_eigenvalue (i, l)
    simp only [field_range_le_of_ratios_generate, Sum.elim_inr, Sum.elim_inl]
    field_simp
    ring
  refine ⟨r, fun a i => U a (.inl i), ⟨fun a p hp h => ?_, fun n hn T => ?_⟩, fun φ i j h a => h3 φ (.inl i) (.inl j) h a,
    fun v a => ?_, fun w p hp hw => ?_⟩
  · have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      (by rw [aeval_rename]; exact h)
    change det_linear_evaluations_eq_det_mul_det _ _ _ = 0 at this
    rwa [coordinate_derivative_rename] at this
  · exact h2 n (hn.trans (le_max_right _ _)) (.inl ∘ T)
  · have h0 : 0 ≤ ∑ i, logHeight₁ (b i) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have abv_100 : ∀ l, v (U a l / field_range_le_of_ratios_generate b l) ≤ Real.exp (ε * (∑ i, logHeight₁ (b i) + 1)) := fun l => by
      refine (h4 v a l).trans (Real.exp_le_exp.2 ?_)
      have := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => dyadic_tail_sum_le_sq b d hd l
      rw [nsmul_eq_mul, Finset.card_univ] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (this.trans ?_) hε.le
      have : (0 : ℝ) ≤ (2 * d + 4) * (∑ i, logHeight₁ (b i) + 1) := by positivity
      nlinarith
    refine ⟨fun i => abv_100 (.inl i), fun π => ?_⟩
    by_cases hπ : π.1 = π.2
    · rw [e0 a π hπ, map_zero]; positivity
    · rw [e1 a π hπ]; exact abv_100 _
  · obtain ⟨ρ, hρ, abv_100⟩ := h5 ⟨p, hp⟩
    clear H h1 h2 h3 h4 h5
    choose c hc1 nor_101 hc3 using abv_100 w hw
    have wed_100 : IsNonarchimedean w.1 := w.add_le
    have h7 : ∀ a, w.1 (p * ρ a) ≤ 1 := fun a => abs_mul_rat_le_one_of_padic_norm_le w.1 wed_100 p hp hw (ρ a) (hρ a)
    have h_loc_9582 := fun a l => mat_101 w.1 wed_100 hw (h7 a) (hc3 l a)
    have h_loc_102 : ∀ a i, w.1 (p * U a (.inl i)) = w.1 (p * (U a (.inl i) / field_range_le_of_ratios_generate b (.inl i))) * w.1 (b i) := fun a i => by
      rw [← map_mul, mul_assoc]
      exact congrArg (fun y => w.1 (p * y)) (div_mul_cancel₀ _ (analytic_polynomial_condition_of_special_linear i)).symm
    refine ⟨⟨fun a => ρ a, fun π => if π.1 = π.2 then 0 else c (.inr (.inl π)), h7, fun π => ?_, fun a π => ?_⟩,
      fun a i => ?_, fun a i hi => ?_, fun a i j l hj hl h => ?_⟩
    · dsimp only
      split_ifs
      exacts [by simp, hc1 _]
    · dsimp only
      split_ifs with hπ
      · rw [e0 a π hπ]; simp
      · rw [e1 a π hπ]; exact hc3 _ a
    · exact (h_loc_102 a i).trans_le (mul_le_of_le_one_left (w.1.nonneg _) ((h_loc_9582 a _).1 (hc1 _)))
    · refine (h_loc_102 a i).trans_lt ?_
      rw [show w.1 (b i) = 1 from hi, mul_one]
      exact (h_loc_9582 a _).2 (nor_101 (.inl i) hi)
    · rw [e2 a i j l hj hl]
      refine (h_loc_9582 a _).2 (nor_101 _ ?_)
      have := transformed_vector_eigenvalue (i, l)
      simp only [abs_val_form_le, hl.symm, if_false] at this
      simp only [field_range_le_of_ratios_generate, Sum.elim_inr, abs_val_form_le, hj.symm, hl.symm, if_false, map_div₀, h]
      exact div_self (w.pos_iff.2 this).ne'

end w_arith.EffectiveForm_1
