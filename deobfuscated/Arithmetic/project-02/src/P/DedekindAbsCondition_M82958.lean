import P.IsDedekindOrder_M64888
import P.Core_M11301
import P.LogBoundOfAbsoluteValueExtension_M69267

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.PrimeDegreeBounds

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial EffectiveForm_1
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

theorem matrix_bound_of_independence (hPL : AbsoluteValueExtensionLaws) (local_measure_eq : place_comparison_condition_3) (hIM : dedekind_integrality_condition_28) (h_arg_1447 : point_preserves_bounded_nonvanishing) (h_arg_4778 : ideal_contraction_condition)
    (h_le_2615 : arithmetic_abs_condition) : dedekind_model_condition := by
  obtain ⟨c₁, t₁, h_arg_4778⟩ := h_arg_4778
  obtain ⟨c₂, t₂, hIM⟩ := hIM
  refine ⟨fun p => p.2.2.2.1 * (p.2.1 + 1) * Real.log p.2.1.factorial + p.2.2.2.1 * Real.log (2 *
    max (c₂ (p.1, p.2.1, p.2.2.1, exi_112 (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)))) 1) + p.2.2.2.2.val, ?_,
    fun N₀ N w r ε hε hN hw => ?_⟩
  · have h : SublatticeShiftAndTailConditions fun p : ℕ × ℕ × ℕ × ℕ × eval_translated_entry => exi_112 (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)) :=
      SublatticeShiftAndTailConditions.bounded_sum_weighted (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
    refine SublatticeShiftAndTailConditions.bounded_sum_absolute_value_add (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_add (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_mul (by fun_prop) (SublatticeShiftAndTailConditions.bounded_sum_log (by fun_prop)))
      (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_mul (by fun_prop) (SublatticeShiftAndTailConditions.log_abs_eq_neg_weight_mul_ord (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_mul (.const _) (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_max (t₂.comp
        (SublatticeShiftAndTailConditions.exi_114 (by fun_prop) (SublatticeShiftAndTailConditions.exi_114 (by fun_prop) (SublatticeShiftAndTailConditions.exi_114 (by fun_prop) h)))) (.const _)))
        (SublatticeShiftAndTailConditions.bounded_sum_inv_1 _ fun p => one_le_mul_of_one_le_of_one_le one_le_two (le_max_right _ _))))) (by fun_prop)
  obtain ⟨period_map_absolute_value_bound, e₁, valuation_test_element⟩ := h_arg_4778 N₀
  have h_loc_7462 : 0 < (r : ℝ) * max period_map_absolute_value_bound 0 + 1 := by positivity
  set δ : ℝ := ε / (r * max period_map_absolute_value_bound 0 + 1) with h_arg_13908
  have hδ : 0 < δ := div_pos hε h_loc_7462
  have h_loc_5041 : (r : ℝ) * δ * period_map_absolute_value_bound ≤ ε := by
    have h1 : (r : ℝ) * max period_map_absolute_value_bound 0 / (r * max period_map_absolute_value_bound 0 + 1) ≤ 1 := by
      rw [div_le_one h_loc_7462]; linarith
    have h2 : (r : ℝ) * δ * max period_map_absolute_value_bound 0 = ε * ((r : ℝ) * max period_map_absolute_value_bound 0 / (r * max period_map_absolute_value_bound 0 + 1)) := by
      rw [h_arg_13908]; ring
    have h3 : (r : ℝ) * δ * period_map_absolute_value_bound ≤ (r : ℝ) * δ * max period_map_absolute_value_bound 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    nlinarith
  obtain ⟨fin_100, e₂, h_measurable_7⟩ := hIM N₀ N w δ hδ
  set A' : ℝ := max fin_100 1 with hA'
  have h_le_4288 : 1 ≤ A' := le_max_right _ _
  refine ⟨r * (N + 1) * Real.log N.factorial + r * Real.log (2 * A') + ε, by rw [hA', e₂, h_arg_13908, e₁], ?_⟩
  clear e₁ e₂
  intro F K _ _ _ _ _ _ n C X s b f hP hli commuting_matrix_polynomial_relation
  have hmem : ∀ j, f j ∈ X.R w 0 := fun j => commuting_matrix_polynomial_relation ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨rational_matrix_subspace_power_bounds, map_zeta_ratio⟩ := h_le_2615 N₀ N w K X s b hP.branch hP.le hN hw r f hli hmem
  obtain ⟨polynomial_identity_property_1, hZ2⟩ := h_arg_1447 F K n C (Finset.univ.image f)
  refine ⟨rational_matrix_subspace_power_bounds ∪ polynomial_identity_property_1 ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ hFE int_109 T
  have hb : ∀ i, GeneratedFunctionAlgebra E (b i) := fun i => int_109 _ (by simp)
  choose b' hb' using hb
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  obtain ⟨h_arg_8048, hγ⟩ := map_zeta_ratio E (fun a ha => int_109 a (by simp [ha]))
  choose h_ne_zero_397 h_ne_zero_669 using hγ
  have log_height_rat_cast_le_1 := hZ2 E (fun a ha => int_109 a (by simp [ha]))
  have hs : s ≤ N₀ := by have := hP.le; omega
  have hinj : Function.Injective b' := fun i j h => hP.branch.inj (by simp only [h])
  obtain ⟨rr, arithmetic_compatibility_of_three_comparisons, h_loc_15205, hsum⟩ := valuation_test_element E s hs b' hinj
  have h_loc_19600 : 0 ≤ ht fun i => up (b' i) :=
    (hPL.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have h_le_5805 : ∀ v, 1 ≤ arithmetic_compatibility_of_three_comparisons v / rr v := fun v => by
    have h0 := (h_loc_15205 v).2.1
    rw [le_div_iff₀ h0]; linarith [(h_loc_15205 v).1]
  have hX1 : ∀ v, 1 ≤ A' * (arithmetic_compatibility_of_three_comparisons v / rr v) ^ δ := fun v => by
    have := Real.one_le_rpow (h_le_5805 v) hδ.le
    nlinarith
  set M : InfinitePlace E → ℕ := fun v => ⌈A' * (arithmetic_compatibility_of_three_comparisons v / rr v) ^ δ⌉₊ with h_arg_5284
  have hM1 : ∀ v, A' * (arithmetic_compatibility_of_three_comparisons v / rr v) ^ δ ≤ M v := fun v => Nat.le_ceil _
  have hM2 : ∀ v, (M v : ℝ) ≤ 2 * A' * (arithmetic_compatibility_of_three_comparisons v / rr v) ^ δ := fun v => by
    have := Nat.ceil_lt_add_one (show 0 ≤ A' * (arithmetic_compatibility_of_three_comparisons v / rr v) ^ δ by linarith [hX1 v])
    have h' : (M v : ℝ) = (⌈A' * (arithmetic_compatibility_of_three_comparisons v / rr v) ^ δ⌉₊ : ℝ) := rfl
    linarith [hX1 v]
  have h_lt_1269 : ∀ v, (0 : ℝ) < M v := fun v => by linarith [hX1 v, hM1 v]
  have h_le_2254 : ∀ v, Real.log (M v) ≤ Real.log (2 * A') + δ * Real.log (arithmetic_compatibility_of_three_comparisons v / rr v) :=
    fun v => by
    have h1 := Real.log_le_log (h_lt_1269 v) (hM2 v)
    have hp : 0 < arithmetic_compatibility_of_three_comparisons v / rr v := by linarith [h_le_5805 v]
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp] at h1
    exact h1
  have h_loc_13135 : ∀ (c : E) (g : Matrix (Fin r) (Fin r) E) i,
      ∑ j, up ((c • g) i j) • f j = up c • ∑ j, up (g i j) • f j := by
    intro c g i
    simp [Matrix.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
  have h_mem_2311 : ∀ (g : Matrix (Fin r) (Fin r) E) i, ∑ j, up (g i j) • f j ∈ X.R w 0 :=
    fun g i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
  have h_loc_19275 : ∀ v : InfinitePlace E,
      v (h_ne_zero_397 v.1).det * weighted_coordinate_height (T.inf v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (h_ne_zero_669 v.1 (T.inf v) (T.inf_eq v)).1
  have h_ne_140 : ∀ v : FinitePlace E,
      v (h_ne_zero_397 v.1).det * weighted_coordinate_height (T.fin v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (h_ne_zero_669 v.1 (T.fin v) (T.exists_finite_homogeneous_equations v)).1
  have h_loc_1705 : ∀ (v : InfinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have h_loc_20710 : ∀ (v : FinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have h_loc_5876 : ∀ v : InfinitePlace E, v (((M v : ℚ)⁻¹ : ℚ) : E) = (M v : ℝ)⁻¹ :=
    fun v => by
    rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀, ← v.norm_embedding_eq, map_natCast,
      Complex.norm_natCast]
  have h_le_5527 : ((N.factorial : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have h_loc_15643 : ∀ v : FinitePlace E, 0 < v ((N.factorial : ℕ) : E) := fun v =>
    FinitePlace.pos_iff.2 h_le_5527
  obtain ⟨hsupp, height_bound_prod⟩ := (hPL.plain E).2.2.2.2 N.factorial (Nat.factorial_ne_zero N)
  set q : InfinitePlace E → ℚ := fun v => ((M v : ℚ))⁻¹ with h_arg_1052
  have tan_101 : ∀ v, ((q v : ℚ) : E) ≠ 0 := fun v => by
    have : (M v : ℚ) ≠ 0 := by exact_mod_cast (h_lt_1269 v).ne'
    exact Rat.cast_ne_zero.2 (inv_ne_zero this)
  refine ⟨fun v => ((q v : ℚ) : E) • h_ne_zero_397 v.1,
    fun v => (((N.factorial : ℕ) : E) ^ (N + 1)) • h_ne_zero_397 v.1,
    ⟨fun j => log_height_rat_cast_le_1 (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j)), ⟨hli, commuting_matrix_polynomial_relation⟩,
      ?_, ?_, ?_⟩, ?_⟩
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (tan_101 v)) fun h => ?_
      have := h_loc_19275 v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i σ hσ
      rw [h_loc_13135]
      have height_linear_forms_le : up ((q v : ℚ) : E) = ((q v : ℚ) : base_field) := map_ratCast _ _
      rw [height_linear_forms_le]
      set v' : AbsoluteValue base_field ℝ := (NormedField.toAbsoluteValue ℂ).comp σ.injective
        with h_arg_7570
      have hv' : ∀ a, v' a = ‖σ a‖ := fun a => by
        rw [h_arg_7570, AbsoluteValue.comp_apply, NormedField.toAbsoluteValue_apply]
      have h_loc_16826 : ∀ a : E, v' (up a) = v.1 a := fun a => by rw [hv']; exact hσ a
      obtain ⟨_, h_loc_11712⟩ := h_ne_zero_669 v.1 v' h_loc_16826
      have h_loc_24996 : (⇑v' : base_field → ℝ) = fun a => ‖σ a‖ := funext hv'
      rw [h_loc_24996] at h_loc_11712
      refine h_measurable_7 K X s _ hP.branch hP.le hN hw σ (rr v) (arithmetic_compatibility_of_three_comparisons v) _ (h_mem_2311 _ i) (h_loc_11712 i)
        ⟨(h_loc_15205 v).2.1, fun i j hij => ?_⟩ (q v) ?_
      · show rr v ≤ ‖σ (up (b' i) - up (b' j))‖ ∧
          ‖σ (up (b' i) - up (b' j))‖ ≤ arithmetic_compatibility_of_three_comparisons v
        rw [← map_sub, hσ]; exact (h_loc_15205 v).2.2 i j hij
      · have hqr : ((q v : ℚ) : ℝ) = (M v : ℝ)⁻¹ := by simp [h_arg_1052]
        rw [hqr, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (h_lt_1269 v), mul_one]
        calc fin_100 * (arithmetic_compatibility_of_three_comparisons v / rr v) ^ δ ≤ A' * (arithmetic_compatibility_of_three_comparisons v / rr v) ^ δ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg (by linarith [h_le_5805 v]) _)
          _ ≤ M v := hM1 v
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h_le_5527)) fun h => ?_
      have := h_ne_140 v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i v' V h_loc_16826 hV
      obtain ⟨_, h_loc_11712⟩ := h_ne_zero_669 v.1 v' h_loc_16826
      have hna : IsNonarchimedean v' := valued_cone_place_bound.exists_coordinate_valuation_ge v' fun m => by
        have := h_loc_16826 (m : E)
        rw [show up (m : E) = (m : base_field) from map_natCast _ _] at this
        rw [this]
        exact valued_cone_place_bound.finite_place_nat_cast_le_one_3 v m
      obtain ⟨i0, mul_vec_mem_kernel⟩ :=
        local_measure_eq N₀ N w K X s _ hP.branch hP.le hN hw v' hna _ (h_mem_2311 _ i) (h_loc_11712 i) V hV
      refine ⟨_, mul_vec_mem_kernel, X.x - algebraMap base_field K (up (b' i0)), ?_, ?_⟩
      · show C.cartier_image_condition E _
        intro γ hγ
        rw [map_sub, valued_cone_place_bound.cartier_image_condition_mono C hFE hP.rat γ hγ, C.map_aeval_eq_aeval_map_of_compatible, hγ]
      · have hD : X.D (X.x - algebraMap base_field K (up (b' i0))) = 1 := by
          rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
        have hu : X.x - algebraMap base_field K (up (b' i0)) ≠ 0 := fun h => by
          rw [h, map_zero] at hD
          exact zero_ne_one hD
        have hc : algebraMap base_field K (up (((N.factorial : ℕ) : E) ^ (N + 1))) =
            ((N.factorial : ℕ) : K) ^ (N + 1) := by simp [up]
        beta_reduce
        rw [h_loc_13135, hD, Algebra.smul_def, hc, div_pow, one_pow, mul_one_div, mul_div_assoc,
          div_self (pow_ne_zero _ hu), mul_one]
  ·
    refine (hsupp.union (h_arg_8048 T)).subset fun v wed_100 => ?_
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    have h_loc_21736 : Real.log (v ((N.factorial : ℕ) : E)) = 0 := by
      by_contra eva_108; exact h1 eva_108
    have h2' : weighted_coordinate_height (T.fin v) X (fun i => up (b' i)) N w f = 1 := by simpa using h2
    have h_loc_7385 := Real.eq_one_of_pos_of_log_eq_zero (h_loc_15643 v) h_loc_21736
    have h3 := h_ne_140 v
    rw [h2', mul_one] at h3
    apply wed_100
    show v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_ne_zero_397 v.1).det = 1
    rw [h_loc_20710, map_pow, h_loc_7385, h3]
    simp
  ·
    simp only [Ext.lie_word_functional_of_graph_condition, valued_extension_condition.compact_chart_density_gluing]
    have h_le_85 : ∀ v : InfinitePlace E, v ((q v : ℚ) : E) = (M v : ℝ)⁻¹ := fun v => by
      rw [h_arg_1052]; exact h_loc_5876 v
    have hinf : ∀ v : InfinitePlace E,
        (v.mult : ℝ) * -Real.log (weighted_coordinate_height (T.inf v) X (fun i => up (b' i)) N w f)
          ≤ v.mult * Real.log (v ((((q v : ℚ) : E)) • h_ne_zero_397 v.1).det)
            + v.mult * r * (Real.log (2 * A') + δ * Real.log (arithmetic_compatibility_of_three_comparisons v / rr v)) := by
      intro v
      have has_matrix_derivative_at_ratio : v (h_ne_zero_397 v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (h_loc_19275 v)
      have tangent_size_one_of_height_axioms : v ((q v : ℚ) : E) ^ r ≠ 0 := by
        rw [h_le_85]; exact pow_ne_zero _ (inv_ne_zero (h_lt_1269 v).ne')
      rw [valued_cone_place_bound.neg_log_eq_log_of_mul_eq_one _ _ (h_loc_19275 v), h_loc_1705, Real.log_mul tangent_size_one_of_height_axioms has_matrix_derivative_at_ratio, Real.log_pow, h_le_85,
        Real.log_inv]
      have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left (h_le_2254 v) (mul_nonneg hm hr)]
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
    rw [Finset.sum_add_distrib] at hI
    have hm : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∑ v : InfinitePlace E,
        (v.mult : ℝ) * r * (Real.log (2 * A') + δ * Real.log (arithmetic_compatibility_of_three_comparisons v / rr v))
        = r * Real.log (2 * A') * ∑ v : InfinitePlace E, (v.mult : ℝ)
          + r * δ * ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (arithmetic_compatibility_of_three_comparisons v / rr v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have h_loc_12530 : ∀ v : FinitePlace E,
        Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_ne_zero_397 v.1).det)
          = -Real.log (weighted_coordinate_height (T.fin v) X (fun i => up (b' i)) N w f)
            + (r * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E)) := by
      intro v
      have has_matrix_derivative_at_ratio : v (h_ne_zero_397 v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (h_ne_140 v)
      rw [h_loc_20710, map_pow, ← pow_mul, Real.log_mul (pow_ne_zero _ (h_loc_15643 v).ne') has_matrix_derivative_at_ratio,
        Real.log_pow, valued_cone_place_bound.neg_log_eq_log_of_mul_eq_one _ _ (h_ne_140 v)]
      push_cast; ring
    have ha : (Function.support fun v : FinitePlace E =>
        -Real.log (weighted_coordinate_height (T.fin v) X (fun i => up (b' i)) N w f)).Finite :=
      (h_arg_8048 T).subset fun v wed_100 => by
        rw [Function.mem_support] at wed_100
        simp only [Set.mem_ofPred_eq]
        intro h
        exact wed_100 (by rw [h, Real.log_one, neg_zero])
    have hb2 : (Function.support fun v : FinitePlace E =>
        ((r : ℝ) * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E))).Finite :=
      hsupp.subset fun v wed_100 => by
        rw [Function.mem_support] at wed_100 ⊢
        intro h
        exact wed_100 (by rw [h, mul_zero])
    have hF :
        ∑ᶠ v : FinitePlace E, Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • h_ne_zero_397 v.1).det)
        = ∑ᶠ v : FinitePlace E, -Real.log (weighted_coordinate_height (T.fin v) X (fun i => up (b' i)) N w f)
          - (r * (N + 1)) * (finrank ℚ E * Real.log (N.factorial : ℕ)) := by
      rw [finsum_congr h_loc_12530, finsum_add_distrib ha hb2, ← mul_finsum, height_bound_prod]
      ring
    have key : (r : ℝ) * δ * (finrank ℚ E * (period_map_absolute_value_bound * ((ht fun i => up (b' i)) + 1)))
        ≤ finrank ℚ E * (ε * ((ht fun i => up (b' i)) + 1)) := by
      have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
      have e1 : (r : ℝ) * δ * period_map_absolute_value_bound * ((ht fun i => up (b' i)) + 1)
          ≤ ε * ((ht fun i => up (b' i)) + 1) :=
        mul_le_mul_of_nonneg_right h_loc_5041 (by linarith)
      calc _ = (finrank ℚ E : ℝ) * ((r : ℝ) * δ * period_map_absolute_value_bound * ((ht fun i => up (b' i)) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hd
    have hsum' := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ r * δ by positivity)
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, hm] at hI
    linarith [hI, hF, key, hsum']

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.PrimeDegreeBounds

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.ConePolynomialSystem

theorem dedekind_abs_condition : ideal_support_condition_2 := fun g m =>
  PrimeDegreeBounds.matrix_bound_of_independence g.place (absolute_value_integrality g.val g.valuation_finset_condition_2 (number_field_abs_value_estimate g.has_100 g.val g.extend_absolute_value.eq local_norm_condition_of_archimedean_bound)) m absolute_value_restriction_1
    (PrimeDegreeBounds.log_bound_of_absolute_value_extension g.place) (local_bound_of_norm_estimates_holds g.has_100 g.extend_absolute_value.eq (subfield_absolute_value_1 g.has_100 g.val) arithmetic_absolute_value)

end w_arith.EffectiveForm_1
