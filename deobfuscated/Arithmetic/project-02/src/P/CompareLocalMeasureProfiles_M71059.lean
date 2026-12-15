import P.ExistsGeometricBoundOfGenerators_M46347
import P.GlobalAbsoluteValueBoundHolds_M66000

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem compare_local_measure_profiles (h_arg_5833 : ObservableFiltrationHypotheses) (h_loc_5826 : FieldPointFunctor) (h_arg_13564 : RelatedMatrixImages) (h_arg_13178 : prime_power_window_absolute_value_bound) (exists_rational_intertwiner_of_weight_vanishing : wronskian_bound_nonneg_and_le_iff) (h_arg_1151 : translated_threshold_height_condition)
    (h_arg_4369 : weighted_coordinate_height_formula) : arithmetic_growth_condition := by
  intro E _ _ _ T S K _ _ _ D N J f f₁ Z V y l hD h_loc_21568 hf hV int_109 hfE h_arg_8427 hP hFs
  obtain ⟨hna, log_height_add_le_of_finrank_le, aev_102, -, exh_100⟩ := h_arg_1151 E T
  have hm : 2 ≤ S.m := hD.low.2.2.2
  have hmem : ∀ i, f i ∈ D.X.R S.m 0 := fun i => hf.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_loc_11548 : ∀ i, D.f i ∈ D.X.R S.m 0 := fun i => hD.basis.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_mem_2471 : ∀ i, f₁ i ∈ D.X.R 1 0 := fun i => hV.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_mem_379 : ∀ i, D.f₁ i ∈ D.X.R 1 0 := fun i => hD.basis.2.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hw : 0 < S.m := by omega
  have h_loc_23878 := (h_arg_13564 base_field K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.exists_integral_tuple_of_valuation_bound.2.1 hD.eq_zero_of_grid_vanishing.2.1 hmem hf).2
    S.σ' D.f hD.basis.1 hD.unit.1
  have hN₁ := (h_arg_13564 base_field K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.exists_integral_tuple_of_valuation_bound.2.2 hD.eq_zero_of_grid_vanishing.2.2 h_mem_2471
    hV.1).2 S.σ₁ D.f₁ hD.basis.2 hD.unit.2
  have hPf := h_loc_5826 base_field K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ D.f hw hD.exists_integral_tuple_of_valuation_bound.2.1 hD.eq_zero_of_grid_vanishing.2.1 h_loc_11548
  have h_loc_19014 := h_loc_5826 base_field K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ D.f₁ one_pos hD.exists_integral_tuple_of_valuation_bound.2.2 hD.eq_zero_of_grid_vanishing.2.2 h_mem_379
  have hGf := h_arg_4369 base_field K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.exists_integral_tuple_of_valuation_bound.2.1 hD.eq_zero_of_grid_vanishing.2.1 hmem
  have h_loc_10091 := h_arg_4369 base_field K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.exists_integral_tuple_of_valuation_bound.2.2 hD.eq_zero_of_grid_vanishing.2.2 h_mem_2471
  have hvol : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin,
      D.exists_exponential_counting_parameters.compact_chart_density_gluing v + l v ≤ -Real.log (v ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ').det) := by
    intro v wed_100
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q' j).val D.X.x) S.m j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (hPf.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (h_arg_5833 base_field (Fin S.M') _ (derivation_bound_of_polynomial_system D.Q' D.f)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < valuation_constant v (derivation_bound_of_polynomial_system D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      hR.2.2.2.2 (hPf.1 hD.basis.1.1) hwt
    have dif_105 : 0 < v ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ').det := v.pos h_loc_23878.1
    have e : valuation_constant v (derivation_bound_of_polynomial_system D.Q' f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) =
        valuation_constant v ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ' * derivation_bound_of_polynomial_system D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      congrArg (fun A => valuation_constant v A (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) h_loc_23878.2.1
    have hg : weighted_coordinate_height v D.X D.b S.L' S.m f ≤ Real.exp (-l v) := by
      unfold weighted_coordinate_height
      refine Real.iSup_le (fun Q => ?_) (Real.exp_pos _).le
      have h1 := hP.compact_chart_density_gluing v wed_100 Q.1 (fun j => (Q.2 j).1)
      calc frame_local_height v D.X D.b S.m f Q.1 = Real.exp (-l v) * (Real.exp (l v) * frame_local_height v D.X D.b S.m f Q.1) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-l v) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-l v) := mul_one _
    have hM : v ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ').det *
        valuation_constant v (derivation_bound_of_polynomial_system D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) ≤ Real.exp (-l v) := by
      rw [← hR.1, ← e, ← hGf v]; exact hg
    have hl := Real.log_le_log (mul_pos dif_105 hpos) hM
    rw [Real.log_mul dif_105.ne' hpos.ne', Real.log_exp] at hl
    have ev : D.exists_exponential_counting_parameters.compact_chart_density_gluing v = Real.log (valuation_constant v (derivation_bound_of_polynomial_system D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) := rfl
    linarith
  have h_loc_10122 : ∀ v : AbsoluteValue base_field ℝ, Real.log (weighted_coordinate_height v D.X D.b S.L₁ 1 f₁) =
      Real.log (v ((derivation_bound_of_polynomial_system D.Q₁ f₁).submatrix id S.σ₁).det) + D.exists_exponential_counting_parameters.coefficient_bound_1 v := by
    intro v
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1 j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (h_loc_19014.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (h_arg_5833 base_field (Fin S.M₁) _ (derivation_bound_of_polynomial_system D.Q₁ D.f₁)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < valuation_constant v (derivation_bound_of_polynomial_system D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      hR.2.2.2.2 (h_loc_19014.1 hD.basis.2.1) hwt
    have dif_105 : 0 < v ((derivation_bound_of_polynomial_system D.Q₁ f₁).submatrix id S.σ₁).det := v.pos hN₁.1
    have e : valuation_constant v (derivation_bound_of_polynomial_system D.Q₁ f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) =
        valuation_constant v ((derivation_bound_of_polynomial_system D.Q₁ f₁).submatrix id S.σ₁ * derivation_bound_of_polynomial_system D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      congrArg (fun A => valuation_constant v A (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) hN₁.2.1
    have ev : D.exists_exponential_counting_parameters.coefficient_bound_1 v = Real.log (valuation_constant v (derivation_bound_of_polynomial_system D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) := rfl
    rw [h_loc_10091 v, e, hR.1, Real.log_mul dif_105.ne' hpos.ne', ev]
  have hg2 : (0 : ℝ) ≤ 2 * S.g - 2 := by
    have h := hD.low.1
    have : (2 : ℝ) ≤ S.g := by exact_mod_cast h
    linarith
  have h_loc_3226 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.exists_exponential_counting_parameters.height_constant J v ≤ y v := by
    rintro v (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact (min_le_left _ _).trans (hP.inf w)
    · rcases hP.fin w with h | ⟨hN!, ν, κ, θ, hθ, hc, ht, hy⟩
      · exact (min_le_left _ _).trans h
      · have hL := valuation_factorial_eq_one (hna w) h_loc_21568 hN!
        obtain ⟨-, -, -, h4⟩ := h_arg_13178 S base_field K D hD (T.fin w) (hna w) hL ν κ.ν
        obtain ⟨hδ, h_loc_10794⟩ := h4 θ hθ hc
        obtain ⟨t1, t2⟩ := exists_rational_intertwiner_of_weight_vanishing S base_field K D hD (T.fin w) ν κ.ν κ.m
        refine (min_le_right _ _).trans ((ciInf_le (Finite.bddBelow_range _) (ν, κ)).trans ?_)
        have e : D.exists_exponential_counting_parameters.exponent_coordinate_weight J (T.fin w) (ν, κ) = (2 * S.g - 2) * (max ((D.one_le_valuation_of_integral_ratios ν).exists_aeval_compatible_specialization (T.fin w) κ.ν)
          (coordinate_pow_mem_of_homogeneous_system (T.fin w) D.b D.u 1 - κ.α * local_component_lifting (T.fin w) (D.q ν)) + coordinate_pow_mem_of_homogeneous_system (T.fin w) D.b D.u S.r -
            coordinate_pow_mem_of_homogeneous_system (T.fin w) D.b D.u 1) + 3 * κ.z * local_component_lifting (T.fin w) (D.q ν) + S.A * ((D.one_le_valuation_of_integral_ratios ν).delta (T.fin w)
              (wt (T.fin w) D.b D.exists_exponential_counting_parameters.ξ) + (D.one_le_valuation_of_integral_ratios ν).wronskian_bounds_of_group_data (T.fin w) κ.ν κ.m) := rfl
        rw [e, hδ, le_antisymm ((t2 0 le_rfl).mpr ht) t1]
        linarith [mul_le_mul_of_nonneg_left
          (max_le_max_right (coordinate_pow_mem_of_homogeneous_system (T.fin w) D.b D.u 1 - κ.α * local_component_lifting (T.fin w) (D.q ν)) h_loc_10794) hg2]
  have admissible_forms_criterion : (0 : ℝ) ≤ S.m * (S.m - 1) / 2 := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ S.m * (S.m - 1) := by nlinarith
    linarith
  have h_loc_23842 : GeneratedFunctionAlgebra E ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ').det := generated_det _ fun i j => hfE i (S.σ' j)
  have hd₁ : GeneratedFunctionAlgebra E ((derivation_bound_of_polynomial_system D.Q₁ f₁).submatrix id S.σ₁).det := generated_det _ fun i j => h_arg_8427 i (S.σ₁ j)
  have h_le_912 := exh_100 _ h_loc_23842
  have hl₁ := exh_100 _ hd₁
  have h_loc_15241 := hV.2 E T int_109
  have hA1 : absolute_value_profile_condition T (fun v => -1 * Real.log (v ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ').det)) ∧
      T.lie_word_functional_of_graph_condition (fun v => -1 * Real.log (v ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ').det)) =
        -1 * T.lie_word_functional_of_graph_condition (fun v => Real.log (v ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ').det)) := aev_102 _ (-1) h_le_912.1
  have h_le_389 := log_height_add_le_of_finrank_le (fun v => Real.log (v ((derivation_bound_of_polynomial_system D.Q₁ f₁).submatrix id S.σ₁).det))
    (fun v => -1 * Real.log (v ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ').det)) hl₁.1 hA1.1
  have h_loc_21996 := log_height_add_le_of_finrank_le (fun v => -Real.log (weighted_coordinate_height v D.X D.b S.L₁ 1 f₁))
    (fun v => Real.log (v ((derivation_bound_of_polynomial_system D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ').det)) h_loc_15241.1 h_le_389.1
  have hY : absolute_value_profile_condition T (fun v => S.m * (S.m - 1) / 2 * y v) ∧
      T.lie_word_functional_of_graph_condition (fun v => S.m * (S.m - 1) / 2 * y v) = S.m * (S.m - 1) / 2 * T.lie_word_functional_of_graph_condition y := aev_102 y _ hP.fs.1
  have h_loc_4634 := log_height_add_le_of_finrank_le (fun v => S.m * (S.m - 1) / 2 * y v)
    (fun v => -Real.log (weighted_coordinate_height v D.X D.b S.L₁ 1 f₁) + (Real.log (v ((derivation_bound_of_polynomial_system D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ').det))) hY.1 h_loc_21996.1
  have hG := log_height_add_le_of_finrank_le (fun v => D.exists_exponential_counting_parameters.absolute_height_constant J v) l hFs hP.fs.2
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.exists_exponential_counting_parameters.absolute_height_constant J v + l v ≤
      S.m * (S.m - 1) / 2 * y v + (-Real.log (weighted_coordinate_height v D.X D.b S.L₁ 1 f₁) +
        (Real.log (v ((derivation_bound_of_polynomial_system D.Q₁ f₁).submatrix id S.σ₁).det) +
          -1 * Real.log (v ((derivation_bound_of_polynomial_system D.Q' f).submatrix id S.σ').det))) := by
    intro v wed_100
    have eg : D.exists_exponential_counting_parameters.absolute_height_constant J v = S.m * (S.m - 1) / 2 * D.exists_exponential_counting_parameters.height_constant J v + D.exists_exponential_counting_parameters.compact_chart_density_gluing v - D.exists_exponential_counting_parameters.coefficient_bound_1 v := rfl
    have h1 := hvol v wed_100
    have h2 := h_loc_10122 v
    have h3 := mul_le_mul_of_nonneg_left (h_loc_3226 v wed_100) admissible_forms_criterion
    linarith
  have hcmp := (log_height_add_le_of_finrank_le _ _ hG.1 h_loc_4634.1).2.2 0 (fun v => by rw [add_zero]; exact exists_ad_nilpotent_eigenvector_of_row_pairings _ (.inl ⟨v, rfl⟩))
    (fun v => exists_ad_nilpotent_eigenvector_of_row_pairings _ (.inr ⟨v, rfl⟩))
  linarith [hG.2.1, h_loc_4634.2.1, h_loc_21996.2.1, h_le_389.2.1, hY.2, hA1.2, h_le_912.2, hl₁.2, h_loc_15241.2]

end w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale
