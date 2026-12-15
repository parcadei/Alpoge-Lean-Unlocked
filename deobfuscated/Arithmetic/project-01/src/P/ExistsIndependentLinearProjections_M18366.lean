import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.IntegrableMulOnFundamentalInterval_M08327
import P.QuadraticVariationEstimate_M93916
import P.MemLpConvolutionNormalized_M54121

noncomputable section

namespace w_arith.Hyperbolic_1

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

private abbrev polynomial_family_space (n : ℕ) : Type := Fin n ⊕ Unit ⊕ Fin n × Fin n

private def exists_smooth_cutoff_ball (n k : ℕ) : ContDiffBump (0 : Space_1 n) where
  rIn := 1 / (k + 2)
  rOut := 2 / (k + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

private def indexed_complex_function_transform_1 {n : ℕ} (k : ℕ) (f : Space_1 n → ℂ) : Space_1 n → ℂ :=
  (exists_smooth_cutoff_ball n k).normed volume ⋆[lsmul ℝ ℝ, volume] f

private lemma cutoff_outer_radius_le_one {n : ℕ} (k : ℕ) : (exists_smooth_cutoff_ball n k).rOut ≤ 1 := by
  show 2 / ((k : ℝ) + 2) ≤ 1
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma normalized_cutoff_vanishes_outside_ball {n : ℕ} (k : ℕ) (t : Space_1 n) (ht : 1 ≤ ‖t‖) :
    (exists_smooth_cutoff_ball n k).normed volume t = 0 := by
  have h : t ∉ Function.support ((exists_smooth_cutoff_ball n k).normed volume) := by
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, not_lt]
    exact (cutoff_outer_radius_le_one k).trans ht
  simpa using h

private lemma transform_zero_outside_ball {n : ℕ} {f : Space_1 n → ℂ} {R : ℝ} (hf : ∀ x : Space_1 n, R < ‖x‖ → f x = 0)
    (k : ℕ) (y : Space_1 n) (hy : R + 1 < ‖y‖) : indexed_complex_function_transform_1 k f y = 0 :=
  ContinuousMeasure_10.convolution_eq_zero_of_norm_gt (normalized_cutoff_vanishes_outside_ball k) hf y hy

private lemma regularization_analytic_on_univ {n : ℕ} {f : Space_1 n → ℂ} {R : ℝ} (hf : ∀ x : Space_1 n, R < ‖x‖ → f x = 0)
    (hl : LocallyIntegrable f volume) (k : ℕ) : analytic_on_domain_1 univ (indexed_complex_function_transform_1 k f) := by
  refine ⟨ContinuousMeasure_10.cont_diff_convolution ((exists_smooth_cutoff_ball n k).contDiff_normed (μ := volume))
    ((exists_smooth_cutoff_ball n k).hasCompactSupport_normed (μ := volume)) hl, ?_, subset_univ _⟩
  refine HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun y hy => ?_
  exact transform_zero_outside_ball hf k y (by simpa using hy)

private lemma tendsto_transform_error_in_mean_square {n : ℕ} {f : Space_1 n → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k => eLpNorm (fun y => indexed_complex_function_transform_1 k f y - f y) 2 volume) atTop (𝓝 0) := by
  refine ExtendedMassBounds.tendsto_normalized_lp_error (K := 2) ?_ (fun k => ?_) hf
  · have : Tendsto (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact this
  · show 2 / ((k : ℝ) + 2) ≤ 2 * (1 / ((k : ℝ) + 2))
    rw [mul_one_div]

private lemma regularized_divergence_identity {n : ℕ} {α : Fin n → Space_1 n → ℂ} {β : Space_1 n → ℂ}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, analytic_on_domain_1 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * exists_real_invertible_intertwiner θ y (drop_nonpos_of_zero_direction j))
    (k : ℕ) (y : Space_1 n) : ∑ j, exists_real_invertible_intertwiner (indexed_complex_function_transform_1 k (α j)) y (drop_nonpos_of_zero_direction j) = indexed_complex_function_transform_1 k β y := by
  have hθ := ContinuousMeasure_10.analytic_translated_cutoff ((exists_smooth_cutoff_ball n k).contDiff_normed (μ := volume))
    ((exists_smooth_cutoff_ball n k).hasCompactSupport_normed (μ := volume)) y
  simp only [indexed_complex_function_transform_1, ContinuousMeasure_10.fderiv_convolution_eq_neg_integral ((exists_smooth_cutoff_ball n k).contDiff_normed (μ := volume))
    ((exists_smooth_cutoff_ball n k).hasCompactSupport_normed (μ := volume)) (hα _), ContinuousMeasure_10.convolution_eq_integral_mul,
    hw _ hθ]
  rw [integral_finsetSum _ fun j _ => ContinuousMeasure_10.integrable_mul_test_deriv (hα j) hθ _,
    Finset.sum_neg_distrib]

private lemma weak_mixed_derivative_identity {n : ℕ} {α : Fin n → Space_1 n → ℂ} {g : Space_1 n → ℂ} {j l : Fin n}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, analytic_on_domain_1 univ θ → ∫ y, g y * θ y = -∫ y, (α l y * directional_derivative θ y (drop_nonpos_of_zero_direction j) - α j y * directional_derivative θ y (drop_nonpos_of_zero_direction l)))
    (k : ℕ) (y : Space_1 n) :
    directional_derivative (indexed_complex_function_transform_1 k (α l)) y (drop_nonpos_of_zero_direction j) - directional_derivative (indexed_complex_function_transform_1 k (α j)) y (drop_nonpos_of_zero_direction l) = indexed_complex_function_transform_1 k g y := by
  have hθ := ContinuousMeasure_10.analytic_translated_cutoff ((exists_smooth_cutoff_ball n k).contDiff_normed (μ := volume))
    ((exists_smooth_cutoff_ball n k).hasCompactSupport_normed (μ := volume)) y
  simp only [indexed_complex_function_transform_1, ContinuousMeasure_10.convolution_directional_derivative ((exists_smooth_cutoff_ball n k).contDiff_normed (μ := volume))
    ((exists_smooth_cutoff_ball n k).hasCompactSupport_normed (μ := volume)) (hα _), ContinuousMeasure_10.convolution_eq_integral_mul,
    hw _ hθ]
  rw [integral_sub (ContinuousMeasure_10.integrable_mul_directional_derivative (hα l) hθ _)
    (ContinuousMeasure_10.integrable_mul_directional_derivative (hα j) hθ _)]
  ring

private lemma abs_bilinear_diag_sub_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : E) : |B a a - B b b| ≤ ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  have h : B a a - B b b = B (a - b) a + B b (a - b) := by simp only [map_sub, sub_apply]; ring
  rw [h]
  calc |B (a - b) a + B b (a - b)| ≤ |B (a - b) a| + |B b (a - b)| := abs_add_le _ _
    _ ≤ ‖B‖ * ‖a - b‖ * ‖a‖ + ‖B‖ * ‖b‖ * ‖a - b‖ := by
        gcongr
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
    _ = ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma abs_norm_sq_sub_le_1 (p q : ℂ) : |‖p‖ ^ 2 - ‖q‖ ^ 2| ≤ ‖p - q‖ * (‖p‖ + ‖q‖) := by
  have h : ‖p‖ ^ 2 - ‖q‖ ^ 2 = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) := by ring
  rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖p‖ + ‖q‖)]
  gcongr
  exact abs_norm_sub_norm_le p q

private def test_function_weight {n : ℕ} (φ : Space_1 n → ℝ) (y : Space_1 n) (w : polynomial_family_space n → ℂ) : ℝ :=
  mem_weight_subgroup_of_block_diagonal φ y (fun j => w (Sum.inl j)) * Real.exp (-φ y)

private def weighted_directional_form {n : ℕ} (φ : Space_1 n → ℝ) (y : Space_1 n) (w : polynomial_family_space n → ℂ) : ℝ :=
  (‖w (Sum.inr (Sum.inl ())) - ∑ j, exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) * w (Sum.inl j)‖ ^ 2 +
    (∑ j, ∑ l, ‖w (Sum.inr (Sum.inr (j, l)))‖ ^ 2) / 2) * Real.exp (-φ y)

private def lie_word_functional_of_card_bound {n : ℕ} (α : Fin n → Space_1 n → ℂ) (β : Space_1 n → ℂ) (γ : Fin n → Fin n → Space_1 n → ℂ)
    (y : Space_1 n) : polynomial_family_space n → ℂ :=
  Sum.elim (fun j => α j y) (Sum.elim (fun _ => β y) (fun p => γ p.1 p.2 y))

private lemma quadratic_remainder_difference_bound {n : ℕ} (f : Space_1 n → ℝ) (y a b : Space_1 n) :
    |mem_weight_subgroup_of_block_diagonal f y a - mem_weight_subgroup_of_block_diagonal f y b| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set B := fderiv ℝ (fderiv ℝ f) y
  have hI : ∀ x : Space_1 n, ‖I • x‖ = ‖x‖ := fun x => by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 := abs_bilinear_diag_sub_le B a b
  have h2 := abs_bilinear_diag_sub_le B (I • a) (I • b)
  rw [← smul_sub, hI, hI, hI] at h2
  have h : mem_weight_subgroup_of_block_diagonal f y a - mem_weight_subgroup_of_block_diagonal f y b = ((B a a - B b b) + (B (I • a) (I • a) - B (I • b) (I • b))) / 4 := by
    simp only [mem_weight_subgroup_of_block_diagonal, B]; ring
  rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |B a a - B b b + (B (I • a) (I • a) - B (I • b) (I • b))| / 4
      ≤ (|B a a - B b b| + |B (I • a) (I • a) - B (I • b) (I • b)|) / 4 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) + ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖))) / 4 := by gcongr
    _ = ‖B‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma norm_restrict_left_le {n : ℕ} (w : polynomial_family_space n → ℂ) : ‖fun j => w (Sum.inl j)‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j => norm_le_pi_norm w (Sum.inl j)

private lemma coordinate_linear_error_bound {n : ℕ} (d : Fin n → ℂ) (w : polynomial_family_space n → ℂ) :
    ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖ ≤ (1 + ∑ j, ‖d j‖) * ‖w‖ := by
  calc ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖
      ≤ ‖w (Sum.inr (Sum.inl ()))‖ + ∑ j, ‖d j‖ * ‖w (Sum.inl j)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
        simp only [norm_mul, le_refl]
    _ ≤ ‖w‖ + ∑ j, ‖d j‖ * ‖w‖ := by
        gcongr with j
        · exact norm_le_pi_norm w _
        · exact norm_le_pi_norm w _
    _ = (1 + ∑ j, ‖d j‖) * ‖w‖ := by rw [← Finset.sum_mul]; ring

private lemma weighted_quadratic_difference_bound {n : ℕ} (φ : Space_1 n → ℝ) (y : Space_1 n) (a b : polynomial_family_space n → ℂ) :
    |weighted_directional_form φ y a - weighted_directional_form φ y b| ≤ ((1 + ∑ j, ‖exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j)‖) ^ 2 +
      (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set d : Fin n → ℂ := fun j => exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j)
  set S := ∑ j, ‖d j‖
  set L : (polynomial_family_space n → ℂ) → ℂ := fun w => w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)
  have hL : L a - L b = L (a - b) := by
    simp only [L, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hX : |‖L a‖ ^ 2 - ‖L b‖ ^ 2| ≤ (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (abs_norm_sq_sub_le_1 _ _).trans ?_
    rw [hL]
    calc ‖L (a - b)‖ * (‖L a‖ + ‖L b‖) ≤ ((1 + S) * ‖a - b‖) * ((1 + S) * ‖a‖ + (1 + S) * ‖b‖) := by
          gcongr
          · exact coordinate_linear_error_bound d _
          · exact coordinate_linear_error_bound d _
          · exact coordinate_linear_error_bound d _
      _ = (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
  have hY : |∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)| ≤
      (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)|
        ≤ ∑ j : Fin n, ∑ l : Fin n, ‖a - b‖ * (‖a‖ + ‖b‖) := by
          gcongr with j
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          refine (abs_norm_sq_sub_le_1 _ _).trans ?_
          gcongr
          · exact norm_le_pi_norm (a - b) _
          · exact norm_le_pi_norm a _
          · exact norm_le_pi_norm b _
      _ = (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by simp [Finset.sum_const]; ring
  have h : weighted_directional_form φ y a - weighted_directional_form φ y b = ((‖L a‖ ^ 2 - ‖L b‖ ^ 2) +
      (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2) *
        Real.exp (-φ y) := by
    simp only [weighted_directional_form, L, d, Finset.sum_sub_distrib]; ring
  rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hp : 0 ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by positivity
  calc |‖L a‖ ^ 2 - ‖L b‖ ^ 2 + (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 -
        ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2| * Real.exp (-φ y)
      ≤ ((1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) + (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) / 2) *
          Real.exp (-φ y) := by
        gcongr
        refine (abs_add_le _ _).trans (add_le_add hX ?_)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
    _ = ((1 + S) ^ 2 + (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma weighted_energy_zero_1 {n : ℕ} (φ : Space_1 n → ℝ) (y : Space_1 n) : test_function_weight φ y 0 = 0 := by
  have h : (fun j : Fin n => (0 : polynomial_family_space n → ℂ) (Sum.inl j)) = 0 := rfl
  simp only [test_function_weight, h, mem_weight_subgroup_of_block_diagonal, smul_zero, map_zero, add_zero, zero_div, zero_mul]

private lemma weighted_form_zero_1 {n : ℕ} (φ : Space_1 n → ℝ) (y : Space_1 n) : weighted_directional_form φ y 0 = 0 := by
  simp [weighted_directional_form]

theorem weighted_derivative_estimate_of_auxiliary_bounds : analytic_differential_of_matrix_and_derivative := by
  intro _ h_loc_14542 n φ α β γ R hφ hα hβ hγ hsupp h_loc_12464
  have h_integrable_19 : ∀ j, LocallyIntegrable (α j) volume := fun j => (hα j).locallyIntegrable (by norm_num)
  have h_integrable_5 : LocallyIntegrable β volume := hβ.locallyIntegrable (by norm_num)
  have h_ne_zero_920 : ∀ j l, LocallyIntegrable (γ j l) volume := fun j l => (hγ j l).locallyIntegrable (by norm_num)
  have h_loc_10657 : ∀ x : Space_1 n, R < ‖x‖ → β x = 0 := fun x hx => (hsupp x hx).1
  have h_loc_8258 : ∀ j, ∀ x : Space_1 n, R < ‖x‖ → α j x = 0 := fun j x hx => ((hsupp x hx).2 j).1
  have h_loc_16058 : ∀ j l, ∀ x : Space_1 n, R < ‖x‖ → γ j l x = 0 := fun j l x hx => ((hsupp x hx).2 j).2 l
  set u : ℕ → Space_1 n → polynomial_family_space n → ℂ := fun k =>
    lie_word_functional_of_card_bound (fun j => indexed_complex_function_transform_1 k (α j)) (indexed_complex_function_transform_1 k β) (fun j l => indexed_complex_function_transform_1 k (γ j l))
  set v : Space_1 n → polynomial_family_space n → ℂ := lie_word_functional_of_card_bound α β γ
  have hk : ∀ k, ∫ y, test_function_weight φ y (u k y) ≤ ∫ y, weighted_directional_form φ y (u k y) := by
    intro k
    have h := h_loc_14542 n φ (fun j => indexed_complex_function_transform_1 k (α j)) hφ (fun j => regularization_analytic_on_univ (h_loc_8258 j) (h_integrable_19 j) k)
    have hd : ∀ j l y, directional_derivative (indexed_complex_function_transform_1 k (α l)) y (drop_nonpos_of_zero_direction j) - directional_derivative (indexed_complex_function_transform_1 k (α j)) y (drop_nonpos_of_zero_direction l) =
        indexed_complex_function_transform_1 k (γ j l) y := fun j l y => weak_mixed_derivative_identity h_integrable_19 (fun θ hθ => (h_loc_12464 θ hθ).2 j l) k y
    have hs : ∀ y, ∑ j, exists_real_invertible_intertwiner (indexed_complex_function_transform_1 k (α j)) y (drop_nonpos_of_zero_direction j) = indexed_complex_function_transform_1 k β y :=
      regularized_divergence_identity h_integrable_19 (fun θ hθ => (h_loc_12464 θ hθ).1) k
    simp only [Finset.sum_sub_distrib, hs, hd] at h
    exact h
  have hφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hφc : Continuous (fderiv ℝ (fun z => (φ z : ℂ))) :=
    (ofRealCLM.contDiff.comp hφ).continuous_fderiv (by simp)
  have hdc : ∀ j, Continuous fun y => exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j) := fun j => by
    unfold exists_real_invertible_intertwiner; fun_prop
  set K : Set (Space_1 n) := closedBall 0 (R + 1)
  have hKc : IsCompact K := isCompact_closedBall 0 (R + 1)
  have h_le_170 := hφ.continuous
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y)) (by fun_prop)
  obtain ⟨N, hN⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ((1 + ∑ j, ‖exists_real_invertible_intertwiner (fun z => (φ z : ℂ)) y (drop_nonpos_of_zero_direction j)‖) ^ 2 + (n : ℝ) * n / 2) *
      Real.exp (-φ y)) (by fun_prop)
  have h_loc_12531 : ∀ k, ∀ y ∉ K, u k y = 0 := fun k y hy => by
    have hy' : R + 1 < ‖y‖ := by simpa [K] using hy
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact transform_zero_outside_ball (h_loc_8258 j) k y hy'
    · exact transform_zero_outside_ball h_loc_10657 k y hy'
    · exact transform_zero_outside_ball (h_loc_16058 j l) k y hy'
  have h_loc_2970 : ∀ y ∉ K, v y = 0 := fun y hy => by
    have hy' : R < ‖y‖ := by have : R + 1 < ‖y‖ := by simpa [K] using hy
                             linarith
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact h_loc_8258 j y hy'
    · exact h_loc_10657 y hy'
    · exact h_loc_16058 j l y hy'
  have hu : ∀ k i, MemLp (fun y => u k y i) 2 := fun k i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact ExtendedMassBounds.mem_lp_convolution_normalized _ (hα j)
    · exact ExtendedMassBounds.mem_lp_convolution_normalized _ hβ
    · exact ExtendedMassBounds.mem_lp_convolution_normalized _ (hγ j l)
  have wed_100 : ∀ i, MemLp (fun y => v y i) 2 := fun i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact hα j
    · exact hβ
    · exact hγ j l
  have hlim : ∀ i, Tendsto (fun k => eLpNorm (fun y => u k y i - v y i) 2 volume) atTop (𝓝 0) := by
    intro i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact tendsto_transform_error_in_mean_square (hα j)
    · exact tendsto_transform_error_in_mean_square hβ
    · exact tendsto_transform_error_in_mean_square (hγ j l)
  have hL : Tendsto (fun k => ∫ y, test_function_weight φ y (u k y)) atTop (𝓝 (∫ y, test_function_weight φ y (v y))) := by
    refine ContinuousFamilyBounds.quadratic_variation_estimate _ ?_ K (M / 2) (fun y hy a b => ?_)
      (weighted_energy_zero_1 φ) hu wed_100 h_loc_12531 h_loc_2970 hlim
    · unfold test_function_weight mem_weight_subgroup_of_block_diagonal; fun_prop
    · have hB := hM y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      simp only [test_function_weight]
      rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |mem_weight_subgroup_of_block_diagonal φ y (fun j => a (Sum.inl j)) - mem_weight_subgroup_of_block_diagonal φ y (fun j => b (Sum.inl j))| * Real.exp (-φ y)
          ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖(fun j => a (Sum.inl j)) - fun j => b (Sum.inl j)‖ *
              (‖fun j => a (Sum.inl j)‖ + ‖fun j => b (Sum.inl j)‖)) * Real.exp (-φ y) := by
            gcongr; exact quadratic_remainder_difference_bound φ y _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) * Real.exp (-φ y) := by
            gcongr
            · exact norm_restrict_left_le (a - b)
            · exact norm_restrict_left_le a
            · exact norm_restrict_left_le b
        _ = ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y) / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
        _ ≤ M / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by gcongr
  have hR : Tendsto (fun k => ∫ y, weighted_directional_form φ y (u k y)) atTop (𝓝 (∫ y, weighted_directional_form φ y (v y))) := by
    refine ContinuousFamilyBounds.quadratic_variation_estimate _ ?_ K N (fun y hy a b => ?_)
      (weighted_form_zero_1 φ) hu wed_100 h_loc_12531 h_loc_2970 hlim
    · have := hdc; unfold weighted_directional_form; fun_prop
    · refine (weighted_quadratic_difference_bound φ y a b).trans ?_
      have hB := hN y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      gcongr
  exact le_of_tendsto_of_tendsto' hL hR hk

end w_arith.Hyperbolic_1
