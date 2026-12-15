import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

def complex_weight (u : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / (‖u‖ * (1 + ‖u‖) ^ 3))

theorem kernel_lintegral_lt_top : ∫⁻ u, complex_weight u < ⊤ := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hT : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • complex_weight (Complex.polarCoord.symm p) ≤
        ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) * Set.indicator (Set.Ioo (-π) π) 1 p.2 := by
    intro p hp
    rw [polarCoord_target] at hp
    obtain ⟨h1, h2⟩ := hp
    have h_loc_21736 : (0 : ℝ) < p.1 := h1
    rw [Set.indicator_of_mem h2, Pi.one_apply, mul_one, complex_weight, Complex.norm_polarCoord_symm,
      abs_of_pos h_loc_21736, smul_eq_mul, ← ENNReal.ofReal_mul h_loc_21736.le]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs, abs_of_pos h_loc_21736, Real.rpow_neg (by positivity)]
    have : (1 + p.1) ^ (3 : ℝ) = (1 + p.1) ^ (3 : ℕ) := by norm_cast
    rw [this]
    apply le_of_eq
    field_simp
  have hG : ∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ))) < ⊤ :=
    finite_integral_one_add_norm (E := ℝ) (μ := volume) (r := 3) (by norm_num)
  have hH : ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y < ⊤ := by
    rw [lintegral_indicator measurableSet_Ioo]
    simp
  calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • complex_weight (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_mono' hT exists_ad_nilpotent_eigenvector_of_row_pairings
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_le_lintegral _ _
    _ = (∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) *
          ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul
          (show AEMeasurable (fun x : ℝ => ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) volume by
            fun_prop)
          ((measurable_one.indicator measurableSet_Ioo).aemeasurable)
    _ < ⊤ := ENNReal.mul_lt_top hG hH

theorem norm_div_dist_mul_dist_le {W x y : ℂ} {K : ℝ} (hK : 0 ≤ K) (hx : W ≠ x) (hy : W ≠ y)
    (hxy : ‖x‖ ≤ K * ‖x - y‖) :
    ‖W‖ / (‖W - x‖ * ‖W - y‖) ≤ (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) := by
  have hA : 0 < ‖W - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hB : 0 < ‖W - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have h1 : ‖W‖ ≤ ‖W - x‖ + ‖x‖ := by
    have := norm_sub_norm_le W x; linarith
  have h2 : ‖x - y‖ ≤ ‖W - x‖ + ‖W - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x W y
    rw [norm_sub_rev x W] at this; exact this
  have e : (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) =
      (K + 1) * (‖W - x‖ + ‖W - y‖) / (‖W - x‖ * ‖W - y‖) := by
    field_simp; ring
  rw [e, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

theorem quadratic_over_three_distances_le {W a b c : ℂ} {K : ℝ} (hK : 0 ≤ K) (ha : W ≠ a) (hb : W ≠ b)
    (hc : W ≠ c) (hab : ‖a‖ ≤ K * ‖a - b‖) (hac : ‖a‖ ≤ K * ‖a - c‖) (hbc : ‖b‖ ≤ K * ‖b - c‖) :
    ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) ≤
      (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by
  have hA : 0 < ‖W - a‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have hB : 0 < ‖W - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have hC : 0 < ‖W - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have hA' := hA.ne'
  have hB' := hB.ne'
  have hC' := hC.ne'
  have e : ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) =
      ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖) := by
    field_simp
  have h1 := norm_div_dist_mul_dist_le hK ha hb hab
  have h2 := norm_div_dist_mul_dist_le hK ha hc hac
  have h3 := norm_div_dist_mul_dist_le hK hb hc hbc
  rw [e]
  calc ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖)
      ≤ (K + 1) * (1 / ‖W - a‖ + 1 / ‖W - b‖) * (‖W‖ / ‖W - c‖) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (K + 1) * (‖W‖ / (‖W - a‖ * ‖W - c‖) + ‖W‖ / (‖W - b‖ * ‖W - c‖)) := by
        field_simp
    _ ≤ (K + 1) * ((K + 1) * (1 / ‖W - a‖ + 1 / ‖W - c‖) +
          (K + 1) * (1 / ‖W - b‖ + 1 / ‖W - c‖)) := by
        gcongr
    _ = (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by ring

def complex_size (u : ℂ) : ℝ := 1 / (‖u‖ * (1 + ‖u‖) ^ 3)

theorem complex_weight_nonneg (u : ℂ) : 0 ≤ complex_size u := by
  unfold complex_size; positivity

theorem inverse_distance_product_le_kernel_sum {W : ℂ} (r : Fin 4 → ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖r i - r j‖) (hW : ∀ i, W ≠ r i) :
    ∏ i, 1 / ‖W - r i‖ ≤ (4 / δ) ^ 3 * ∑ i, complex_size (W - r i) := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_min_image Finset.univ (fun i => ‖W - r i‖) Finset.univ_nonempty
  have hm0 : 0 < ‖W - r j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW j))
  have h_le_8549 : ∀ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ ≤ 4 / (δ * (1 + ‖W - r j‖)) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have h1 := hsep i j hij
    have h2 : ‖r i - r j‖ ≤ ‖W - r i‖ + ‖W - r j‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (r i) W (r j)
      rwa [norm_sub_rev (r i) W] at this
    have h3 := hj i (Finset.mem_univ _)
    have hpos : 0 < ‖W - r i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW i))
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hδ2) hm0.le]
  calc ∏ i, 1 / ‖W - r i‖ = 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    _ ≤ 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, (4 / (δ * (1 + ‖W - r j‖))) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by positivity) h_le_8549)
          (by positivity)
    _ = (4 / δ) ^ 3 * complex_size (W - r j) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp only [Finset.card_univ, Fintype.card_fin, complex_size]
        have h1 : 0 < 1 + ‖W - r j‖ := by positivity
        rw [div_pow, div_pow]
        field_simp
        rw [show (4 : ℕ) - 1 = 3 from rfl, mul_pow]
        ring
    _ ≤ (4 / δ) ^ 3 * ∑ i, complex_size (W - r i) := by
        gcongr
        exact Finset.single_le_sum (f := fun i => complex_size (W - r i))
          (fun i _ => complex_weight_nonneg _) (Finset.mem_univ j)

def complex_parameter_left : ℂ := ⟨1 / 2, √2 / 2⟩

def complex_parameter_right : ℂ := ⟨1 / 2, -(√2 / 2)⟩

def real_height_transform (u : ℝ) : ℝ := √(3 * u - 4 * u ^ 2)

def real_growth_factor_1 (u : ℝ) : ℝ := √((1 - 2 * u) ^ 2 - u)

def complex_parameter_3 (u : ℝ) : ℂ := ⟨2 * u, real_height_transform u⟩

def complex_parameter_2 (u : ℝ) : ℂ := ⟨2 * u, -real_height_transform u⟩

def real_parameter_transform (u : ℝ) : ℝ := -(1 - 2 * u) + real_growth_factor_1 u

def real_weight (u : ℝ) : ℝ := -(1 - 2 * u) - real_growth_factor_1 u

theorem fixed_complex_quadratic_factorization (W : ℂ) : (W - complex_parameter_left) * (W - complex_parameter_right) = W ^ 2 - W + 3 / 4 := by
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [complex_parameter_left, complex_parameter_right, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((√2 : ℝ) : ℂ) ^ 2) / 4) * Complex.I_sq + (1 / 4) * hs

theorem parameter_complex_quadratic_factorization {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) (W : ℂ) :
    (W - complex_parameter_3 u) * (W - complex_parameter_2 u) = W ^ 2 - 4 * u * W + 3 * u := by
  have hb : ((real_height_transform u : ℝ) : ℂ) ^ 2 = 3 * u - 4 * u ^ 2 := by
    rw [← Complex.ofReal_pow, real_height_transform, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [complex_parameter_3, complex_parameter_2, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((real_height_transform u : ℝ) : ℂ) ^ 2)) * Complex.I_sq + hb

theorem parameter_real_quadratic_factorization {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 8) (W : ℂ) :
    (W - real_parameter_transform u) * (W - real_weight u) = W ^ 2 + (2 - 4 * u) * W + u := by
  have hn : ((real_growth_factor_1 u : ℝ) : ℂ) ^ 2 = (1 - 2 * u) ^ 2 - u := by
    rw [← Complex.ofReal_pow, real_growth_factor_1, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [real_parameter_transform, real_weight]
  push_cast
  linear_combination -hn

theorem six_factor_polynomial_identity {t : ℕ} (ht : 200 ≤ t) (W : ℂ) :
    (theta_coordinate_products (t : ℂ)).eval (1 - W) = ((t : ℂ) + 1) ^ 2 * 4 *
      ((W - complex_parameter_left) * (W - complex_parameter_right)) *
      ((W - complex_parameter_3 (1 / ((t : ℝ) + 1))) * (W - complex_parameter_2 (1 / ((t : ℝ) + 1)))) *
      ((W - real_parameter_transform (1 / ((t : ℝ) + 1))) * (W - real_weight (1 / ((t : ℝ) + 1)))) := by
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  have hu0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hu1 : 1 / ((t : ℝ) + 1) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [fixed_complex_quadratic_factorization, parameter_complex_quadratic_factorization hu0 (by linarith), parameter_real_quadratic_factorization hu0 hu1]
  have eva_108 : (t : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero t
  simp only [theta_coordinate_products, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat,
    eval_one]
  push_cast
  field_simp
  ring

def complex_weight_1 (u : ℝ) (x W : ℂ) : ℝ :=
  ∑ j, complex_size (W - ![x, complex_parameter_left, complex_parameter_right, (real_weight u : ℂ)] j)

theorem four_points_pairwise_separated (x : ℂ) (d : ℝ) (hx1 : -1 / 4 ≤ x.re) (hx2 : x.re ≤ 1 / 4)
    (hd : d ≤ -1 / 2) (i j : Fin 4) (hij : i ≠ j) :
    1 / 4 ≤ ‖![x, complex_parameter_left, complex_parameter_right, (d : ℂ)] i -
      ![x, complex_parameter_left, complex_parameter_right, (d : ℂ)] j‖ := by
  have twisted_real_part_cosine_bound : ∀ p q : ℂ, (1 / 4 ≤ p.re - q.re ∨ 1 / 4 ≤ q.re - p.re) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_re_le_norm (p - q))
    rw [Complex.sub_re]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.re - q.re); linarith
  have has_fderiv_at_im_of_has_deriv_at : ∀ p q : ℂ, (1 / 4 ≤ p.im - q.im ∨ 1 / 4 ≤ q.im - p.im) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_im_le_norm (p - q))
    rw [Complex.sub_im]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.im - q.im); linarith
  have hs : (1 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (apply twisted_real_part_cosine_bound; simp [complex_parameter_left, complex_parameter_right]; first | (left; linarith) | (right; linarith))
    | (apply has_fderiv_at_im_of_has_deriv_at; simp [complex_parameter_left, complex_parameter_right]; first | (left; linarith) | (right; linarith))

theorem real_root_norm_and_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) :
    ‖complex_parameter_3 u‖ ≤ 2 * ‖complex_parameter_3 u - complex_parameter_2 u‖ ∧
    ‖complex_parameter_3 u‖ ≤ 2 * ‖complex_parameter_3 u - (real_parameter_transform u : ℂ)‖ ∧
    ‖complex_parameter_2 u‖ ≤ 2 * ‖complex_parameter_2 u - (real_parameter_transform u : ℂ)‖ ∧
    -1 / 4 ≤ real_parameter_transform u ∧ real_parameter_transform u ≤ 0 ∧ real_weight u ≤ -1 / 2 ∧
    0 ≤ 2 * u ∧ 2 * u ≤ 1 / 4 := by
  have analytic_polynomial_condition_of_special_linear : 0 ≤ real_height_transform u := Real.sqrt_nonneg _
  have hb2 : real_height_transform u ^ 2 = 3 * u - 4 * u ^ 2 := Real.sq_sqrt (by nlinarith)
  have h2u : 2 * u ≤ real_height_transform u := (Real.le_sqrt (by linarith) (by nlinarith)).2 (by nlinarith)
  have form_nonneg_of_mem : 0 ≤ real_growth_factor_1 u := Real.sqrt_nonneg _
  have hn2 : real_growth_factor_1 u ^ 2 = (1 - 2 * u) ^ 2 - u := Real.sq_sqrt (by nlinarith)
  have hna : real_growth_factor_1 u ≤ 1 - 2 * u := by nlinarith
  have hnb : 3 / 4 - 2 * u ≤ real_growth_factor_1 u := by nlinarith
  have hA : ‖complex_parameter_3 u‖ ≤ 2 * real_height_transform u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [complex_parameter_3]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg analytic_polynomial_condition_of_special_linear]; linarith
  have hB : ‖complex_parameter_2 u‖ ≤ 2 * real_height_transform u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [complex_parameter_2]
    rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg analytic_polynomial_condition_of_special_linear]; linarith
  have hAB : 2 * real_height_transform u ≤ ‖complex_parameter_3 u - complex_parameter_2 u‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, complex_parameter_3, complex_parameter_2]
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; linarith
  have hAC : real_height_transform u ≤ ‖complex_parameter_3 u - (real_parameter_transform u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, complex_parameter_3, Complex.ofReal_im, sub_zero]
    exact le_abs_self _
  have hBC : real_height_transform u ≤ ‖complex_parameter_2 u - (real_parameter_transform u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, complex_parameter_2, Complex.ofReal_im, sub_zero, abs_neg]
    exact le_abs_self _
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, by linarith, by linarith⟩
  · simp only [real_parameter_transform]; linarith
  · simp only [real_parameter_transform]; linarith
  · simp only [real_weight]; linarith

theorem local_weight_nonneg_1 (u : ℝ) (x W : ℂ) : 0 ≤ complex_weight_1 u x W :=
  Finset.sum_nonneg fun _ _ => complex_weight_nonneg _

theorem six_distance_quotient_bound {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) {W : ℂ}
    (h1 : W ≠ complex_parameter_left) (h2 : W ≠ complex_parameter_right) (ha : W ≠ complex_parameter_3 u)
    (hb : W ≠ complex_parameter_2 u) (hc : W ≠ (real_parameter_transform u : ℂ)) (hd : W ≠ (real_weight u : ℂ)) :
    ‖W‖ ^ 2 / (4 * ((‖W - complex_parameter_left‖ * ‖W - complex_parameter_right‖) *
      (‖W - complex_parameter_3 u‖ * ‖W - complex_parameter_2 u‖) *
      (‖W - (real_parameter_transform u : ℂ)‖ * ‖W - (real_weight u : ℂ)‖))) ≤
    18432 * (complex_weight_1 u (complex_parameter_3 u) W + complex_weight_1 u (complex_parameter_2 u) W +
      complex_weight_1 u (real_parameter_transform u) W) := by
  obtain ⟨hab, hac, hbc, hc1, nor_101, exists_normalized_moment_derivative, hr1, rea_104⟩ := real_root_norm_and_bounds hu0 hu1
  have prime_level_subgroup_1 := quadratic_over_three_distances_le (K := 2) (by norm_num) ha hb hc hab hac hbc
  have four : ∀ x : ℂ, -1 / 4 ≤ x.re → x.re ≤ 1 / 4 → W ≠ x →
      ∏ i, 1 / ‖W - ![x, complex_parameter_left, complex_parameter_right, (real_weight u : ℂ)] i‖ ≤
        (4 / (1 / 4)) ^ 3 * complex_weight_1 u x W := by
    intro x hx1 hx2 hx
    refine inverse_distance_product_le_kernel_sum _ (by norm_num) (by norm_num)
      (four_points_pairwise_separated x _ hx1 hx2 exists_normalized_moment_derivative) ?_
    intro i; fin_cases i <;> simpa
  have IsQuasiperiodicLift := four (complex_parameter_3 u) (by simp [complex_parameter_3]; linarith)
    (by simp [complex_parameter_3]; linarith) ha
  have ControlledFiberMap := four (complex_parameter_2 u) (by simp [complex_parameter_2]; linarith)
    (by simp [complex_parameter_2]; linarith) hb
  have AuxiliaryHypotheses := four (real_parameter_transform u) (by simp; linarith) (by simp; linarith) hc
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at IsQuasiperiodicLift ControlledFiberMap AuxiliaryHypotheses
  have valuative_approximation : 0 ≤ complex_weight_1 u (complex_parameter_3 u) W :=
    Finset.sum_nonneg fun j _ => complex_weight_nonneg _
  have RootCorootAxioms : 0 ≤ complex_weight_1 u (complex_parameter_2 u) W :=
    Finset.sum_nonneg fun j _ => complex_weight_nonneg _
  have Sc : 0 ≤ complex_weight_1 u (real_parameter_transform u) W :=
    Finset.sum_nonneg fun j _ => complex_weight_nonneg _
  have n1 : 0 < ‖W - complex_parameter_left‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have power_growth_estimate_of_le_pow : 0 < ‖W - complex_parameter_right‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  have nonarchimedean_sum_le_one_mul : 0 < ‖W - complex_parameter_3 u‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have nb : 0 < ‖W - complex_parameter_2 u‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have not_countable_image_ball : 0 < ‖W - (real_parameter_transform u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have nd : 0 < ‖W - (real_weight u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hd)
  calc ‖W‖ ^ 2 / (4 * ((‖W - complex_parameter_left‖ * ‖W - complex_parameter_right‖) *
        (‖W - complex_parameter_3 u‖ * ‖W - complex_parameter_2 u‖) *
        (‖W - (real_parameter_transform u : ℂ)‖ * ‖W - (real_weight u : ℂ)‖)))
      = ‖W‖ ^ 2 / (‖W - complex_parameter_3 u‖ * ‖W - complex_parameter_2 u‖ * ‖W - (real_parameter_transform u : ℂ)‖) *
        (1 / (4 * (‖W - complex_parameter_left‖ * ‖W - complex_parameter_right‖ * ‖W - (real_weight u : ℂ)‖))) := by
        field_simp
    _ ≤ ((2 + 1) ^ 2 * (1 / ‖W - complex_parameter_3 u‖ + 1 / ‖W - complex_parameter_2 u‖ +
          2 / ‖W - (real_parameter_transform u : ℂ)‖)) *
        (1 / (4 * (‖W - complex_parameter_left‖ * ‖W - complex_parameter_right‖ * ‖W - (real_weight u : ℂ)‖))) :=
        mul_le_mul_of_nonneg_right prime_level_subgroup_1 (by positivity)
    _ = (9 / 4) * (1 / ‖W - complex_parameter_3 u‖ * (1 / ‖W - complex_parameter_left‖) *
          (1 / ‖W - complex_parameter_right‖) * (1 / ‖W - (real_weight u : ℂ)‖) +
        1 / ‖W - complex_parameter_2 u‖ * (1 / ‖W - complex_parameter_left‖) *
          (1 / ‖W - complex_parameter_right‖) * (1 / ‖W - (real_weight u : ℂ)‖) +
        2 * (1 / ‖W - (real_parameter_transform u : ℂ)‖ * (1 / ‖W - complex_parameter_left‖) *
          (1 / ‖W - complex_parameter_right‖) * (1 / ‖W - (real_weight u : ℂ)‖))) := by
        field_simp
        ring
    _ ≤ 18432 * (complex_weight_1 u (complex_parameter_3 u) W + complex_weight_1 u (complex_parameter_2 u) W +
        complex_weight_1 u (real_parameter_transform u) W) := by
        norm_num at IsQuasiperiodicLift ControlledFiberMap AuxiliaryHypotheses ⊢
        nlinarith

theorem measurable_extended_value : Measurable complex_weight := by
  unfold complex_weight; fun_prop

theorem reflected_kernel_eq (z q : ℂ) :
    complex_weight (z - (1 - q)) = ENNReal.ofReal (complex_size ((1 - z) - q)) := by
  unfold complex_weight complex_size
  rw [show z - (1 - q) = -((1 - z) - q) by ring, norm_neg]

theorem lintegral_four_translates (P : Fin 4 → ℂ) :
    ∫⁻ z, ∑ j, complex_weight (z - (1 - P j)) = 4 * ∫⁻ u, complex_weight u := by
  rw [lintegral_finsetSum (f := fun j z => complex_weight (z - (1 - P j))) _
    (fun j _ => measurable_extended_value.comp (measurable_sub_const _))]
  simp only [lintegral_sub_right_eq_self complex_weight]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem translated_kernel_eq_of_real (u : ℝ) (x z : ℂ) :
    ∑ j, complex_weight (z - (1 - ![x, complex_parameter_left, complex_parameter_right, (real_weight u : ℂ)] j)) =
      ENNReal.ofReal (complex_weight_1 u x (1 - z)) := by
  rw [complex_weight_1, ENNReal.ofReal_sum_of_nonneg (fun j _ => complex_weight_nonneg _)]
  simp only [reflected_kernel_eq]

theorem valuation_compatibility_law_1 : local_valuation_condition_8 := by
  obtain ⟨κ, h_loc_8506, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ∫⁻ u, complex_weight u = ENNReal.ofReal κ :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal kernel_lintegral_lt_top.ne).symm⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (884736 * κ)
  refine ⟨n + 1, 200, by omega, fun t ht => ?_⟩
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / ((t : ℝ) + 1) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 / 200 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hfin : ({1 - complex_parameter_left, 1 - complex_parameter_right, 1 - complex_parameter_3 u, 1 - complex_parameter_2 u,
      1 - (real_parameter_transform u : ℂ), 1 - (real_weight u : ℂ)} : Set ℂ).Finite := Set.toFinite _
  have hae := measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero (volume : Measure ℂ))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : ∀ᵐ z ∂(volume : Measure ℂ),
      ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 / ‖(theta_coordinate_products (t : ℂ)).eval z‖ₑ ≤
      ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, complex_weight (z - (1 - ![complex_parameter_3 u, complex_parameter_left, complex_parameter_right,
            (real_weight u : ℂ)] j)) +
         ∑ j, complex_weight (z - (1 - ![complex_parameter_2 u, complex_parameter_left, complex_parameter_right,
            (real_weight u : ℂ)] j)) +
         ∑ j, complex_weight (z - (1 - ![(real_parameter_transform u : ℂ), complex_parameter_left, complex_parameter_right,
            (real_weight u : ℂ)] j))) := by
    filter_upwards [hae] with z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, norm_sub_real_le_one_add_im, analytic_action_of_algebraic_data, zc, conjugate_matrix_action_bound⟩ := hz
    have tez_100 : 1 - z ≠ complex_parameter_left := fun h => map_zeta_ratio_inv_action (by rw [← h]; ring)
    have twm_100 : 1 - z ≠ complex_parameter_right := fun h => determinant_product_equations_of_fintype (by rw [← h]; ring)
    have weight_add : 1 - z ≠ complex_parameter_3 u := fun h => norm_sub_real_le_one_add_im (by rw [← h]; ring)
    have exists_diagonalizing_matrix : 1 - z ≠ complex_parameter_2 u := fun h => analytic_action_of_algebraic_data (by rw [← h]; ring)
    have exists_bounded_analytic_order : 1 - z ≠ (real_parameter_transform u : ℂ) := fun h => zc (by rw [← h]; ring)
    have wd : 1 - z ≠ (real_weight u : ℂ) := fun h => conjugate_matrix_action_bound (by rw [← h]; ring)
    have R := six_distance_quotient_bound hu0 hu1 tez_100 twm_100 weight_add exists_diagonalizing_matrix exists_bounded_analytic_order wd
    have e := six_factor_polynomial_identity ht (1 - z)
    rw [sub_sub_cancel, ← hu] at e
    rw [translated_kernel_eq_of_real, translated_kernel_eq_of_real, translated_kernel_eq_of_real,
      ← ENNReal.ofReal_add (local_weight_nonneg_1 _ _ _) (local_weight_nonneg_1 _ _ _),
      ← ENNReal.ofReal_add (add_nonneg (local_weight_nonneg_1 _ _ _) (local_weight_nonneg_1 _ _ _))
        (local_weight_nonneg_1 _ _ _),
      ← ENNReal.ofReal_mul (by positivity), e, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    have n1 : 0 < ‖1 - z - complex_parameter_left‖ := norm_pos_iff.2 (sub_ne_zero.2 tez_100)
    have power_growth_estimate_of_le_pow : 0 < ‖1 - z - complex_parameter_right‖ := norm_pos_iff.2 (sub_ne_zero.2 twm_100)
    have nonarchimedean_sum_le_one_mul : 0 < ‖1 - z - complex_parameter_3 u‖ := norm_pos_iff.2 (sub_ne_zero.2 weight_add)
    have nb : 0 < ‖1 - z - complex_parameter_2 u‖ := norm_pos_iff.2 (sub_ne_zero.2 exists_diagonalizing_matrix)
    have not_countable_image_ball : 0 < ‖1 - z - (real_parameter_transform u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 exists_bounded_analytic_order)
    have nd : 0 < ‖1 - z - (real_weight u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 wd)
    have height_comparison_of_auxiliary_hypotheses : ‖(t : ℂ) + 1‖ = (t : ℝ) + 1 := by
      rw [show (t : ℂ) + 1 = ((t + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    have hpz : ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ =
        (t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖ := by
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one, norm_mul, norm_div,
        Complex.norm_natCast]
      rw [norm_sub_rev z 1]; push_cast; ring
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [← ENNReal.ofReal_div_of_pos (by
      simp only [norm_mul, norm_pow, height_comparison_of_auxiliary_hypotheses, h4]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (by norm_num)) (mul_pos n1 power_growth_estimate_of_le_pow))
        (mul_pos nonarchimedean_sum_le_one_mul nb)) (mul_pos not_countable_image_ball nd))]
    apply ENNReal.ofReal_le_ofReal
    rw [hpz]
    simp only [norm_mul, norm_pow, height_comparison_of_auxiliary_hypotheses, h4]
    have hT : ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; nlinarith
    calc ((t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖) ^ 2 / (((t : ℝ) + 1) ^ 2 * 4 *
          (‖1 - z - complex_parameter_left‖ * ‖1 - z - complex_parameter_right‖) *
          (‖1 - z - complex_parameter_3 u‖ * ‖1 - z - complex_parameter_2 u‖) *
          (‖1 - z - (real_parameter_transform u : ℂ)‖ * ‖1 - z - (real_weight u : ℂ)‖))
        = ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) *
          (‖1 - z‖ ^ 2 / (4 * ((‖1 - z - complex_parameter_left‖ * ‖1 - z - complex_parameter_right‖) *
          (‖1 - z - complex_parameter_3 u‖ * ‖1 - z - complex_parameter_2 u‖) *
          (‖1 - z - (real_parameter_transform u : ℂ)‖ * ‖1 - z - (real_weight u : ℂ)‖)))) := by
          field_simp
      _ ≤ 1 * (1 / ((n : ℝ) + 1) ^ 2) *
          (18432 * (complex_weight_1 u (complex_parameter_3 u) (1 - z) +
            complex_weight_1 u (complex_parameter_2 u) (1 - z) +
            complex_weight_1 u (real_parameter_transform u) (1 - z))) := by
          gcongr
      _ = 18432 / ((n : ℝ) + 1) ^ 2 * (complex_weight_1 u (complex_parameter_3 u) (1 - z) +
            complex_weight_1 u (complex_parameter_2 u) (1 - z) +
            complex_weight_1 u (real_parameter_transform u) (1 - z)) := by ring
  have hmeas : ∀ x : ℂ, Measurable fun z : ℂ =>
      ∑ j, complex_weight (z - (1 - ![x, complex_parameter_left, complex_parameter_right, (real_weight u : ℂ)] j)) :=
    fun x => Finset.measurable_sum _ fun j _ => measurable_extended_value.comp (measurable_id.sub_const _)
  unfold paired_integrals_eq_diagonal
  calc 4 * ∫⁻ z, ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 /
        ‖(theta_coordinate_products (t : ℂ)).eval z‖ₑ
      ≤ 4 * ∫⁻ z, ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, complex_weight (z - (1 - ![complex_parameter_3 u, complex_parameter_left, complex_parameter_right,
            (real_weight u : ℂ)] j)) +
         ∑ j, complex_weight (z - (1 - ![complex_parameter_2 u, complex_parameter_left, complex_parameter_right,
            (real_weight u : ℂ)] j)) +
         ∑ j, complex_weight (z - (1 - ![(real_parameter_transform u : ℂ), complex_parameter_left, complex_parameter_right,
            (real_weight u : ℂ)] j))) := by
        gcongr 4 * ?_
        exact lintegral_mono_ae key
    _ = ENNReal.ofReal (4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 *
          κ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (hmeas _),
          lintegral_add_right _ (hmeas _), lintegral_four_translates, lintegral_four_translates, lintegral_four_translates, hκ,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        rw [show 4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 * κ =
          884736 * κ / ((n : ℝ) + 1) ^ 2 by ring,
          div_le_one (by positivity)]
        nlinarith
    _ = 1 := ENNReal.ofReal_one

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
