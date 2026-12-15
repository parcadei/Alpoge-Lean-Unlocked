import P.PrimeQuotientSubstitutionRelations_M50856

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 analytic_map_measure_condition)

variable {n : ℕ}

private def rescale_coordinates (h_loc_4676 : Space_1 n) (ρ : Fin n → ℝ) (w : Space_1 n) : Space_1 n := fun i => h_loc_4676 i + (ρ i : ℂ) * w i

private lemma differentiable_affine_chart (h_loc_4676 : Space_1 n) (ρ : Fin n → ℝ) : Differentiable ℂ (rescale_coordinates h_loc_4676 ρ) := by
  unfold rescale_coordinates
  exact differentiable_pi.2 fun i => (differentiable_const _).add
    ((differentiable_const _).mul (differentiable_apply i))

private def coordinate_affine_measurable_equiv (h_loc_4676 : Space_1 n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) : Space_1 n ≃ᵐ Space_1 n where
  toFun := rescale_coordinates h_loc_4676 ρ
  invFun z i := (z i - h_loc_4676 i) / ρ i
  left_inv w := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [rescale_coordinates]
    field_simp
    ring
  right_inv z := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [rescale_coordinates]
    field_simp
    ring
  measurable_toFun := (differentiable_affine_chart h_loc_4676 ρ).continuous.measurable
  measurable_invFun := by
    change Measurable fun (z : Space_1 n) (i : Fin n) => (z i - h_loc_4676 i) / (ρ i : ℂ)
    exact Measurable.of_eval fun i => ((measurable_pi_apply i).sub_const _).div_const _

private lemma map_volume_complex_affine (a : ℂ) {r : ℝ} (hr : r ≠ 0) :
    (volume : Measure ℂ).map (fun z => a + (r : ℂ) * z) = ENNReal.ofReal (r ^ 2)⁻¹ • volume := by
  have h : (fun z : ℂ => a + (r : ℂ) * z) = (a + ·) ∘ (r • ·) := by
    funext z
    simp [Complex.real_smul]
  rw [h, ← Measure.map_map (measurable_const_add a) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr, Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self,
    Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
  exact (measurable_const_add a).aemeasurable

private lemma sigma_finite_smul_volume (c : ℝ) : SigmaFinite (ENNReal.ofReal c • (volume : Measure ℂ)) := by
  rw [show ENNReal.ofReal c • (volume : Measure ℂ) = c.toNNReal • volume from (ENNReal.smul_def _ _).symm]
  infer_instance

private lemma map_volume_coordinate_affine (h_loc_4676 : Space_1 n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) :
    (volume : Measure (Space_1 n)).map (rescale_coordinates h_loc_4676 ρ) = (∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹) • volume := by
  have hσ : ∀ i, SigmaFinite ((volume : Measure ℂ).map (fun z => h_loc_4676 i + (ρ i : ℂ) * z)) := fun i => by
    rw [map_volume_complex_affine _ (hρ i)]
    exact sigma_finite_smul_volume _
  have key := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure ℂ))
    (f := fun i z => h_loc_4676 i + (ρ i : ℂ) * z) (fun i => by fun_prop)
  have hσ' : ∀ i, SigmaFinite (ENNReal.ofReal (ρ i ^ 2)⁻¹ • (volume : Measure ℂ)) := fun i =>
    sigma_finite_smul_volume _
  simp only [map_volume_complex_affine _ (hρ _)] at key
  change (Measure.pi fun _ : Fin n => (volume : Measure ℂ)).map (rescale_coordinates h_loc_4676 ρ) = _
  rw [show rescale_coordinates h_loc_4676 ρ = fun x i => h_loc_4676 i + (ρ i : ℂ) * x i from rfl, key]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, volume_pi, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

private lemma lintegral_affine_ball (h_loc_4676 : Space_1 n) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (f : Space_1 n → ℝ≥0∞) :
    ∫⁻ z in map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ, f z = (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∫⁻ w in ball 0 1, f (rescale_coordinates h_loc_4676 ρ w) := by
  have h_loc_17569 : ∀ i, ρ i ≠ 0 := fun i => (hρ i).ne'
  set e := coordinate_affine_measurable_equiv h_loc_4676 h_loc_17569
  have height_bound_prod : (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_pos (hρ i) 2).ne', ENNReal.ofReal_one]
  have hvol : (volume : Measure (Space_1 n)) = (∏ i, ENNReal.ofReal (ρ i ^ 2)) • volume.map e := by
    rw [show (e : Space_1 n → Space_1 n) = rescale_coordinates h_loc_4676 ρ from rfl, map_volume_coordinate_affine h_loc_4676 h_loc_17569, smul_smul, height_bound_prod,
      one_smul]
  have hpre : e ⁻¹' map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ = ball 0 1 := by
    ext w
    simp only [mem_preimage, map_pow_and_aeval_of_map_mul_right, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    change (∀ i, ‖h_loc_4676 i + (ρ i : ℂ) * w i - h_loc_4676 i‖ < ρ i) ↔ _
    refine forall_congr' fun i => ?_
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_iff_lt_one_right (hρ i)
  conv_lhs => rw [hvol]
  rw [Measure.restrict_smul, lintegral_smul_measure, e.restrict_map, lintegral_map_equiv, hpre]
  rfl

private lemma one_le_volume_unit_ball : 1 ≤ volume (ball (0 : Space_1 n) 1) := by
  rw [ball_pi _ one_pos, volume_pi_pi]
  refine Finset.one_le_prod fun i _ => ?_
  rw [Complex.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have : (1 : ℝ≥0) ≤ NNReal.pi := by
    rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]
    linarith [Real.pi_gt_three]
  exact_mod_cast this

private lemma differentiable_mv_polynomial_eval_3 (Δ : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : Space_1 n => MvPolynomial.eval ζ Δ := by
  induction Δ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

theorem complex_differentiability_condition_holds : complex_differentiability_condition_1 := by
  intro integral_of_derivation_valuation_bounds differentiability_condition_13 connected n h_loc_4676 ρ Δ F hρ hΔ hF
  by_cases htop : ∫⁻ ζ in {ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 = ⊤
  · rw [htop]
    exact le_top
  have h_ne_zero_829 : Δ ≠ 0 := by
    rintro rfl
    simp at hΔ
  have hopen : IsOpen (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ) := by
    have : map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ = ⋂ i, (fun ζ : Space_1 n => ‖ζ i - h_loc_4676 i‖) ⁻¹' Iio (ρ i) := by
      ext ζ
      simp [map_pow_and_aeval_of_map_mul_right]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (by fun_prop)
  have hcont : Continuous fun ζ : Space_1 n => MvPolynomial.eval ζ Δ := (differentiable_mv_polynomial_eval_3 Δ).continuous
  have h_loc_7408 : IsOpen {ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ | MvPolynomial.eval ζ Δ ≠ 0} :=
    hopen.inter (isOpen_ne_fun hcont continuous_const)
  obtain ⟨nonvanishing_on_closed_ball_of_frequently, h_loc_13536, -⟩ := connected n (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ) Δ hopen h_ne_zero_829
  obtain ⟨g, hg, constantH_1⟩ := differentiability_condition_13 n (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ) (fun ζ => MvPolynomial.eval ζ Δ) F hopen
    (differentiable_mv_polynomial_eval_3 Δ).differentiableOn nonvanishing_on_closed_ball_of_frequently hF fun _ _ =>
      ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) (lt_top_iff_ne_top.2 htop)⟩
  have h_loc_21639 : h_loc_4676 ∈ {ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ | MvPolynomial.eval ζ Δ ≠ 0} := ⟨fun i => by simpa using hρ i, hΔ⟩
  have hint : ∫⁻ ζ in {ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 =
      ∫⁻ ζ in map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ, ENNReal.ofReal (‖g ζ‖ ^ 2) := by
    rw [setLIntegral_congr_fun h_loc_7408.measurableSet fun ζ hζ => by rw [← constantH_1 hζ]]
    refine setLIntegral_congr (ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (sep_subset _ _), measure_empty], measure_mono_null (fun ζ hζ => ?_) h_loc_13536⟩) |>.trans
      (lintegral_congr fun ζ => ?_)
    · by_contra h
      exact hζ.2 ⟨hζ.1, h⟩
    · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hint, lintegral_affine_ball h_loc_4676 hρ]
  set G := fun w => g (rescale_coordinates h_loc_4676 ρ w)
  have hmaps : MapsTo (rescale_coordinates h_loc_4676 ρ) (ball 0 1) (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ) := fun w hw i => by
    have hw' : ‖w i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm w i) (mem_ball_zero_iff.1 hw)
    change ‖h_loc_4676 i + (ρ i : ℂ) * w i - h_loc_4676 i‖ < ρ i
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_of_lt_one_right (hρ i) hw'
  have hG : DifferentiableOn ℂ G (ball 0 1) :=
    hg.comp (differentiable_affine_chart h_loc_4676 ρ).differentiableOn hmaps
  have h_loc_21451 := ((integral_of_derivation_valuation_bounds n (ball 0 1) isOpen_ball).1 G hG).2 0 1 one_pos subset_rfl
  have hne_106 : G 0 = F h_loc_4676 := by
    have : rescale_coordinates h_loc_4676 ρ 0 = h_loc_4676 := by
      funext i
      simp [rescale_coordinates]
    simp only [G, this]
    exact constantH_1 h_loc_21639
  rw [hne_106] at h_loc_21451
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity,
    mul_comm (∏ i, _)]
  gcongr
  calc ENNReal.ofReal (‖F h_loc_4676‖ ^ 2) = ENNReal.ofReal (‖F h_loc_4676‖ ^ 2) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (‖F h_loc_4676‖ ^ 2) * volume (ball (0 : Space_1 n) 1) := by gcongr; exact one_le_volume_unit_ball
    _ ≤ _ := h_loc_21451

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
