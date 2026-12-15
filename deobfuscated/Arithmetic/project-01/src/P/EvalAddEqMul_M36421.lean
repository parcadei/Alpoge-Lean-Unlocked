import Mathlib
import P.PolynomialAtlasHypotheses_M98368
import P.DifferentialCoverTransform_M60410
import P.DerivEqSubBaseValue_M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P

open Filter Topology

noncomputable section

namespace ComplexAnalyticFunctions

theorem product_coefficient_factor_ne_zero (u : ℂ) : eval_product_coeff_relation u ≠ 0 := Complex.exp_ne_zero _

theorem eval_add_eq_mul (a b : ℂ) : eval_product_coeff_relation (a + b) = eval_product_coeff_relation a * eval_product_coeff_relation b := by
  unfold eval_product_coeff_relation
  rw [mul_add, Complex.exp_add]

theorem character_nat_mul_2 (n : ℕ) (u : ℂ) : eval_product_coeff_relation ((n : ℂ) * u) = eval_product_coeff_relation u ^ n := by
  unfold eval_product_coeff_relation
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem eventually_nome_of_small_norm {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∃ pol_105 : ℝ, ∀ u : ℂ, pol_105 ≤ u.im → P (eval_product_coeff_relation u) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  refine ⟨-Real.log ε / (2 * Real.pi) + 1, fun u hu => hball ?_⟩
  rw [dist_zero_right, norm_q_param_1]
  have hpos : 0 < 2 * Real.pi := by positivity
  have h1 : -Real.log ε / (2 * Real.pi) < u.im := by linarith
  rw [div_lt_iff₀ hpos] at h1
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

theorem eventually_nome_of_nhds {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ pol_105 : ℝ, ∀ u : ℂ, pol_105 ≤ u.im → P (eval_product_coeff_relation u) := by
  obtain ⟨pol_105, hY⟩ := eventually_nome_of_small_norm (eventually_nhdsWithin_iff.mp hP)
  exact ⟨pol_105, fun u hu => hY u hu (product_coefficient_factor_ne_zero u)⟩

theorem tendsto_pow_punctured_zero_1 (N : ℕ) (hN : N ≠ 0) :
    Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (tendsto_complex_pow_zero N hN).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero N hs

theorem analytic_quotient_or_vanishing_reciprocal (a b : ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hne_101 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), b z = 0) :
    (∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), a s / b s = y s) ∨
      ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ a s / b s = (y s)⁻¹ := by
  obtain ⟨q, ub, valuation_polynomial_data, h_ne_zero_243, hbq⟩ := hb.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne_101
  have h_loc_3070 : ∀ᶠ s in 𝓝 (0 : ℂ), ub s ≠ 0 := valuation_polynomial_data.continuousAt.eventually_ne h_ne_zero_243
  by_cases h_loc_21498 : ∀ᶠ z in 𝓝 (0 : ℂ), a z = 0
  · left
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [nhdsWithin_le_nhds h_loc_21498] with s hs
    rw [hs, zero_div]
  obtain ⟨p, transform_germ_index, hua, h_arg_7694, hap⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h_loc_21498
  have h_loc_2743 : ∀ᶠ s in 𝓝 (0 : ℂ), transform_germ_index s ≠ 0 := hua.continuousAt.eventually_ne h_arg_7694
  rcases le_or_gt q p with hqp | hpq
  · left
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    refine ⟨fun s => s ^ d * transform_germ_index s / ub s, ((analyticAt_id.pow d).mul hua).div valuation_polynomial_data h_ne_zero_243, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds h_loc_3070,
      self_mem_nhdsWithin] with s h1 h2 h3 h4
    have h_loc_2751 : s ≠ 0 := h4
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul, pow_add]
    field_simp
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    refine ⟨fun s => s ^ (d + 1) * ub s / transform_germ_index s, ((analyticAt_id.pow (d + 1)).mul valuation_polynomial_data).div hua
      h_arg_7694, by simp, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds h_loc_3070,
      nhdsWithin_le_nhds h_loc_2743, self_mem_nhdsWithin] with s h1 h2 h3 h_loc_24669 h4
    have h_loc_2751 : s ≠ 0 := h4
    refine ⟨by simp [h_loc_2751, h3, h_loc_24669], ?_⟩
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul]
    rw [show p + d + 1 = p + (d + 1) by ring, pow_add]
    field_simp

theorem exists_strictly_differentiable_linearization (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (hw0 : w 0 ≠ 0) :
    ∃ base_change_morphism : ℂ → ℂ, AnalyticAt ℂ base_change_morphism 0 ∧ ∀ᶠ s in 𝓝 0, eval_product_coeff_relation (base_change_morphism s) = w s := by
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun s => (Complex.log (w 0) + Complex.log (w s / w 0)) / (2 * Real.pi * Complex.I),
    ?_, ?_⟩
  · apply AnalyticAt.div _ analyticAt_const h2
    apply analyticAt_const.add
    apply AnalyticAt.clog (hw.div analyticAt_const hw0)
    show w 0 / w 0 ∈ Complex.slitPlane
    rw [div_self hw0]
    exact Complex.one_mem_slitPlane
  · filter_upwards [hw.continuousAt.eventually_ne hw0] with s hs
    unfold eval_product_coeff_relation
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((Complex.log (w 0) + Complex.log (w s / w 0)) /
        (2 * Real.pi * Complex.I)) = Complex.log (w 0) + Complex.log (w s / w 0) by
      field_simp]
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log (div_ne_zero hs hw0)]
    field_simp

theorem is_open_matrix_point_locus : IsOpen matrix_point_compatibility := isOpen_lt continuous_const Complex.continuous_im

theorem matrix_point_compatibility_preconnected : IsPreconnected matrix_point_compatibility := by
  have h := (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have e : {w : ℂ | (0 : ℝ) < Complex.imLm w} = matrix_point_compatibility := by
    ext w
    simp [matrix_point_compatibility]
  rwa [e] at h

theorem imag_real_mul_i (y : ℝ) : ((y : ℂ) * Complex.I).im = y := by simp

theorem exists_imaginary_part_threshold (hJ1 : complex_sequence_estimate) (hJ2 : mutual_dependence_and_separation_1) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L s = y s) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : Pol_101), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ pol_105 : ℝ,
      ∀ u : ℂ, pol_105 ≤ u.im → L (eval_product_coeff_relation u ^ ((e * m : ℕ+) : ℕ)) = complex_differential_factor ((e' : ℂ) * u + fif_100 φ (eval_product_coeff_relation u)) := by
  obtain ⟨h_lt_532, h_le_4907⟩ := hJ2 (y 0)
  set z0 : ℂ := (h_lt_532 : ℂ) with h_arg_14126
  have h_loc_8439 : z0 ∈ matrix_point_compatibility := by
    show 0 < (h_lt_532 : ℂ).im
    simpa using h_lt_532.im_pos
  have hAn : AnalyticOnNhd ℂ complex_differential_factor matrix_point_compatibility := hJ1.1.1.analyticOnNhd is_open_matrix_point_locus
  have h_loc_14495 : complex_differential_factor z0 = y 0 := by rw [h_arg_14126, complex_restrict_upper_half_plane, h_le_4907]
  have hH : AnalyticAt ℂ (fun t => complex_differential_factor (z0 + t) - y 0) 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ => z0 + t) 0 := by fun_prop
    exact ((hAn z0 h_loc_8439).comp_of_eq h1 (by simp)).sub analyticAt_const
  have h_ne_zero_173 : complex_differential_factor (z0 + 0) - y 0 = 0 := by rw [add_zero, h_loc_14495, sub_self]
  have eva_108 : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), complex_differential_factor (z0 + t) - y 0 = 0 := by
    intro hz
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      have h1 := ((continuous_sub_right z0).tendsto z0)
      rwa [sub_self] at h1
    have exi_115 : complex_differential_factor =ᶠ[𝓝 z0] fun _ => y 0 := by
      filter_upwards [hT.eventually hz] with w hw
      rw [show z0 + (w - z0) = w by ring, sub_eq_zero] at hw
      exact hw
    have h_loc_5482 := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const matrix_point_compatibility_preconnected
      h_loc_8439 exi_115
    obtain ⟨pol_105, C, hY⟩ := hJ1.2.2.2.2.2
    set integer_constraint_entry : ℝ := max (max pol_105 1) ((C + Real.log ‖y 0‖ + 1) / (2 * Real.pi)) with hyv
    have hpos : 0 < 2 * Real.pi := by positivity
    have h1 : pol_105 ≤ integer_constraint_entry := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : 1 ≤ integer_constraint_entry := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : (C + Real.log ‖y 0‖ + 1) / (2 * Real.pi) ≤ integer_constraint_entry := le_max_right _ _
    rw [div_le_iff₀ hpos] at h3
    have hmem : ((integer_constraint_entry : ℂ) * Complex.I) ∈ matrix_point_compatibility := by
      show 0 < ((integer_constraint_entry : ℂ) * Complex.I).im
      rw [imag_real_mul_i]
      linarith
    have hb := (hY ((integer_constraint_entry : ℂ) * Complex.I) (by rw [imag_real_mul_i]; exact h1)).2
    rw [h_loc_5482 hmem, imag_real_mul_i] at hb
    linarith
  obtain ⟨m0, ψ, hψ, h_ne_zero_999, hcomp⟩ := exists_analytic_ramified_lift (fun t => complex_differential_factor (z0 + t) - y 0) (fun s => y s - y 0)
    hH (hy.sub analyticAt_const) h_ne_zero_173 (sub_self _) eva_108
  refine ⟨m0, fun m => ?_⟩
  have hφ : AnalyticAt ℂ (fun s => z0 + ψ (s ^ (m : ℕ))) 0 :=
    analyticAt_const.add (analytic_at_comp_power ψ hψ m (PNat.ne_zero m))
  refine ⟨0, analytic_atlas _ hφ, Or.inr ?_, ?_⟩
  · rw [ev_analytic_germ]
    show 0 < (z0 + ψ ((0 : ℂ) ^ (m : ℕ))).im
    rw [zero_pow (PNat.ne_zero m), h_ne_zero_999, add_zero]
    exact h_loc_8439
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L (s ^ ((m0 * m : ℕ+) : ℕ)) = complex_differential_factor (fif_100 (analytic_atlas _ hφ) s) := by
    filter_upwards [(tendsto_pow_punctured_zero_1 _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (analytic_representative_eventually_eq _ hφ),
      nhdsWithin_le_nhds ((tendsto_complex_pow_zero (m : ℕ) (PNat.ne_zero m)).eventually hcomp)]
      with s h1 h2 h3
    rw [h1, h2]
    simp only [sub_left_inj] at h3
    rw [h3, ← pow_mul, hN]
  obtain ⟨pol_105, h_mem_1528⟩ := eventually_nome_of_nhds hP
  refine ⟨pol_105, fun u hu => ?_⟩
  rw [Nat.cast_zero, zero_mul, zero_add]
  exact h_mem_1528 u hu

theorem exists_uniform_imaginary_threshold (hJ1 : complex_sequence_estimate) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ L s = (y s)⁻¹) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : Pol_101), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ pol_105 : ℝ,
      ∀ u : ℂ, pol_105 ≤ u.im → L (eval_product_coeff_relation u ^ ((e * m : ℕ+) : ℕ)) = complex_differential_factor ((e' : ℂ) * u + fif_100 φ (eval_product_coeff_relation u)) := by
  have h_analytic_35 : AnalyticAt ℂ finite_point_modification 0 := hJ1.2.2.2.1
  have hI0 : finite_point_modification 0 = 0 := hJ1.2.2.2.2.1
  obtain ⟨pol_105, C, hY⟩ := hJ1.2.2.2.2.2
  have eva_108 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), finite_point_modification z = 0 := by
    intro hz
    obtain ⟨AnalyticPolynomials_1, h_le_6454⟩ := eventually_nome_of_small_norm hz
    have h1 : pol_105 ≤ ((max pol_105 AnalyticPolynomials_1 : ℝ) * Complex.I : ℂ).im := by
      rw [imag_real_mul_i]; exact le_max_left _ _
    have h2 : AnalyticPolynomials_1 ≤ ((max pol_105 AnalyticPolynomials_1 : ℝ) * Complex.I : ℂ).im := by
      rw [imag_real_mul_i]; exact le_max_right _ _
    have h3 := (hY _ h1).1
    rw [h_le_6454 _ h2, mul_zero] at h3
    exact zero_ne_one h3
  obtain ⟨m0, ψ, hψ, h_ne_zero_999, hcomp⟩ := exists_analytic_ramified_lift finite_point_modification y h_analytic_35 hy hI0 hy0 eva_108
  have h_loc_12691 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = 0 := by
    intro hz
    have hE : ∀ᶠ s in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hcomp,
        (tendsto_pow_punctured_zero_1 _ (PNat.ne_zero m0)).eventually hL] with s h1 h2 h3
      rw [h1, hI0] at h2
      exact h3.1 h2.symm
    obtain ⟨_, h⟩ := hE.exists
    exact h
  obtain ⟨k, w, hw, hw0, h_loc_17515⟩ := hψ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h_loc_12691
  have hk : k ≠ 0 := by
    rintro rfl
    have h1 := h_loc_17515.self_of_nhds
    rw [h_ne_zero_999, sub_zero, pow_zero, one_smul] at h1
    exact hw0 h1.symm
  obtain ⟨base_change_morphism, h_le_170, hee⟩ := exists_strictly_differentiable_linearization w hw hw0
  refine ⟨m0, fun m => ?_⟩
  have hm : (m : ℕ) ≠ 0 := PNat.ne_zero m
  have hφ : AnalyticAt ℂ (fun s => base_change_morphism (s ^ (m : ℕ))) 0 := analytic_at_comp_power base_change_morphism h_le_170 m hm
  refine ⟨k * m, analytic_atlas _ hφ, Or.inl (Nat.pos_of_ne_zero (mul_ne_zero hk hm)), ?_⟩
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  set B : ℝ := ‖base_change_morphism 0‖ + 1 with hB
  have noe_100 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖base_change_morphism t‖ < B :=
    h_le_170.continuousAt.norm.tendsto.eventually_lt_const (by rw [hB]; linarith)
  have hTm := tendsto_complex_pow_zero (m : ℕ) hm
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      fif_100 (analytic_atlas _ hφ) s = base_change_morphism (s ^ (m : ℕ)) ∧
      ψ (s ^ (m : ℕ)) = (s ^ (m : ℕ) - 0) ^ k • w (s ^ (m : ℕ)) ∧
      eval_product_coeff_relation (base_change_morphism (s ^ (m : ℕ))) = w (s ^ (m : ℕ)) ∧
      finite_point_modification (ψ (s ^ (m : ℕ))) = y ((s ^ (m : ℕ)) ^ (m0 : ℕ)) ∧
      L (s ^ ((m0 * m : ℕ+) : ℕ)) = (y (s ^ ((m0 * m : ℕ+) : ℕ)))⁻¹ ∧
      ‖base_change_morphism (s ^ (m : ℕ))‖ < B := by
    filter_upwards [nhdsWithin_le_nhds (analytic_representative_eventually_eq _ hφ), nhdsWithin_le_nhds (hTm.eventually h_loc_17515),
      nhdsWithin_le_nhds (hTm.eventually hee), nhdsWithin_le_nhds (hTm.eventually hcomp),
      (tendsto_pow_punctured_zero_1 _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (hTm.eventually noe_100)] with s h1 h2 h3 h4 h5 abv_100
    exact ⟨h1, h2, h3, h4, h5.2, abv_100⟩
  obtain ⟨AnalyticPolynomials_1, h_le_6454⟩ := eventually_nome_of_nhds hP
  refine ⟨max (max AnalyticPolynomials_1 0) (pol_105 + B), fun u hu => ?_⟩
  have hu1 : AnalyticPolynomials_1 ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu0 : 0 ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu2 : pol_105 + B ≤ u.im := le_trans (le_max_right _ _) hu
  obtain ⟨h1, h2, h3, h4, h5, abv_100⟩ := h_le_6454 u hu1
  set q := eval_product_coeff_relation u with hq
  set z : ℂ := ((k * m : ℕ) : ℂ) * u + fif_100 (analytic_atlas _ hφ) q with hz
  have h_loc_6870 : eval_product_coeff_relation z = ψ (q ^ (m : ℕ)) := by
    rw [hz, eval_add_eq_mul, character_nat_mul_2, h1, h3, h2, ← hq, sub_zero, smul_eq_mul, ← pow_mul, mul_comm k]
  have h_loc_24426 : pol_105 ≤ z.im := by
    have e1 : z.im = ((k * m : ℕ) : ℝ) * u.im + (base_change_morphism (q ^ (m : ℕ))).im := by
      rw [hz, h1, Complex.add_im, Complex.mul_im]
      simp
    have e2 : 1 ≤ ((k * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hk hm)
    have spe_100 : u.im ≤ ((k * m : ℕ) : ℝ) * u.im := le_mul_of_one_le_left hu0 e2
    have finite_prime_condition_of_max_valuation_diff : -‖base_change_morphism (q ^ (m : ℕ))‖ ≤ (base_change_morphism (q ^ (m : ℕ))).im :=
      neg_le_of_abs_le (Complex.abs_im_le_norm _)
    rw [e1]
    linarith
  have hj := (hY z h_loc_24426).1
  rw [h_loc_6870, h4, ← pow_mul, ← hN] at hj
  rw [h5]
  exact (eq_inv_of_mul_eq_one_left hj).symm

theorem analytic_estimate_of_separation (hJ1 : complex_sequence_estimate) (hJ2 : mutual_dependence_and_separation_1) : analytic_differential_hypothesis_4 := by
  intro a b hb
  obtain ⟨a', ha', period_pairing_add_left_1, -⟩ := differential_cover_transform a
  obtain ⟨b', hb', hfb, -⟩ := differential_cover_transform b
  have hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), fif_100 a s / fif_100 b s = a' s / b' s := by
    filter_upwards [nhdsWithin_le_nhds period_pairing_add_left_1, nhdsWithin_le_nhds hfb] with s h1 h2
    rw [h1, h2]
  rcases analytic_quotient_or_vanishing_reciprocal a' b' ha' hb' (not_eventually_zero_of_germ_ne_zero b hb b' hfb) with
    ⟨y, hy, hr⟩ | ⟨y, hy, hy0, hr⟩
  · refine exists_imaginary_part_threshold hJ1 hJ2 (fun s => fif_100 a s / fif_100 b s) y hy ?_
    filter_upwards [hL, hr] with s h1 h2
    exact h1.trans h2
  · refine exists_uniform_imaginary_threshold hJ1 (fun s => fif_100 a s / fif_100 b s) y hy hy0 ?_
    filter_upwards [hL, hr] with s h1 h2
    exact ⟨h2.1, h1.trans h2.2⟩

end ComplexAnalyticFunctions

theorem analytic_condition_of_separation (hJ1 : complex_sequence_estimate) (hJ2 : mutual_dependence_and_separation_1) : analytic_differential_hypothesis_4 := ComplexAnalyticFunctions.analytic_estimate_of_separation hJ1 hJ2

theorem chordal_distance_properties_of_separation (hJ1 : complex_sequence_estimate) (hJ2 : mutual_dependence_and_separation_1) : finite_place_chordal_distance_properties := ⟨analytic_derivative_condition_holds, analytic_condition_of_separation hJ1 hJ2⟩

theorem analytic_differential_estimate_4 : analytic_differential_hypothesis_4 := analytic_condition_of_separation EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate EllipticFunctionArithmetic.J.mutual_dependence_and_separation

theorem finite_place_chordal_distance_laws : finite_place_chordal_distance_properties := chordal_distance_properties_of_separation EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate EllipticFunctionArithmetic.J.mutual_dependence_and_separation

end

end EllipticFunctionArithmetic.P
