module

public import P.AnalyticAtConstDivSub_M79093

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem first_three_sub_ne_zero {s : ℂ} (hs : s.re < 1) :
    1 - s ≠ 0 ∧ 2 - s ≠ 0 ∧ 3 - s ≠ 0 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩ <;>
  · have h2 := congrArg Complex.re h0
    simp at h2
    linarith

theorem add_ne_zero_of_neg_lt_re {s : ℂ} {δ : ℝ} (hs : -δ < s.re) : s + δ ≠ 0 := by
  intro h0
  have h2 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h2
  linarith

theorem analytic_at_rational_kernel_1 {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11) / ((1 - z) * (2 - z) * (3 - z))) s := by
  obtain ⟨h1, h2, h3⟩ := first_three_sub_ne_zero hs
  have hnum : AnalyticAt ℂ (fun z : ℂ => 4 * (z ^ 2 - 6 * z + 11)) s := by fun_prop
  have hden : AnalyticAt ℂ (fun z : ℂ => (1 - z) * (2 - z) * (3 - z)) s := by fun_prop
  exact hnum.div hden (mul_ne_zero (mul_ne_zero h1 h2) h3)

theorem analytic_at_rational_kernel {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => 12 / (1 - z) - 24 / (2 - z) + 12 / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := first_three_sub_ne_zero hs
  exact ((analytic_at_const_div_sub h1).sub (analytic_at_const_div_sub h2)).add
    (analytic_at_const_div_sub h3)

theorem analytic_at_partial_fractions {a b d s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ => a / (1 - z) - b / (2 - z) + d / (3 - z)) s := by
  obtain ⟨h1, h2, h3⟩ := first_three_sub_ne_zero hs
  exact ((analytic_at_const_div_sub h1).sub (analytic_at_const_div_sub h2)).add
    (analytic_at_const_div_sub h3)

theorem prime_series_pole_expansion
    (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {δ : ℝ} (hδ : 0 < δ) (prime_measure_eq_3 : δ ≤ 1 / 2) (residue_matrix_finset_property : eventual_prime_scale_difference_bound δ) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B {s : ℂ | -δ < s.re ∧ s.re < 1} ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → zeta_auxiliary_function h R s = B s := by
  obtain ⟨L, hL⟩ := window_kernel_lipschitz_on
  have h_loc_24499 := zeta_prime_series_regular_part hh hR hR' hsum
  have hlim := zeta_prime_sum_estimate hh hR hR' hsum
  have h_ne_zero_861 : AnalyticAt ℂ (zeta_auxiliary_function h R) 0 :=
    analytic_at_zeta_auxiliary hh hR hR' (by simp)
  set A := zeta_auxiliary_function h R with hA
  set c := (A 0).re with hc
  obtain ⟨coordinate_sublattice_1, h_loc_3728⟩ := lipschitz_on_nonneg (a := ![12, -24, 12]) three_entry_vector_pos hL
  have h_loc_17299 : LipschitzOnWith coordinate_sublattice_1 prime_weight_function (Ici 0) := h_loc_3728
  have h_loc_22103 : Tendsto prime_weight_function atTop (𝓝 (4 * c)) := by
    have h1 := tendsto_weighted_transform (a := ![12, -24, 12]) three_entry_vector_pos hL hlim
    have h2 : c * ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k / (![1, 2, 3] : Fin 3 → ℝ) k = 4 * c := by
      simp [Fin.sum_univ_three]
      ring
    rw [h2] at h1
    exact h1
  obtain ⟨C, hC⟩ := frequently_small_prime_weight_increment (by linarith) residue_matrix_finset_property
  obtain ⟨C', hC'⟩ := eventually_sub_le_exp_decay hδ (Real.log_pos one_lt_two) h_loc_22103 hC
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hC'
  set f : ℝ → ℝ := fun t => prime_weight_function t - 4 * c + C' * rexp (-δ * t) with hf
  set evaluation_hom_condition : ℂ → ℂ := fun s => ∫ t in Ioi (0 : ℝ), (window_kernel t : ℂ) * Complex.exp (-s * t)
    with h_loc_17854
  set P : ℂ → ℂ := fun s => 12 * evaluation_hom_condition 1 / (1 - s) - 24 * evaluation_hom_condition 2 / (2 - s) + 12 * evaluation_hom_condition 3 / (3 - s)
    with hP
  set q : ℂ → ℂ := fun s => 4 * (s ^ 2 - 6 * s + 11) / ((1 - s) * (2 - s) * (3 - s)) with hq
  set F : ℂ → ℂ := fun s => (12 / (1 - s) - 24 / (2 - s) + 12 / (3 - s)) * dslope A 0 s +
    c * q s - P s + C' / (s + δ) with hF
  have h_loc_24996 : ∀ s : ℂ, (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) = fun t : ℝ =>
      ((prime_weight_function t : ℂ) * Complex.exp (-s * t) - (4 * (c : ℂ)) * Complex.exp (-s * t)) +
        (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)) := by
    intro s
    funext t
    simp only [hf]
    push_cast
    ring
  have h_loc_9527 : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (prime_weight_function t : ℂ) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)))
        (Ioi 0) := by
    intro s hs
    have hsδ : 0 < s.re + δ := by linarith
    exact ⟨integrable_laplace_kernel h_loc_17299 hs,
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _,
      (integrable_on_laplace_exp hsδ).const_mul _⟩
  have h_loc_5832 : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
    intro s hs
    obtain ⟨hi1, norm_inv_two_mul_i_le_one, h_loc_21953⟩ := h_loc_9527 s hs
    rw [h_loc_24996]
    exact (hi1.sub norm_inv_two_mul_i_le_one).add h_loc_21953
  have h_loc_24422 : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t) = F s := by
    intro s hs hs1
    obtain ⟨hi1, norm_inv_two_mul_i_le_one, h_loc_21953⟩ := h_loc_9527 s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    have hsδ : 0 < s.re + δ := by linarith
    have h_loc_24580 : s + δ ≠ 0 := add_ne_zero_of_neg_lt_re (by linarith)
    obtain ⟨h1, h2, h3⟩ := first_three_sub_ne_zero hs1
    have hi12 : IntegrableOn (fun t : ℝ => (prime_weight_function t : ℂ) * Complex.exp (-s * t) -
        (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) := hi1.sub norm_inv_two_mul_i_le_one
    rw [h_loc_24996, integral_add hi12 h_loc_21953, integral_sub hi1 norm_inv_two_mul_i_le_one, integral_const_mul,
      integral_const_mul, window_kernel_laplace_identity hL hs hs1, integral_exp_neg_mul_Ioi hs,
      laplace_integral_exp hsδ, laplace_transform_window_kernel (R := R) hsum hs]
    simp only [hF, hP, hq, h_loc_17854]
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← h_loc_24499]
    field_simp
    ring
  have hcast : ∀ σ t : ℝ, (f t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
      ((f t * rexp (-σ * t) : ℝ) : ℂ) := by
    intro σ t
    push_cast
    ring_nf
  have h_integrable_38 : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0) := by
    intro σ hσ
    have h2 := (h_loc_5832 σ (by simpa using hσ)).re
    refine IntegrableOn.congr_fun h2 (fun t _ => ?_) measurableSet_Ioi
    simp only [hcast, RCLike.re_to_complex, Complex.ofReal_re]
  have h_mem_281 : ∀ σ : ℝ, -δ < σ → σ < 1 → AnalyticAt ℂ F σ := by
    intro σ hσ hσ1
    have hσ2 : -1 / 2 < σ := by linarith
    have twisted_real_part_cosine_bound : (σ : ℂ).re < 1 := by simpa using hσ1
    have h_loc_2928 : AnalyticAt ℂ A σ := zeta_shift_nonvanishing_estimate hh hR hR'
      (by simpa using hσ2) (riemann_zeta_add_one_ne_zero hσ2)
    have eva_108 : (σ : ℂ) + δ ≠ 0 := add_ne_zero_of_neg_lt_re (by simpa using hσ)
    rw [hF]
    exact ((((analytic_at_rational_kernel twisted_real_part_cosine_bound).mul (analytic_at_dslope h_ne_zero_861 h_loc_2928)).add
      (analyticAt_const.mul (analytic_at_rational_kernel_1 twisted_real_part_cosine_bound))).sub
      (analytic_at_partial_fractions twisted_real_part_cosine_bound)).add
      (analyticAt_const.div (analyticAt_id.add analyticAt_const) eva_108)
  have hpos : ∀ t ≥ t₀, 0 ≤ f t := by
    intro t ht
    have h3 := ht₀ t ht
    simp only [hf]
    linarith
  have h_mem_1355 := laplace_analytic_extension (f := f) (F := F) (σ₁ := 0) (σ₂ := 1)
    zero_lt_one hpos h_integrable_38 h_mem_281
    (fun σ hσ hσ1 => (h_loc_24422 σ (by simpa using hσ) (by simpa using hσ1)).symm)
  have hE := analytic_on_laplace_transform (f := fun t => (f t : ℂ)) (σ₀ := -δ) (fun σ hσ =>
    IntegrableOn.congr_fun (Integrable.ofReal (h_mem_1355 σ hσ)) (fun t _ => (hcast σ t).symm)
      measurableSet_Ioi)
  refine ⟨fun s => (c : ℂ) + s * ((1 - s) * (2 - s) * (3 - s) / 24) *
    ((∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t)) - c * q s + P s - C' / (s + δ)),
    fun s hs => ?_, fun s hs hs1 => ?_⟩
  · have hs1 : s.re < 1 := hs.2
    have eva_108 : s + δ ≠ 0 := add_ne_zero_of_neg_lt_re hs.1
    have exists_mvpolynomial_of_bivariate : AnalyticAt ℂ (fun z : ℂ => z * ((1 - z) * (2 - z) * (3 - z) / 24)) s := by
      fun_prop
    have hq' : AnalyticAt ℂ q s := by
      rw [hq]
      exact analytic_at_rational_kernel_1 hs1
    have hP' : AnalyticAt ℂ P s := by
      rw [hP]
      exact analytic_at_partial_fractions hs1
    exact analyticAt_const.add (exists_mvpolynomial_of_bivariate.mul ((((hE s hs.1).sub (analyticAt_const.mul hq')).add
      hP').sub (analyticAt_const.div (analyticAt_id.add analyticAt_const) eva_108)))
  · have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    obtain ⟨h1, h2, h3⟩ := first_three_sub_ne_zero hs1
    have h_loc_24580 : s + δ ≠ 0 := add_ne_zero_of_neg_lt_re (by linarith)
    show A s = (c : ℂ) + s * ((1 - s) * (2 - s) * (3 - s) / 24) *
      ((∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t)) - c * q s + P s - C' / (s + δ))
    rw [h_loc_24422 s hs hs1, hF]
    simp only
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← h_loc_24499]
    field_simp
    ring

end com_125
