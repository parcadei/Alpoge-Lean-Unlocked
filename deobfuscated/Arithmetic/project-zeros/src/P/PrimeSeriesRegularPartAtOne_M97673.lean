module

public import P.ZetaNeZeroOfMeasureCondition_M69058

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem prime_series_regular_part_at_one
    (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {δ : ℝ} (hδ : 0 < δ) (prime_measure_eq_3 : δ ≤ 1 / 2) (residue_matrix_finset_property : eventual_prime_scale_difference_bound δ) :
    ∃ c C' : ℝ, ∀ σ : ℝ, -δ < σ → IntegrableOn
      (fun t : ℝ => (prime_weight_function t - 4 * c + C' * rexp (-δ * t)) * rexp (-σ * t)) (Ioi 0) := by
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
  exact ⟨c, C', h_mem_1355⟩

theorem exists_integrable_prime_weight_error {δ : ℝ} (hδ : 0 < δ) (prime_measure_eq_3 : δ ≤ 1 / 2)
    (h : eventual_prime_scale_difference_bound δ) :
    ∃ ℓ : ℝ, ∀ σ < δ,
      IntegrableOn (fun t => |prime_weight_function t - ℓ| * rexp (σ * t)) (Set.Ioi 0) := by
  obtain ⟨g, hg, hsum⟩ := exists_analytic_prime_series_correction
  obtain ⟨R, hR, hR'⟩ := exists_zeta_log_deriv_regular_part
  obtain ⟨c, C', hint⟩ := prime_series_regular_part_at_one hg hR hR' hsum hδ prime_measure_eq_3 h
  refine ⟨4 * c, fun σ hσ => ?_⟩
  have h1 := hint (-σ) (by linarith)
  have h2 : IntegrableOn (fun t : ℝ => C' * rexp ((σ - δ) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C'
  refine IntegrableOn.congr_fun (Integrable.abs (h1.sub h2)) (fun t _ => ?_) measurableSet_Ioi
  have he : rexp ((σ - δ) * t) = rexp (-δ * t) * rexp (σ * t) := by
    rw [← Real.exp_add]
    ring_nf
  have local_valuation_transfer_of_variable_family : (prime_weight_function t - 4 * c + C' * rexp (-δ * t)) * rexp (-(-σ) * t) -
      C' * (rexp (-δ * t) * rexp (σ * t)) = (prime_weight_function t - 4 * c) * rexp (σ * t) := by
    rw [neg_neg]
    ring
  simp only [Pi.sub_apply]
  rw [he, local_valuation_transfer_of_variable_family, abs_mul, abs_of_pos (Real.exp_pos _)]

end com_125
