module
public import P.AnalyticAtComplexFactor_M57563

@[expose] public section

namespace Corollaries_1

open PowerSeries Complex Filter Topology

private lemma deriv_comp_and_second {f g : ℂ → ℂ} {z : ℂ} (hg : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w)
    (hf : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (g w)) :
    deriv (f ∘ g) z = deriv f (g z) * deriv g z ∧
    deriv (deriv (f ∘ g)) z =
      deriv (deriv f) (g z) * deriv g z ^ 2 + deriv f (g z) * deriv (deriv g) z ∧
    deriv (deriv (deriv (f ∘ g))) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
  have hfg := hg.and hf
  have h1 : deriv (f ∘ g) =ᶠ[𝓝 z] fun w ↦ deriv f (g w) * deriv g w := by
    filter_upwards [hfg] with w hw
    exact deriv_comp w hw.2.differentiableAt hw.1.differentiableAt
  have h2 : deriv (fun w ↦ deriv f (g w) * deriv g w) =ᶠ[𝓝 z] fun w ↦
      deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w := by
    filter_upwards [hfg] with w hw
    have e1 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g w) * deriv g w) w :=
      hw.2.deriv.differentiableAt.hasDerivAt.comp w hw.1.differentiableAt.hasDerivAt
    have e2 : HasDerivAt (deriv g) (deriv (deriv g) w) w := hw.1.deriv.differentiableAt.hasDerivAt
    have spe_100 : HasDerivAt (fun w ↦ deriv f (g w) * deriv g w)
        (deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w) w := by
      convert e1.mul e2 using 1
      ring
    exact spe_100.deriv
  have h3 : deriv (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
      deriv f (g w) * deriv (deriv g) w) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
    obtain ⟨h_ne_zero_105, hfz⟩ := hfg.self_of_nhds
    have a1 : HasDerivAt (fun w ↦ deriv (deriv f) (g w))
        (deriv (deriv (deriv f)) (g z) * deriv g z) z :=
      hfz.deriv.deriv.differentiableAt.hasDerivAt.comp z h_ne_zero_105.differentiableAt.hasDerivAt
    have a2 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g z) * deriv g z) z :=
      hfz.deriv.differentiableAt.hasDerivAt.comp z h_ne_zero_105.differentiableAt.hasDerivAt
    have a3 : HasDerivAt (deriv g) (deriv (deriv g) z) z := h_ne_zero_105.deriv.differentiableAt.hasDerivAt
    have le_one_sub_inv_mul : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) z) z :=
      h_ne_zero_105.deriv.deriv.differentiableAt.hasDerivAt
    have iterate_two_pow_le_ack : HasDerivAt (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
        deriv f (g w) * deriv (deriv g) w)
        (deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
          3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
          deriv f (g z) * deriv (deriv (deriv g)) z) z := by
      convert (a1.mul (a3.pow 2)).add (a2.mul le_one_sub_inv_mul) using 1
      simp only [Pi.pow_apply]
      push_cast
      ring
    exact iterate_two_pow_le_ack.deriv
  exact ⟨h1.eq_of_nhds, h1.deriv_eq.trans h2.eq_of_nhds, (h1.deriv.trans h2).deriv_eq.trans h3⟩

private lemma mobius_schwarzian_vanishes {a b c d : ℤ} {z : ℂ} (hz : (c : ℂ) * z + d ≠ 0) :
    2 * deriv (mobius_transform a b c d) z * deriv (deriv (deriv (mobius_transform a b c d))) z -
      3 * deriv (deriv (mobius_transform a b c d)) z ^ 2 = 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = (a : ℂ) * d - b * c := ⟨_, rfl⟩
  have ev : ∀ᶠ w in 𝓝 z, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) z).eventually_ne hz
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w + d) c w := fun w ↦ by
    simpa using ((hasDerivAt_id' w).const_mul (c : ℂ)).add_const (d : ℂ)
  have h1 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (mobius_transform a b c d) (δ / ((c : ℂ) * w + d) ^ 2) w := fun w hw ↦ by
    have ha : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w + b) a w := by
      simpa using ((hasDerivAt_id' w).const_mul (a : ℂ)).add_const (b : ℂ)
    have := ha.div (hl w) hw
    convert this using 1
    · funext τ
      rfl
    · rw [hδ]
      ring
  have h2 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2)
        (-2 * c * δ / ((c : ℂ) * w + d) ^ 3) w := fun w hw ↦ by
    have := (hasDerivAt_const w δ).div ((hl w).pow 2) (pow_ne_zero 2 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have h3 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3)
        (6 * c ^ 2 * δ / ((c : ℂ) * w + d) ^ 4) w := fun w hw ↦ by
    have := (hasDerivAt_const w (-2 * c * δ)).div ((hl w).pow 3) (pow_ne_zero 3 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have decode_assignment : deriv (mobius_transform a b c d) =ᶠ[𝓝 z] fun w ↦ δ / ((c : ℂ) * w + d) ^ 2 := by
    filter_upwards [ev] with w hw using (h1 w hw).deriv
  have E2 : deriv (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2) =ᶠ[𝓝 z]
      fun w ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3 := by
    filter_upwards [ev] with w hw using (h2 w hw).deriv
  rw [decode_assignment.eq_of_nhds, decode_assignment.deriv_eq, (h2 z hz).deriv, (decode_assignment.deriv.trans E2).deriv_eq, (h3 z hz).deriv]
  field_simp
  ring

private lemma mobius_imaginary_part (a b c d : ℤ) (z : ℂ) :
    (mobius_transform a b c d z).im = ((a : ℝ) * d - b * c) * z.im / Complex.normSq (c * z + d) := by
  simp only [mobius_transform, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  ring

private lemma third_derivative_chain_identity {x y d1 d2 d3 e1 e2 spe_100 m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply p1 p2 projection_eq_of_bracket_eq_zero : ℂ}
    (r1 : p1 * d1 = e1 * m1) (r2 : p2 * d1 ^ 2 + p1 * d2 = e2 * m1 ^ 2 + e1 * dot_product_singleton_words)
    (add_le_mul_add_div : projection_eq_of_bracket_eq_zero * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3 =
      spe_100 * m1 ^ 3 + 3 * e2 * m1 * dot_product_singleton_words + e1 * ad_cube_apply_eq_ad_apply)
    (s1 : (2 * d1 * d3 - 3 * d2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2) +
      d1 ^ 4 * (x ^ 2 - 1968 * x + 2654208) = 0)
    (s2 : (2 * e1 * spe_100 - 3 * e2 ^ 2) * (y ^ 2 * (y - 1728) ^ 2) +
      e1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) = 0)
    (combine_algebra_blocks : 2 * m1 * ad_cube_apply_eq_ad_apply - 3 * dot_product_singleton_words ^ 2 = 0) (hd : d1 ≠ 0) :
    (2 * p1 * projection_eq_of_bracket_eq_zero - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) = 0 := by
  have key : ((2 * p1 * projection_eq_of_bracket_eq_zero - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)) * d1 ^ 4 = 0 := by
    linear_combination (m1 ^ 4 * (x ^ 2 * (x - 1728) ^ 2)) * s2 +
      (e1 ^ 2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2)) * combine_algebra_blocks -
      (p1 ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * s1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
          (projection_eq_of_bracket_eq_zero * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3) +
        (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) *
          ((p1 * d1) ^ 3 + (p1 * d1) ^ 2 * (e1 * m1) + (p1 * d1) * (e1 * m1) ^ 2 +
            (e1 * m1) ^ 3)) * r1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) * (e1 * m1)) * add_le_mul_add_div -
      (3 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
        ((p2 * d1 ^ 2 + p1 * d2) + (e2 * m1 ^ 2 + e1 * dot_product_singleton_words))) * r2
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero 4 hd)

theorem local_mobius_factorization {j₀ : ℂ} {ψ : ℂ → ℂ} {τ₀ : ℂ} {a b c d : ℤ}
    (h_loc_6163 : 0 < τ₀.im) (dif_105 : 0 < a * d - b * c) (hj : complex_analytic_factor τ₀ = j₀)
    (hψ : AnalyticAt ℂ ψ 0)
    (hrel : ∀ᶠ τ in 𝓝 τ₀, complex_analytic_factor (mobius_transform a b c d τ) = j₀ + ψ (complex_analytic_factor τ - j₀))
    (hnc : ∀ᶠ τ in 𝓝[≠] τ₀, complex_analytic_factor τ ≠ j₀) :
    ∀ᶠ s in 𝓝 0, analytic_parameter_value j₀ ψ s = 0 := by
  have h_loc_7700 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
    have twisted_real_part_cosine_bound := congrArg Complex.re h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.add_re, Complex.mul_re, Complex.zero_im, Complex.zero_re] at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
    have hc : (c : ℝ) = 0 := by
      have : (c : ℝ) * τ₀.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right h_loc_6163.ne'
    have hd : (d : ℝ) = 0 := by rw [hc] at twisted_real_part_cosine_bound; linarith
    have hc' : c = 0 := by exact_mod_cast hc
    have hd' : d = 0 := by exact_mod_cast hd
    simp [hc', hd'] at dif_105
  have h_lt_253 : 0 < (mobius_transform a b c d τ₀).im := by
    rw [mobius_imaginary_part]
    have hdet' : (0 : ℝ) < (a : ℝ) * d - b * c := by exact_mod_cast dif_105
    exact div_pos (mul_pos hdet' h_loc_6163) (Complex.normSq_pos.mpr hcd)
  have h_loc_24733 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 → AnalyticAt ℂ (mobius_transform a b c d) w := fun w hw ↦ by
    unfold mobius_transform
    exact (by fun_prop : AnalyticAt ℂ (fun τ : ℂ ↦ (a : ℂ) * τ + b) w).div (by fun_prop) hw
  have h_cont_90 : ContinuousAt (mobius_transform a b c d) τ₀ := (h_loc_24733 τ₀ hcd).continuousAt
  have number_field_polynomial_4 : ∀ᶠ w in 𝓝 τ₀, 0 < w.im := h_loc_7700.mem_nhds h_loc_6163
  have double_block_equiv_1 : ∀ᶠ w in 𝓝 τ₀, 0 < (mobius_transform a b c d w).im := h_cont_90.eventually (h_loc_7700.mem_nhds h_lt_253)
  have specialize_rename_eq_aeval : ∀ᶠ w in 𝓝 τ₀, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) τ₀).eventually_ne hcd
  have h_loc_8801 := analytic_at_complex_factor h_loc_6163
  have h_loc_5455 : Tendsto (fun w ↦ complex_analytic_factor w - j₀) (𝓝 τ₀) (𝓝 0) := by
    have : ContinuousAt (fun w ↦ complex_analytic_factor w - j₀) τ₀ :=
      h_loc_8801.continuousAt.sub continuousAt_const
    simpa [hj] using this.tendsto
  have submodule_criterion_eq : ∀ᶠ w in 𝓝 τ₀, AnalyticAt ℂ ψ (complex_analytic_factor w - j₀) :=
    h_loc_5455.eventually hψ.eventually_analyticAt
  have exists_normalized_moment_derivative : ∀ᶠ w in 𝓝[≠] τ₀, deriv complex_analytic_factor w ≠ 0 := by
    rcases h_loc_8801.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h.and number_field_polynomial_4)
      have hconst : ∀ x ∈ Metric.ball τ₀ ε, complex_analytic_factor x = j₀ := fun x hx ↦ by
        rw [← hj]
        exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball τ₀ ε).isPreconnected
          (fun w hw ↦ (analytic_at_complex_factor (hball w hw).2).differentiableAt
            |>.differentiableWithinAt) (fun w hw ↦ (hball w hw).1) hx (Metric.mem_ball_self hε)
      obtain ⟨x, hx1, hx2⟩ :=
        (hnc.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ₀ hε))).exists
      exact hx1 (hconst x hx2)
    · exact h
  have h_loc_3471 : ∀ᶠ τ in 𝓝[≠] τ₀, analytic_parameter_value j₀ ψ (complex_analytic_factor τ - j₀) = 0 := by
    have exi_115 := (number_field_polynomial_4.and (double_block_equiv_1.and (specialize_rename_eq_aeval.and (submodule_criterion_eq.and hrel)))).eventually_nhds
    filter_upwards [nhdsWithin_le_nhds exi_115, exists_normalized_moment_derivative] with τ hτ hd
    obtain ⟨h_loc_20889, h_le_737, h_loc_13017, -, h_loc_1626⟩ := hτ.self_of_nhds
    have hgs : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (fun w ↦ complex_analytic_factor w - j₀) w :=
      hτ.mono fun w hw ↦ (analytic_at_complex_factor hw.1).sub analyticAt_const
    have pairing_sub_left : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ ψ ((fun w ↦ complex_analytic_factor w - j₀) w) :=
      hτ.mono fun w hw ↦ hw.2.2.2.1
    have h_le_8841 : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (mobius_transform a b c d) w :=
      hτ.mono fun w hw ↦ h_loc_24733 w hw.2.2.1
    have hfM : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ complex_analytic_factor (mobius_transform a b c d w) :=
      hτ.mono fun w hw ↦ analytic_at_complex_factor hw.2.1
    obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := deriv_comp_and_second hgs pairing_sub_left
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := deriv_comp_and_second h_le_8841 hfM
    have module_condition_of_valuation_and_aut : deriv (fun w ↦ complex_analytic_factor w - j₀) = deriv complex_analytic_factor :=
      funext fun x ↦ deriv_sub_const j₀
    have hD : deriv (fun w ↦ (complex_analytic_factor ∘ mobius_transform a b c d) w - j₀) =
        deriv (complex_analytic_factor ∘ mobius_transform a b c d) := funext fun x ↦ deriv_sub_const j₀
    have hE : (ψ ∘ fun w ↦ complex_analytic_factor w - j₀) =ᶠ[𝓝 τ]
        fun w ↦ (complex_analytic_factor ∘ mobius_transform a b c d) w - j₀ :=
      hτ.mono fun w hw ↦ by
        simp only [Function.comp_apply, hw.2.2.2.2]
        ring
    have bracket_quadratic_form_le := hE.deriv_eq
    have definable_formula_exists_arrays := hE.deriv.deriv_eq
    have eva_104 := hE.deriv.deriv.deriv_eq
    rw [hD] at bracket_quadratic_form_le definable_formula_exists_arrays eva_104
    rw [module_condition_of_valuation_and_aut] at c1 c2 curve_point_vanishing_of_fiber_hypotheses
    have hx : j₀ + (complex_analytic_factor τ - j₀) = complex_analytic_factor τ := by ring
    have S1 := modular_invariant_differential_identity h_loc_20889
    have paired_coordinate_locus_1 := modular_invariant_differential_identity h_le_737
    have combine_algebra_blocks := mobius_schwarzian_vanishes (a := a) (b := b) h_loc_13017
    unfold analytic_parameter_value
    rw [hx, ← h_loc_1626]
    exact third_derivative_chain_identity (c1.symm.trans (bracket_quadratic_form_le.trans shifted_commutator_sandwich_eq_zero)) (c2.symm.trans (definable_formula_exists_arrays.trans mul_106))
      (curve_point_vanishing_of_fiber_hypotheses.symm.trans (eva_104.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection)) S1 paired_coordinate_locus_1 combine_algebra_blocks hd
  have han : AnalyticAt ℂ (analytic_parameter_value j₀ ψ) 0 := by
    have h1 := hψ.deriv
    have h2 := h1.deriv
    have h3 := h2.deriv
    unfold analytic_parameter_value
    fun_prop
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h
  · exfalso
    have ht : Tendsto (fun w ↦ complex_analytic_factor w - j₀) (𝓝[≠] τ₀) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h_loc_5455.mono_left nhdsWithin_le_nhds)
        (hnc.mono fun w hw ↦ sub_ne_zero.mpr hw)
    obtain ⟨τ, h1, h2⟩ := ((ht.eventually h).and h_loc_3471).exists
    exact h1 h2

end Corollaries_1
