module
public import P.DerivativeSuccPowMul_M46286
public import P.CoeffTaylorSeries_M02309
public import P.AnalyticAtMvPolynomialEval_M24084
public import P.AnalyticFixedPointRelation_M07475
public import P.ExistsSimpleZeroMobius_M59147
public import P.LocalMobiusFactorization_M45873

namespace Corollaries_1

open PowerSeries Complex Filter Topology

public theorem analytic_polynomial_condition_32 : weierstrass_arithmetic_hypothesis_2 := by
  intro p j₀ u φ A hp h5 hu hφ hA exists_weighted_homogeneous_monic_relation house_zero_2
  have degree_budget : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨_, _, _, h | h⟩ := hu
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, θ, ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩⟩ := hu
    · have h4 : ((a : ℂ) + b * θ) ^ 4 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h4
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : ℂ) = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b * θ) * h1 + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
    · have abv_100 : ((a : ℂ) + b * θ) ^ 6 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp abv_100
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ)      = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b - ↑b * θ) * h1    + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
  obtain ⟨g, R, τ₀, ζ, e, a, b, c, d, he, hζ, h_loc_6163, dif_105, hg, hg0, hg1, hR, hlo_118, first_period_eq, h_loc_8730, h_loc_23712,
    h_loc_6413, h_le_8357⟩ := exists_simple_zero_mobius hp hu
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have : mobius_transform a b c d τ₀ = 0 := by simp [mobius_transform, h]
    rw [first_period_eq] at this
    simp [this] at h_loc_6163
  have h_loc_24733 : AnalyticAt ℂ (mobius_transform a b c d) τ₀ := by
    unfold mobius_transform
    fun_prop (disch := exact hcd)
  obtain ⟨ψ, hψ, h_ne_zero_999, h_loc_9372, h_arg_4877⟩ :=
    analytic_fixed_point_relation he hζ hg hg0 hg1 hR hlo_118 h_loc_24733 first_period_eq h_loc_23712 h_loc_6413
  rw [h_loc_8730] at h_loc_9372
  have h_loc_24401 : Tendsto (mobius_transform a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    simpa [first_period_eq] using h_loc_24733.continuousAt.tendsto
  have hrel : ∀ᶠ τ in 𝓝 τ₀,
      complex_analytic_factor (mobius_transform a b c d τ) = j₀ + ψ (complex_analytic_factor τ - j₀) := by
    filter_upwards [h_le_8357, h_loc_24401.eventually h_le_8357, h_arg_4877] with τ h1 h2 h3
    rw [h2, h1, add_sub_cancel_left, ← h3]
  have h_loc_22092 : complex_analytic_factor τ₀ = j₀ := by
    rw [h_le_8357.self_of_nhds, hg0, zero_pow he.ne', add_zero]
  have hnc : ∀ᶠ τ in 𝓝[≠] τ₀, complex_analytic_factor τ ≠ j₀ := by
    filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne hg1,
      nhdsWithin_le_nhds h_le_8357] with τ h1 h2
    rw [h2, hg0] at *
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by simpa using h))
  have hpos : 0 < a * d - b * c := by rw [dif_105]; exact_mod_cast hp.pos
  have h_loc_22933 := local_mobius_factorization h_loc_6163 hpos h_loc_22092 hψ hrel hnc
  have h_exists_154 := orbit_condition_of_local_vanishing hψ h_ne_zero_999 h_loc_9372 h_loc_22933
  obtain rfl := matrix_orbit_unique degree_budget hu0 hφ h_exists_154
  have exi_115 := eventually_eval_zero_of_series_eq_zero hψ house_zero_2
  have h_cont_78 : ContinuousAt complex_analytic_factor τ₀ := by
    have : ContinuousAt (fun τ ↦ (j₀ : ℂ) + g τ ^ e) τ₀ :=
      continuousAt_const.add (hg.continuousAt.pow e)
    exact this.congr (h_le_8357.mono fun τ h ↦ h.symm)
  have h_loc_2954 : Tendsto (fun τ ↦ complex_analytic_factor τ - j₀) (𝓝 τ₀) (𝓝 0) := by
    have := h_cont_78.tendsto.sub_const (j₀ : ℂ)
    rwa [h_loc_22092, sub_self] at this
  have h_mem_816 : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (mobius_transform a b c d τ)] A = 0 := by
    filter_upwards [h_loc_2954.eventually exi_115, hrel] with τ h1 h2
    rw [h2]
    simpa using h1
  exact hA (modular_relation_of_local_vanishing hp dif_105 exists_weighted_homogeneous_monic_relation h_loc_6163 h_mem_816)

end Corollaries_1
