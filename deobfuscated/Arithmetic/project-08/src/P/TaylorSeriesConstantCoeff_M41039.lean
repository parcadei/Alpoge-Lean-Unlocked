module
public import P.LaurentMultipleXTaylorRealization_M73945

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve Filter Topology

private lemma taylor_series_constant_coeff (f : ℂ → ℂ) :
    constantCoeff (derivation_taylor_series_1 f) = f 0 := by
  simp [derivation_taylor_series_1]

private lemma of_power_series_aeval (x : ℂ⟦X⟧) (q : Polynomial ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (Polynomial.aeval x q) =
      Polynomial.aeval (HahnSeries.ofPowerSeries ℤ ℂ x) q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp [hq, hr]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, algebraMap_eq, map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_eq_algebraMap, map_pow, mul_eq_mul_right_iff, pow_eq_zero_iff', ne_eq]
    left
    ext n
    simp [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply]

private lemma prime_not_dvd_parameter_index {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : ℂ} (hp : p.Prime)
    (h : weierstrass_parameter_condition p j₀ a b l θ) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr hl
  have h1 : (p : ℤ) ∣ 1 := by
    rcases h with ⟨⟨-, -, -, h⟩ | ⟨-, -, -, h⟩, -⟩
    · exact (Int.dvd_add_right (dvd_pow hl' two_ne_zero)).mp h
    · exact (Int.dvd_add_right (dvd_add (dvd_pow hl' two_ne_zero) hl')).mp h
  have : p ∣ 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem weierstrass_analytic_polynomial_bound : analytic_weierstrass_condition_2 := by
  intro h_arg_10951 h_loc_13036 hMod h_loc_17295 h_arg_10562 h_arg_3148 h_arg_2418 p j₀ a b l θ T x₁ h_arg_11591 φ hp five_le_prime_1 h_exists_154
    hT hx₁ h_arg_3722 h_loc_21134 hφ
  classical
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases h_exists_154 with ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
    · exact Or.inr h
    · exact Or.inl h
  choose! f hf using h_arg_10951 j₀ p T x₁ hj hp five_le_prime_1 hT hx₁
  obtain ⟨F, S, hF, h_loc_18529, h_le_2568, h_loc_21509, h_loc_18931, hS⟩ := h_loc_13036 j₀ p T f hj hp five_le_prime_1 hT hf
  obtain ⟨h_arg_14735, -, h_arg_1282⟩ := hS.self_of_nhds
  have mul_map_div_of_fixed : 0 < l % p := Nat.pos_of_ne_zero fun h ↦
    prime_not_dvd_parameter_index hp h_exists_154 (Nat.dvd_of_mod_eq_zero h)
  have h_loc_24916 : l % p < p := Nat.mod_lt _ hp.pos
  have h_iff_20 : l • T = (l % p) • T := by rw [← hT, mod_addOrderOf_nsmul]
  have h_loc_7240 : l • S 0 = (l % p) • S 0 := by rw [← h_arg_14735, mod_addOrderOf_nsmul]
  have h_loc_3133 : x₁ = derivation_taylor_series_1 (f 1) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← hx₁, ← (hf 1 one_pos hp.one_lt).2, one_smul]
  have h_loc_394 : h_arg_11591 = derivation_taylor_series_1 (f (l % p)) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← h_arg_3722, ← (hf _ mul_map_div_of_fixed h_loc_24916).2, h_iff_20]
  have h_loc_17868 : (l • S 0).xRep 0 = weierstrass_coordinate_1 j₀ θ ((S 0).xRep 0) := by
    have h1 := h_arg_1282 1 one_pos hp.one_lt
    rw [one_smul] at h1
    rw [h_loc_7240, h_arg_1282 _ mul_map_div_of_fixed h_loc_24916, h1, ← taylor_series_constant_coeff (f (l % p)), ← h_loc_394, h_loc_21134,
      h_loc_3133, taylor_series_constant_coeff]
  obtain ⟨τ, τ₀, A, B, C', D, h_loc_6163, h_loc_13156, h_loc_6168, h_le_4907, dif_105, degree_budget, hfix, h_arg_10893⟩ :=
    hMod j₀ p S f a b l θ hj hp five_le_prime_1 h_exists_154 (fun k hk hk' ↦ (hf k hk hk').1)
      (hS.mono fun t ht ↦ ⟨ht.1, ht.2.2⟩) h_loc_17868
  have h_lt_871 : 0 < A * D - B * C' := by rw [dif_105]; exact_mod_cast hp.pos
  obtain ⟨ψ, h_loc_7442, h_ne_zero_999, h_arg_4877, hiso⟩ := h_loc_17295 j₀ τ₀ A B C' D hj h_loc_6163 h_loc_13156 degree_budget h_lt_871 hfix
  have h_loc_20176 := h_arg_3148 (j₀ : ℂ) ψ τ₀ A B C' D h_loc_6163 h_lt_871 degree_budget h_loc_7442 h_arg_4877 hiso
  have h_loc_7105 := h_arg_2418 (j₀ : ℂ) (deriv ψ 0) ψ h_loc_7442 h_ne_zero_999 rfl h_loc_20176
  have hne_106 : jInv_1 (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)) = j₀ := by
    rw [← h_arg_10893.self_of_nhds.1, h_le_4907, degree_budget]
  have h_loc_24378 : Tendsto τ (𝓝 0) (𝓝 τ₀) := h_le_4907 ▸ h_loc_6168.tendsto
  have h_mem_713 : ∀ᶠ t in 𝓝 (0 : ℂ),
      F t = (j₀ : ℂ) + ψ ((fun t : ℂ ↦ jInv_1 (weierstrass_curve_of_j_parameter j₀ t)) t - j₀) := by
    filter_upwards [hS, h_arg_10893, h_loc_24378.eventually h_arg_4877] with t h1 h2 h3
    rw [h1.2.1, ← h2.2, h3, h2.1]
  have h_loc_22376 : ∀ μ : ℕ, ∃ g : ℂ⟦X⟧, derivation_taylor_series_1 F - C (j₀ : ℂ) -
      Polynomial.aeval (derivation_taylor_series_1 (fun t : ℂ ↦ jInv_1 (weierstrass_curve_of_j_parameter j₀ t)) - C (j₀ : ℂ))
        (trunc μ φ) =
      (derivation_taylor_series_1 (fun t : ℂ ↦ jInv_1 (weierstrass_curve_of_j_parameter j₀ t)) - C (j₀ : ℂ)) ^ μ * g := by
    intro μ
    obtain ⟨g, hg⟩ := hφ.2 μ
    refine ⟨g, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
    have hc : HahnSeries.ofPowerSeries ℤ ℂ (C (j₀ : ℂ)) = (j₀ : LaurentSeries ℂ) := by
      rw [show C (j₀ : ℂ) = ((j₀ : ℤ) : ℂ⟦X⟧) from map_intCast C j₀, map_intCast]
    simp only [map_sub, map_mul, map_pow, of_power_series_aeval, h_loc_18529, h_loc_21509, hc]
    exact hg
  have h_loc_13238 := h_arg_10562 (j₀ : ℂ) F (fun t : ℂ ↦ jInv_1 (weierstrass_curve_of_j_parameter j₀ t)) ψ φ hF h_le_2568 h_loc_7442 hne_106
    h_loc_18931 h_mem_713 h_loc_22376
  rw [h_loc_13238, h_loc_7105.2.1]
  exact h_loc_7105

end Corollaries_1
