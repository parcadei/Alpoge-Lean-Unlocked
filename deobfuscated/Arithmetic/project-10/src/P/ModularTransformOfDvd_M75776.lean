module
public import P.ExistsAnnihilatorModPrincipal_M62182
public import P.SixthPowMemGammaZeroDouble_M88607
public import P.SumTranslatesIntegralFourierSeries_M84226
public import P.ModularSumPermutationInvariance_M44964

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private theorem modular_transform_linear_combination {b e : ℕ → ℤ}
    (hb : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (b n : ℂ) * q ^ n)
    (he : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (e n : ℂ) * q ^ n) (c d : ℤ) (γ : SL(2, ℤ))
    (τ : ℍ) : modular_transform_1 (integral_fourier_series fun n => c * b n - d * e n) γ τ =
      c * modular_transform_1 (integral_fourier_series b) γ τ - d * modular_transform_1 (integral_fourier_series e) γ τ := by
  simp only [modular_transform_1, integral_fourier_series_linear_combination hb he]
  ring

private theorem modular_transform_of_dvd (hU : gamma_zero_prime_power_coset_permutation) {a : ℕ → ℤ} {M N : ℕ}
    (k : ℕ) (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, modular_transform_1 (integral_fourier_series a) γ τ = modular_transform_1 (integral_fourier_series a) γ τ')
    (hMN : M ∣ N) (h_loc_7281 : 2 ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ, modular_transform_1 (integral_fourier_series fun n => a (2 ^ k * n)) γ τ =
      2 ^ k * modular_transform_1 (integral_fourier_series a) γ τ + modular_transform_1 (integral_fourier_series a) g τ := by
  obtain ⟨ρ, δ, hδ⟩ := hU N 2 k Nat.prime_two h_loc_7281 γ hγ
  have hh : 0 < 2 ^ k := by positivity
  obtain ⟨g, hg, h_mem_1895⟩ := modular_sum_permutation_invariance (Φ := integral_fourier_series a) (h := 2 ^ k) hh hMN hΦ hγ
    ρ δ fun i => ⟨(hδ i).1, by push_cast; exact (hδ i).2⟩
  refine ⟨g, hg, fun τ => ?_⟩
  have h := h_mem_1895 τ
  rw [sum_translates_integral_fourier_series ha hh, sum_translates_integral_fourier_series ha hh] at h
  push_cast at h
  exact h

private theorem modular_transform_level_descent {a : ℕ → ℤ} {M N : ℕ}
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, modular_transform_1 (integral_fourier_series a) γ τ = modular_transform_1 (integral_fourier_series a) γ τ')
    (h_loc_17930 : ∀ γ ∈ Gamma0 M, γ ^ 6 ∈ Gamma0 N) (k : ℤ) (val_151 : 1 ≤ k) (hk : 6 * k ≤ 60)
    (H : ∀ γ ∈ Gamma0 N, ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      k * modular_transform_1 (integral_fourier_series a) γ τ = modular_transform_1 (integral_fourier_series a) g τ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧ ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
      m * (integral_fourier_series a (γ • τ) - integral_fourier_series a τ) = integral_fourier_series a (γ' • τ) - integral_fourier_series a τ := by
  refine ⟨(6 * k).toNat, by omega, by omega, fun γ hγ => ?_⟩
  obtain ⟨g, hg, h_mem_1895⟩ := H _ (h_loc_17930 γ hγ)
  refine ⟨g, hg, fun τ => ?_⟩
  have abv_100 := modular_transform_zpow hΦ hγ 6 τ
  rw [zpow_ofNat] at abv_100
  have hm : (((6 * k).toNat : ℕ) : ℂ) = ((6 * k : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  change _ * modular_transform_1 (integral_fourier_series a) γ τ = modular_transform_1 (integral_fourier_series a) g τ
  rw [← h_mem_1895 τ, abv_100, hm]
  push_cast
  ring

theorem matrix_measure_analytic_estimate : continuous_family_condition := by
  intro hE hU hH W M f a hM h_loc_22855 hC
  have ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n :=
    fun q hq => hC.summable_cusp_form_coefficients hq
  have hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, modular_transform_1 (integral_fourier_series a) γ τ = modular_transform_1 (integral_fourier_series a) γ τ' :=
    fun γ hγ τ τ' => (hE M f a hM hC).2.2.1 γ hγ τ τ'
  have hΓ : Gamma1 M ≤ Gamma0 M := Gamma1_in_Gamma0 M
  obtain ⟨N, hMN, h_loc_7281, h_loc_17930⟩ : ∃ N : ℕ, M ∣ N ∧ 2 ∣ N ∧ ∀ γ ∈ Gamma0 M, γ ^ 6 ∈ Gamma0 N := by
    rcases Nat.even_or_odd M with exi_115 | hodd
    · exact ⟨M, dvd_rfl, even_iff_two_dvd.mp exi_115, fun γ hγ => Subgroup.pow_mem _ hγ 6⟩
    · exact ⟨2 * M, dvd_mul_left M 2, dvd_mul_right 2 M, fun γ hγ => sixth_pow_mem_gamma_zero_double hodd hγ⟩
  have h_loc_11308 := fun n => h_loc_22855.2.2 2 n Nat.prime_two
  have polynomial_differentiation := fun q (hq : ‖q‖ < 1) => summable_fourier_subsequence ha (h := 2 ^ 1) (by norm_num) hq
  set t := frobenius_trace W 2 with ht
  by_cases hb : (2 : ℤ) ∣ W.Δ
  ·
    have mem_base_of_mem_dvr_localizations : t ^ 2 ≤ 1 := by
      have := (hH W 2 Nat.prime_two).2 (by exact_mod_cast hb)
      rw [← ht] at this
      rw [this]
      split_ifs <;> norm_num
    have denominator_mul_height_le_prod : -1 ≤ t ∧ t ≤ 1 := by
      constructor <;> by_contra hc <;> rw [not_le] at hc
      · nlinarith [show t ≤ -2 by omega]
      · nlinarith [show 2 ≤ t by omega]
    have h_loc_16179 : (fun n => a (2 ^ 1 * n)) = fun n => t * a n - 0 * a n := by
      funext n
      rw [pow_one, h_loc_11308 n]
      simp [frobenius_trace_1, hb]
    refine modular_transform_level_descent hΦ h_loc_17930 (2 - t) (by omega) (by omega) fun γ hγ => ?_
    obtain ⟨g, hg, h_mem_1895⟩ := modular_transform_of_dvd hU 1 ha hΦ hMN h_loc_7281 hγ
    refine ⟨g⁻¹, inv_mem hg, fun τ => ?_⟩
    have h := h_mem_1895 τ
    rw [h_loc_16179, modular_transform_linear_combination ha ha] at h
    have hinv := modular_transform_zpow hΦ (hΓ hg) (-1) τ
    rw [zpow_neg_one] at hinv
    rw [hinv]
    push_cast at h ⊢
    linear_combination -h
  ·
    have h_loc_19350 : t ^ 2 ≤ 8 := by
      have := (hH W 2 Nat.prime_two).1 (by exact_mod_cast hb)
      rw [← ht] at this
      push_cast at this
      linarith
    have denominator_mul_height_le_prod : -2 ≤ t ∧ t ≤ 2 := by
      constructor <;> by_contra hc <;> rw [not_le] at hc
      · nlinarith [show t ≤ -3 by omega]
      · nlinarith [show 3 ≤ t by omega]
    have h_loc_16179 : (fun n => a (2 ^ 2 * n)) = fun n => t * a (2 ^ 1 * n) - 2 * a n := by
      funext n
      have h4 : 2 ^ 2 * n = 2 * (2 * n) := by ring
      rw [h4, h_loc_11308 (2 * n), pow_one]
      simp [frobenius_trace_1, hb]
    refine modular_transform_level_descent hΦ h_loc_17930 (6 - 2 * t) (by omega) (by omega) fun γ hγ => ?_
    obtain ⟨g₂, hg₂, h_arg_13150⟩ := modular_transform_of_dvd hU 1 ha hΦ hMN h_loc_7281 hγ
    obtain ⟨g₄, hg₄, h_arg_10576⟩ := modular_transform_of_dvd hU 2 ha hΦ hMN h_loc_7281 hγ
    refine ⟨g₂ ^ t * g₄⁻¹, mul_mem (zpow_mem hg₂ t) (inv_mem hg₄), fun τ => ?_⟩
    have h2 := h_arg_13150 τ
    have h4 := h_arg_10576 τ
    rw [h_loc_16179, modular_transform_linear_combination polynomial_differentiation ha, h2] at h4
    have hinv := modular_transform_zpow hΦ (hΓ hg₄) (-1) τ
    rw [zpow_neg_one] at hinv
    rw [modular_transform_mul hΦ (hΓ (zpow_mem hg₂ t)), modular_transform_zpow hΦ (hΓ hg₂), hinv]
    push_cast at h4 ⊢
    linear_combination -h4

end Corollaries_1
