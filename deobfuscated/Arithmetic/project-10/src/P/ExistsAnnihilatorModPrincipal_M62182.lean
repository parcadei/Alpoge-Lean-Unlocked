module
public import P.IntegralFourierSeries_M74964

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

noncomputable def upper_half_plane_mass (g : ℍ → ℂ) (s : Set ℍ) : ℝ≥0∞ :=
  ∫⁻ z in ((↑) : ℍ → ℂ) '' s, ‖g (ofComplex z)‖ₑ ^ 2

def exists_annihilator_mod_principal (h Y : ℝ) : Set ℍ := {τ | 0 ≤ τ.re ∧ τ.re < h ∧ Y ≤ τ.im}

def upper_half_plane_mass_slash_equivariance : Prop :=
  ∀ (g : ℍ → ℂ) (γ : SL(2, ℤ)) (s : Set ℍ), MeasurableSet (((↑) : ℍ → ℂ) '' s) →
    upper_half_plane_mass (g ∣[(2 : ℤ)] γ) s = upper_half_plane_mass g ((fun τ => γ • τ) '' s)

def continuous_chart_condition : Prop :=
  ∀ (g : ℍ → ℂ) (h Y : ℝ) (b : ℕ → ℂ), 0 < h → 0 < Y → b 0 = 0 →
    (∀ τ : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam h τ ^ n) (g τ)) →
      upper_half_plane_mass g (exists_annihilator_mod_principal h Y) =
        ∑' n : ℕ, ENNReal.ofReal (h ^ 2 * ‖b n‖ ^ 2 * exp (-4 * π * n * Y / h) / (4 * π * n)) ∧
      upper_half_plane_mass g (exists_annihilator_mod_principal h Y) ≠ ⊤

def analytic_strip_sampling_bound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    has_fourier_coefficients f a → admissible_coefficients a → ∀ Y : ℝ, 0 < Y →
      upper_half_plane_mass f (exists_annihilator_mod_principal 1 Y) ≤ ENNReal.ofReal (C * Y ^ (-1 - δ))

def derivative_continuity_compatibility : Prop := continuous_chart_condition → is_dedekind_bound → analytic_strip_sampling_bound

def continuous_derivative_condition_2 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    ENNReal.ofReal (cusp_form_size f) =
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ∧
    ENNReal.ofReal (cusp_form_size f) ≤ 2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})

def continuous_derivative_of_chart_conditions : Prop := continuous_chart_condition → upper_half_plane_mass_slash_equivariance → continuous_derivative_condition_2

def number_field_polynomial_bound_1 : Prop :=
  ∀ (M : ℕ) (τ : ℍ) (c₀ d₀ : ℤ), 1 ≤ M → 1 / 2 ≤ τ.im → τ.im ≤ 2 * M →
    ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧ v.1 ≡ c₀ [ZMOD M] ∧ v.2 ≡ d₀ [ZMOD M] ∧
      ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im

def derivative_continuity_condition_2 : Prop :=
  ∀ (g : ℍ → ℂ) (Y : ℝ) (s : Set SL(2, ℤ)), Continuous g → (∀ τ : ℍ, g (ModularGroup.T • τ) = g τ) →
    (∀ γ ∈ s, ∀ γ' ∈ s, γ 1 = γ' 1 → γ = γ') →
      ∑' γ : s, upper_half_plane_mass (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
        (ModularGroup.fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ 2 * upper_half_plane_mass g (exists_annihilator_mod_principal 1 Y)

def continuous_derivative_bound_2 : Prop := upper_half_plane_mass_slash_equivariance → derivative_continuity_condition_2

def cusp_form_mass_sum_bound : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    (M.totient * (2 * M) : ℝ≥0∞) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) ≤
      2 * ∑' k : ℕ, upper_half_plane_mass f (exists_annihilator_mod_principal 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)))

def field_approximation_error_of_effective_vojta : Prop := number_field_polynomial_bound_1 → derivative_continuity_condition_2 → cusp_form_mass_sum_bound

def continuous_derivative_condition_23 : Prop := analytic_strip_sampling_bound → continuous_derivative_condition_2 → cusp_form_mass_sum_bound → is_dedekind_bound → elliptic_uniformization_condition

def period_expansion_condition (M : ℕ) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ) (w : ℂ) : Prop :=
  ∃ τ : Fin k → ℍ, (∀ i, c * integral_fourier_series a (τ i) - w ∈ L.lattice) ∧
    ∀ i j, ∀ γ ∈ Gamma0 M, γ • τ i = τ j → i = j

def uniform_differentiability_condition : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → has_fourier_coefficients f a → IsOpen {w | period_expansion_condition M a c L k w}

def derivative_continuity_hypothesis : Prop := weierstrass_period_condition_1 → uniform_differentiability_condition

def continuous_bound_condition : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → has_fourier_coefficients f a → period_pair_condition_1 (Gamma0 M) a c L → ∃ B : Set ℂ, B.Countable ∧
      ∀ k : ℕ, closure {w | period_expansion_condition M a c L k w} ⊆ B ∪ {w | period_expansion_condition M a c L k w}

def derivative_continuity_condition_5 : Prop := weierstrass_period_condition_1 → continuous_bound_condition

def complex_derivative_area_formula : Prop :=
  ∀ (g : ℂ → ℂ) (U s : Set ℂ), IsOpen U → DifferentiableOn ℂ g U → s ⊆ U → MeasurableSet s →
    {z ∈ U | deriv g z = 0}.Countable →
      AEMeasurable (fun w : ℂ => ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞)) ∧
      ∫⁻ w : ℂ, ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞) = ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2

def lattice_periodization_integral_bounds : Prop :=
  ∀ (L : PeriodPair) (n : ℂ → ℝ≥0∞) (k : ℝ≥0∞), AEMeasurable n →
    ((∀ᵐ w : ℂ, k ≤ ∑' l : L.lattice, n (w + l)) → k * ENNReal.ofReal (period_pair_height L) ≤ ∫⁻ w, n w) ∧
    ((∀ᵐ w : ℂ, ∑' l : L.lattice, n (w + l) ≤ k) → ∫⁻ w, n w ≤ k * ENNReal.ofReal (period_pair_height L)) ∧
    0 < period_pair_height L

def derivative_continuity_estimate : Prop :=
  weierstrass_period_condition_1 → uniform_differentiability_condition → continuous_bound_condition → complex_derivative_area_formula → lattice_periodization_integral_bounds → continuous_derivative_condition_2 → analytic_weierstrass_condition_1

def differential_continuity_condition_17 : Prop :=
  weierstrass_period_condition_1 → complex_derivative_area_formula → lattice_periodization_integral_bounds → continuous_derivative_condition_2 → analytic_weierstrass_condition_1 → weierstrass_analytic_estimate

def slash_sum_invariance_condition : Prop :=
  ∀ (N p : ℕ) (g : ℍ → ℂ) (β : SL(2, ℤ)), p.Prime → β 0 0 = 1 → β 1 0 = -N → (p : ℤ) ∣ β 1 1 →
    (∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) → ∀ γ ∈ Gamma0 N,
      (g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)) ∣[(2 : ℤ)] γ =
        g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)

def prime_dvd_level_of_coeff_recurrence : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (e : ℤ), p.Prime → has_fourier_coefficients f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = e * a n) → p ∣ M

def differentiable_family_condition_1 : Prop := slash_sum_invariance_condition → prime_dvd_level_of_coeff_recurrence

def differential_family_condition_2 : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), p.Prime → has_fourier_coefficients f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = 0) → p ^ 2 ∣ M

def continuous_map_condition_2 : Prop := slash_sum_invariance_condition → prime_dvd_level_of_coeff_recurrence → differential_family_condition_2

def differentiability_condition_12 : Prop := weierstrass_analytic_condition_1 → prime_dvd_level_of_coeff_recurrence → differential_family_condition_2 → weierstrass_analytic_condition_2

def gamma_zero_prime_power_coset_permutation : Prop :=
  ∀ (N p k : ℕ), p.Prime → p ∣ N → ∀ γ ∈ Gamma0 N, ∃ (ρ : Equiv.Perm (Fin (p ^ k)))
    (δ : Fin (p ^ k) → SL(2, ℤ)), ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (p : ℤ) ^ k] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (p : ℤ) ^ k]

def continuous_family_condition : Prop := weierstrass_period_condition_1 → gamma_zero_prime_power_coset_permutation → weierstrass_analytic_condition_1 → curve_analytic_condition_1

end Corollaries_1
