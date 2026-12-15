module
public import P.CountableSlashZeros_M62899

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma measurable_image_modular_domain : MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := by
  refine measurableEmbedding_coe.measurableSet_image.mpr (IsClosed.measurableSet ?_)
  exact (isClosed_le continuous_const (Complex.continuous_normSq.comp continuous_coe)).inter
    (isClosed_le (continuous_abs.comp continuous_re) continuous_const)

private lemma enorm_mul_two_pi_i_sq (c : ℕ) :
    ‖(c : ℂ) * (2 * π * Complex.I)‖ₑ ^ 2 = ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  simp [Complex.norm_real, abs_of_pos pi_pos]
  ring

theorem ae_measurable_fundamental_domain_fiber_count (hE : weierstrass_period_condition_1) (hA : complex_derivative_area_formula) {M : ℕ}
    (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} {c : ℕ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0)
    (hf : has_fourier_coefficients f a) (σ : SL(2, ℤ)) :
    AEMeasurable (fun w : ℂ => (((((↑) : ℍ → ℂ) '' ModularGroup.fd) ∩
        (fun z : ℂ => (c : ℂ) * integral_fourier_series a (σ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞)) ∧
    ∫⁻ w : ℂ, (((((↑) : ℍ → ℂ) '' ModularGroup.fd) ∩
        (fun z : ℂ => (c : ℂ) * integral_fourier_series a (σ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞) =
      ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) * upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) ModularGroup.fd := by
  set F : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ with hF
  set g : ℂ → ℂ := fun z => (c : ℂ) * integral_fourier_series a (σ • ofComplex z) with hg
  set U : Set ℂ := {z | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hsU : ((↑) : ℍ → ℂ) '' ModularGroup.fd ⊆ U := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  have has_deriv_at_radial_eval : ∀ z ∈ U, HasDerivAt g ((c : ℂ) * (2 * π * Complex.I * F (ofComplex z))) z := by
    intro z hz
    have h := (hE M f a hM hf).2.1 σ (ofComplex z)
    rw [ofComplex_apply_of_im_pos hz] at h ⊢
    exact h.const_mul (c : ℂ)
  have hdiff : DifferentiableOn ℂ g U := fun z hz => (has_deriv_at_radial_eval z hz).differentiableAt.differentiableWithinAt
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have automorphy_function_size : {z ∈ U | deriv g z = 0}.Countable := by
    refine (countable_slash_zeros f ha hf σ).mono ?_
    rintro z ⟨hz, h_loc_8439⟩
    refine ⟨hz, ?_⟩
    rw [(has_deriv_at_radial_eval z hz).deriv] at h_loc_8439
    simpa [hc0, pi_ne_zero, Complex.I_ne_zero] using h_loc_8439
  obtain ⟨h1, h2⟩ := hA g U _ hUo hdiff hsU measurable_image_modular_domain automorphy_function_size
  refine ⟨h1, h2.trans ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ z ∈ ((↑) : ℍ → ℂ) '' ModularGroup.fd, ‖deriv g z‖ₑ ^ 2 =
      ‖(c : ℂ) * (2 * π * Complex.I)‖ₑ ^ 2 * ‖F (ofComplex z)‖ₑ ^ 2 := by
    intro z hz
    rw [(has_deriv_at_radial_eval z (hsU hz)).deriv, ← mul_pow, ← enorm_mul]
    congr 2
    ring
  rw [setLIntegral_congr_fun measurable_image_modular_domain exists_ad_nilpotent_eigenvector_of_row_pairings,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top), enorm_mul_two_pi_i_sq]
  rfl

end Corollaries_1
