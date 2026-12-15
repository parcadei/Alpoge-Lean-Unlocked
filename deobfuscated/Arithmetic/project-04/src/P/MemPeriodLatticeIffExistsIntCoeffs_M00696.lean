module
public import P.MatrixFactorNeZero_M33486

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem int_add_mul_tau_inj (τ : ℍ) {m k m' k' : ℤ} :
    (m : ℂ) + k * τ = m' + k' * τ ↔ m = m' ∧ k = k' := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, zero_add, add_zero] at has_fderiv_at_im_of_has_deriv_at
  have hk : k = k' := by exact_mod_cast mul_right_cancel₀ τ.im_pos.ne' has_fderiv_at_im_of_has_deriv_at
  subst hk
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

theorem mem_period_lattice_iff_exists_int_coeffs {τ : ℍ} {ω : ℂ} :
    ω ∈ (period_pair_of_tau τ).lattice ↔ ∃ m k : ℤ, ω = m + k * τ := by
  rw [PeriodPair.mem_lattice]
  exact ⟨fun ⟨m, k, h⟩ ↦ ⟨m, k, by rw [← h]; simp [period_pair_of_tau]⟩,
    fun ⟨m, k, h⟩ ↦ ⟨m, k, by rw [h]; simp [period_pair_of_tau]⟩⟩

theorem mem_scaled_lattice_iff_5 {Λ : PeriodPair} {c : ℂ} {τ : ℍ}
    (hΛ : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (period_pair_of_tau τ).lattice, z = c * ω) (z : ℂ) :
    z ∈ Λ.lattice ↔ ∃ m k : ℤ, z = c * (m + k * τ) := by
  rw [hΛ]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    obtain ⟨m, k, rfl⟩ := mem_period_lattice_iff_exists_int_coeffs.mp hω
    exact ⟨m, k, rfl⟩
  · rintro ⟨m, k, rfl⟩
    exact ⟨_, mem_period_lattice_iff_exists_int_coeffs.mpr ⟨m, k, rfl⟩, rfl⟩

theorem matrix_factor_identities {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : PrescribedLocalFactors X τ₁ τ₂) :
    matrix_factor X τ₁ = X 0 0 - X 1 0 * τ₂ ∧ matrix_factor X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  have hD : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := fun hD ↦
    matrix_factor_ne_zero hX (by rw [matrix_factor, hD, div_zero])
  have dif_105 : (X.det : ℂ) = X 0 0 * X 1 1 - X 0 1 * X 1 0 := by
    rw [det_fin_two]
    push_cast
    ring
  have h := hX.2
  constructor
  · rw [matrix_factor, div_eq_iff hD, dif_105]
    linear_combination (-(X 1 0 : ℂ)) * h
  · rw [matrix_factor, div_mul_eq_mul_div, div_eq_iff hD, dif_105]
    linear_combination (X 1 1 : ℂ) * h

theorem matrix_factor_smul (k : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    matrix_factor (k • X) τ = k * matrix_factor X τ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [matrix_factor]
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  simp only [matrix_factor, det_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul,
    Int.cast_mul, Int.cast_pow]
  rw [show (k : ℂ) * X 1 0 * τ + k * X 1 1 = k * (X 1 0 * τ + X 1 1) by ring, pow_two, mul_assoc,
    mul_div_mul_left _ _ hk', mul_div_assoc]

theorem is_unit_of_dvd_generator_entries {τ₁ τ₂ : ℍ} {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (h_le_5730 : PrescribedLocalFactors X₀ τ₁ τ₂) (hgen : ∀ X, PrescribedLocalFactors X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀) (d : ℤ)
    (hd : ∀ i j, d ∣ X₀ i j) : IsUnit d := by
  choose Y hY using hd
  set X' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of Y with h_arg_9343
  have hX : X₀ = d • X' := by
    ext i j
    simp [X', hY i j]
  have dif_105 : X₀.det = d ^ 2 * X'.det := by rw [hX, det_smul, Fintype.card_fin]
  have hpos : 0 < X'.det := pos_of_mul_pos_right (dif_105 ▸ h_le_5730.1) (sq_nonneg d)
  have has_matrix_derivative_at_ratio : (d : ℂ) ≠ 0 := by
    rintro h0
    rw [Int.cast_eq_zero] at h0
    have h1 := h_le_5730.1
    rw [dif_105, h0] at h1
    simp at h1
  have hX' : PrescribedLocalFactors X' τ₁ τ₂ := by
    refine ⟨hpos, mul_left_cancel₀ has_matrix_derivative_at_ratio ?_⟩
    have h2 := h_le_5730.2
    simp only [hY] at h2
    push_cast at h2
    simp only [X', of_apply]
    linear_combination h2
  obtain ⟨k, hk⟩ := hgen X' hX'
  have h3 : X'.det = (k * d) ^ 2 * X'.det := by
    conv_lhs => rw [hk, hX, smul_smul, det_smul, Fintype.card_fin]
  have h4 : (k * d) ^ 2 = 1 := mul_right_cancel₀ hpos.ne' (h3.symm.trans (one_mul _).symm)
  exact isUnit_of_dvd_one ⟨k ^ 2 * d, by linear_combination (-1 : ℤ) * h4⟩

end Corollaries_1.SubspaceDegree
