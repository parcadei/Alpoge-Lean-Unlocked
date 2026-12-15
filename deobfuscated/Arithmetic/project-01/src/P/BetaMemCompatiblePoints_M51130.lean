import Mathlib
import P.PolynomialAtlasHypotheses_M98368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.P.PolynomialDifferentials_1

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem norm_eval_product_lt_one {u : ℂ} (hu : u ∈ matrix_point_compatibility) : ‖eval_product_coeff_relation u‖ < 1 := by
  rw [norm_q_param_1, ← Real.exp_zero]
  have h : 0 < u.im := hu
  exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])

theorem place_parameter_mem_unit_ball {u : ℂ} (hu : u ∈ matrix_point_compatibility) : eval_product_coeff_relation u ∈ ball (0 : ℂ) 1 := by
  simpa [mem_ball, dist_zero_right] using norm_eval_product_lt_one hu

theorem imaginary_part_period_formula {n : ℕ} (P : FinitePadicDifferentialData n) {u : ℂ} (hu : u ∈ matrix_point_compatibility) (k : Fin n) :
    P.frame_residual ≤ (P.β u k).im := by
  have h1 := P.residual_le_im k (eval_product_coeff_relation u) (place_parameter_mem_unit_ball hu)
  have h2 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hu)
  simp only [FinitePadicDifferentialData.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero]
  linarith

theorem beta_mem_compatible_points {n : ℕ} (P : FinitePadicDifferentialData n) {u : ℂ} (hu : u ∈ matrix_point_compatibility) (k : Fin n) : P.β u k ∈ matrix_point_compatibility :=
  lt_of_lt_of_le P.frame_residual_pos (imaginary_part_period_formula P hu k)

theorem mobius_transform_eq_smul (γ : SL(2, ℤ)) (τ : ℍ) : exists_polynomial_mobius_transform γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
  rw [coe_specialLinearGroup_apply]
  simp [exists_polynomial_mobius_transform]

theorem differential_factor_mobius_invariant (hJ1 : complex_sequence_estimate) (γ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ matrix_point_compatibility) : complex_differential_factor (exists_polynomial_mobius_transform γ w) = complex_differential_factor w := by
  let τ : ℍ := ⟨w, hw⟩
  have hτ : (τ : ℂ) = w := rfl
  have h := mobius_transform_eq_smul γ τ
  rw [hτ] at h
  rw [h, complex_restrict_upper_half_plane, (hJ1.2.1 γ τ).1, ← complex_restrict_upper_half_plane, hτ]

theorem complex_transform_action_invariant (hJ1 : complex_sequence_estimate) {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : ∀ k, z k ∈ matrix_point_compatibility) :
    complex_coordinate_transform_1 (arithmeticAction_1 γ z) = complex_coordinate_transform_1 z := by
  funext k
  exact differential_factor_mobius_invariant hJ1 (γ k) (hz k)

end EllipticFunctionArithmetic.P.PolynomialDifferentials_1
