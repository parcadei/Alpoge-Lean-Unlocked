import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.PolynomialContinuity_M27385
import P.LiftingWeightLeRelativeWeight_M99660

noncomputable section
namespace SiegelGeometry.ComplexMatrixAlgebra
open Matrix Complex
variable {g : ℕ}

private theorem derivation_mul_period_matrix_eq_zero (τ : WittCoordinateLift g) : derivation_to_triples (disjoint_average_norm_dist_bounds τ) * stacked_period_matrix τ = τ - disjoint_average_norm_dist_bounds τ := by
  simp [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows, sub_eq_add_neg]

private theorem period_difference_inv_mul {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : (τ - disjoint_average_norm_dist_bounds τ)⁻¹ * (τ - disjoint_average_norm_dist_bounds τ) = 1 := by
  have hy : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit
  have h_loc_7969 : (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
    have e : ((τ.map im) * (τ.map im)⁻¹).map ofReal =
        (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal := Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, Matrix.mul_nonsing_inv _ hy]
    simp
  have hw : (τ - disjoint_average_norm_dist_bounds τ) * ((2 * I)⁻¹ • ((τ.map im)⁻¹).map ofReal) = 1 := by
    rw [← derivation_mul_period_matrix_eq_zero, SiegelMatrices.period_product_eq_twice_imaginary, Matrix.smul_mul, Matrix.mul_smul, h_loc_7969, smul_smul,
      mul_inv_cancel₀ (by simp), one_smul]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hw)

private theorem stacked_period_matrix_factor (τ₀ s : WittCoordinateLift g) :
    toC (siegel_transition_matrix τ₀ s) * stacked_period_matrix τ₀ = stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) * (s * (τ₀ - disjoint_average_norm_dist_bounds τ₀)) := by
  rw [SiegelMatrices.transition_matrix_to_complex, Matrix.add_mul, SiegelMatrices.conjugate_period_product]
  simp only [hermitian_pairing_eq_twice_norm_sq, Matrix.mul_assoc, SiegelMatrices.derivation_mul_stacked_period_matrix_eq_zero, Matrix.mul_zero, add_zero, derivation_mul_period_matrix_eq_zero]

private theorem stacked_period_matrix_translate {τ₀ s : WittCoordinateLift g} (h : τ₀ ∈ exi_130 g)
    (hd : ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s).det ≠ 0) :
    toC (1 + siegel_transition_matrix τ₀ s) * stacked_period_matrix τ₀ = stacked_period_matrix (translate_witt_lift τ₀ s) * (1 + s * (τ₀ - disjoint_average_norm_dist_bounds τ₀)) := by
  have h1 := period_difference_inv_mul h
  have h2 : ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s)⁻¹ * ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit hd)
  have h3 : ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s)⁻¹ * (1 + s * (τ₀ - disjoint_average_norm_dist_bounds τ₀)) = τ₀ - disjoint_average_norm_dist_bounds τ₀ := by
    have : 1 + s * (τ₀ - disjoint_average_norm_dist_bounds τ₀) = ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s) * (τ₀ - disjoint_average_norm_dist_bounds τ₀) := by
      rw [Matrix.add_mul, h1]
    rw [this, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have top : translate_witt_lift τ₀ s * (1 + s * (τ₀ - disjoint_average_norm_dist_bounds τ₀)) = τ₀ + disjoint_average_norm_dist_bounds τ₀ * (s * (τ₀ - disjoint_average_norm_dist_bounds τ₀)) := by
    rw [translate_witt_lift, Matrix.add_mul, h3, Matrix.mul_add, Matrix.mul_one]
    abel
  rw [SiegelMatrices.to_complex_add, SiegelMatrices.to_complex_one, Matrix.add_mul, Matrix.one_mul, stacked_period_matrix_factor]
  simp only [stacked_period_matrix, fromRows_mul, Matrix.one_mul, top]
  ext i j
  rcases i with i | i <;> simp

theorem siegel_transition_identity {τ₀ : WittCoordinateLift g} (h : τ₀ ∈ exi_130 g) {s : WittCoordinateLift g} (hs : s ∈ scaled_ball_mean_le_integral τ₀) :
    complex_of_rooted_direction_system (translate_witt_lift τ₀ s) * (1 + siegel_transition_matrix τ₀ s) = (1 + siegel_transition_matrix τ₀ s) * complex_of_rooted_direction_system τ₀ := by
  obtain ⟨hu, -, hd⟩ := (polynomial_continuity g τ₀ h).2.1 s hs
  have key := stacked_period_matrix_translate h hd
  apply SiegelMatrices.mul_stacked_period_matrix_injective h
  have lhs : toC (complex_of_rooted_direction_system (translate_witt_lift τ₀ s) * (1 + siegel_transition_matrix τ₀ s)) * stacked_period_matrix τ₀ =
      I • (stacked_period_matrix (translate_witt_lift τ₀ s) * (1 + s * (τ₀ - disjoint_average_norm_dist_bounds τ₀))) := by
    rw [SiegelMatrices.to_complex_mul, Matrix.mul_assoc, key, ← Matrix.mul_assoc, SiegelMatrices.complex_structure_mul_period hu,
      Matrix.smul_mul]
  have rhs : toC ((1 + siegel_transition_matrix τ₀ s) * complex_of_rooted_direction_system τ₀) * stacked_period_matrix τ₀ =
      I • (stacked_period_matrix (translate_witt_lift τ₀ s) * (1 + s * (τ₀ - disjoint_average_norm_dist_bounds τ₀))) := by
    rw [SiegelMatrices.to_complex_mul, Matrix.mul_assoc, SiegelMatrices.complex_structure_mul_period h, Matrix.mul_smul, key]
  rw [lhs, rhs]

end SiegelGeometry.ComplexMatrixAlgebra
