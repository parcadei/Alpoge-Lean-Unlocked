import P.HeightGrowthBoundsMono_M77963
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.PolynomialMatrixEnvelopeLe_M06226
import P.PolynomialSpecializationConditionHolds_M60207

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29
open Matrix
open SiegelGeometry (real_matrix_of_int DifferentialHeightData)

theorem complex_transform_identity : complex_transform_relation := fun κ _ _ R hR hκ Q B P P' Z χ ν e z w d s h0 t => by
  have maximal_valuation_difference : 1 ≤ R := by unfold ContainsSpecialLinear_1 at hR; omega
  have LieRepresentationData : (0 : ℝ) < R := by exact_mod_cast maximal_valuation_difference
  obtain ⟨C, hC, H⟩ := SiegelGeometry.polynomial_specialization_condition_holds_6 κ (1 / R) (by positivity) R hR hκ (by rw [one_div, inv_inv])
  have e' : P' * P = 1 := mul_eq_one_comm.1 e
  have e2 : ∀ X : Matrix κ κ ℝ, P * (P' * X) = X := fun X => by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  have spe_100 : ∀ X : Matrix κ κ ℝ, P'ᵀ * (Pᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, e, transpose_one, Matrix.one_mul]
  have u : IsUnit (Pᵀ * Q * P).det := by
    have := isUnit_det_of_right_inverse e
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (real_matrix_of_int Z)ᵀ * (Pᵀ * Q * P) = Pᵀ * Q * P * real_matrix_of_int Z := by
    rw [z]
    simp only [transpose_mul, Matrix.mul_assoc, e2, spe_100]
    rw [← Matrix.mul_assoc _ Q, s, Matrix.mul_assoc]
  have tendsto_padic_of_pow_dvd_sub : (real_matrix_of_int Z * real_matrix_of_int Z).trace ≤ ν := by
    rw [z]
    simp only [Matrix.mul_assoc, e2]
    rwa [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.mul_one]
  have B' := H (Pᵀ * Q * P) χ ν {Z} w h0 (fun A h => by
      rw [Set.mem_singleton_iff.1 h, s', trace_mul_comm, Matrix.mul_assoc _ _ (real_matrix_of_int Z), nonsing_inv_mul_cancel_left _ _ u]
      exact tendsto_padic_of_pow_dvd_sub) Z rfl
    (Submodule.subset_span ⟨Z, rfl, by rw [Matrix.mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]⟩)
  have C1 : C ≤ A 1 R := hC.trans (by exact_mod_cast polynomial_matrix_envelope_le (k := 5) maximal_valuation_difference le_rfl)
  exact fun i j => (B' i j).trans (mul_le_mul_of_nonneg_right C1 h0.le)

end PolynomialMethods.multivariate_polynomial_condition_29
