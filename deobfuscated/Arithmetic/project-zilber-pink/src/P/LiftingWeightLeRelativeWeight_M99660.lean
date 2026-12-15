import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542

noncomputable section
namespace SiegelGeometry.SiegelMatrices
open Matrix Complex
variable {g : ℕ}

theorem to_complex_mul (A B : upper_half_plane_relation g ℝ) : toC (A * B) = toC A * toC B := by
  simp only [toC]; exact Matrix.map_mul (f := Complex.ofRealHom)

theorem to_complex_add (A B : upper_half_plane_relation g ℝ) : toC (A + B) = toC A + toC B := by
  ext i j; simp [toC]

theorem complexify_sub (A B : upper_half_plane_relation g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

theorem to_complex_one : toC (1 : upper_half_plane_relation g ℝ) = 1 := by
  ext i j; simp [toC, one_apply]; split_ifs <;> simp

theorem complexify_transpose_2 (A : upper_half_plane_relation g ℝ) : toC Aᵀ = (toC A)ᵀ := by
  ext i j; simp [toC]

theorem complexify_symplectic_form : toC (J (Fin g) ℝ) = J (Fin g) ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [toC, Matrix.J, one_apply] <;> split_ifs <;> simp

theorem complexification_injective : Function.Injective (toC : upper_half_plane_relation g ℝ → upper_half_plane_relation g ℂ) :=
  Matrix.map_injective Complex.ofReal_injective

theorem conjugate_complexification_eq_self (A : upper_half_plane_relation g ℝ) : (toC A).map (starRingEnd ℂ) = toC A := by
  ext i j; simp [toC]

theorem witt_lift_involution (τ : WittCoordinateLift g) : disjoint_average_norm_dist_bounds (disjoint_average_norm_dist_bounds τ) = τ := by
  ext i j; simp [disjoint_average_norm_dist_bounds]

theorem map_conj_stacked_period_matrix (τ : WittCoordinateLift g) : (stacked_period_matrix τ).map (starRingEnd ℂ) = stacked_period_matrix (disjoint_average_norm_dist_bounds τ) := by
  ext i j; rcases i with i | i <;> simp [stacked_period_matrix, disjoint_average_norm_dist_bounds]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem conjugate_triples (τ : WittCoordinateLift g) : (derivation_to_triples τ).map (starRingEnd ℂ) = derivation_to_triples (disjoint_average_norm_dist_bounds τ) := by
  ext i j; rcases j with j | j <;> simp [derivation_to_triples, disjoint_average_norm_dist_bounds]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem derivation_mul_stacked_period_matrix_eq_zero (τ : WittCoordinateLift g) : derivation_to_triples τ * stacked_period_matrix τ = 0 := by
  simp [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows]

theorem period_product_eq_twice_imaginary (τ : WittCoordinateLift g) : derivation_to_triples (disjoint_average_norm_dist_bounds τ) * stacked_period_matrix τ = (2 * I) • (τ.map im).map ofReal := by
  simp only [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [disjoint_average_norm_dist_bounds, Complex.ext_iff]; ring

theorem matrix_difference_eq_smul_im (τ : WittCoordinateLift g) : derivation_to_triples τ * stacked_period_matrix (disjoint_average_norm_dist_bounds τ) = -((2 * I) • (τ.map im).map ofReal) := by
  simp only [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [disjoint_average_norm_dist_bounds, Complex.ext_iff]; ring

private theorem conj_mul_real_matrix {κ : Type} [Fintype κ] (A : upper_half_plane_relation g ℝ) (M : Matrix (power_series_order_ideal g) κ ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, conjugate_complexification_eq_self]

private theorem matrix_conjugate_smul {κ ι : Type} (c : ℂ) (M : Matrix κ ι ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

private theorem complex_inverse_im_mul {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    ((τ.map im)⁻¹).map ofReal * (τ.map im).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = ((τ.map im)⁻¹ * τ.map im).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem complex_im_mul_inv {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = (τ.map im * (τ.map im)⁻¹).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem complex_differential_decomposition (τ : WittCoordinateLift g) : disjoint_average_norm_dist_bounds τ = τ - (2 * I) • (τ.map im).map ofReal := by
  ext i j; simp [disjoint_average_norm_dist_bounds, Complex.ext_iff]; ring

theorem split {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    stacked_period_matrix τ * ((τ.map im)⁻¹).map ofReal * derivation_to_triples (disjoint_average_norm_dist_bounds τ) -
      stacked_period_matrix (disjoint_average_norm_dist_bounds τ) * ((τ.map im)⁻¹).map ofReal * derivation_to_triples τ = (2 * I) • 1 := by
  have hWY := complex_inverse_im_mul h
  have hYW := complex_im_mul_inv h
  have h_loc_7570 : ∀ M : WittCoordinateLift g, (τ.map im).map ofReal * (((τ.map im)⁻¹).map ofReal * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hYW, Matrix.one_mul]
  simp only [stacked_period_matrix, derivation_to_triples, Matrix.mul_assoc, Matrix.mul_fromCols, fromRows_mul, Matrix.one_mul,
    Matrix.mul_one, fromCols_fromRows_eq_fromBlocks]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  rw [complex_differential_decomposition τ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, hWY, hYW, h_loc_7570, Matrix.mul_one, smul_zero] <;> abel

theorem complex_structure_mul_period {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : toC (complex_of_rooted_direction_system τ) * stacked_period_matrix τ = I • stacked_period_matrix τ :=
  (((coefficient_norm_estimate g).1 τ h).2.2.2.2 (complex_of_rooted_direction_system τ)).2 rfl

theorem stacked_period_matrix_neg_imaginary {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : toC (complex_of_rooted_direction_system τ) * stacked_period_matrix (disjoint_average_norm_dist_bounds τ) = (-I) • stacked_period_matrix (disjoint_average_norm_dist_bounds τ) := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (complex_structure_mul_period h)
  simp only [conj_mul_real_matrix, matrix_conjugate_smul, map_conj_stacked_period_matrix, Complex.conj_I] at e
  exact e

theorem derivation_triples_imaginary {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : derivation_to_triples (disjoint_average_norm_dist_bounds τ) * toC (complex_of_rooted_direction_system τ) = I • derivation_to_triples (disjoint_average_norm_dist_bounds τ) := by
  have key : (2 * I) • (derivation_to_triples (disjoint_average_norm_dist_bounds τ) * toC (complex_of_rooted_direction_system τ)) = (2 * I) • (I • derivation_to_triples (disjoint_average_norm_dist_bounds τ)) := by
    rw [← Matrix.mul_one (derivation_to_triples (disjoint_average_norm_dist_bounds τ) * toC (complex_of_rooted_direction_system τ)), ← Matrix.mul_smul, ← split h]
    have e1 : derivation_to_triples (disjoint_average_norm_dist_bounds τ) * toC (complex_of_rooted_direction_system τ) * (stacked_period_matrix τ * ((τ.map im)⁻¹).map ofReal * derivation_to_triples (disjoint_average_norm_dist_bounds τ)) =
        I • ((2 * I) • derivation_to_triples (disjoint_average_norm_dist_bounds τ)) := by
      rw [show derivation_to_triples (disjoint_average_norm_dist_bounds τ) * toC (complex_of_rooted_direction_system τ) * (stacked_period_matrix τ * ((τ.map im)⁻¹).map ofReal * derivation_to_triples (disjoint_average_norm_dist_bounds τ)) =
        derivation_to_triples (disjoint_average_norm_dist_bounds τ) * (toC (complex_of_rooted_direction_system τ) * stacked_period_matrix τ) * ((τ.map im)⁻¹).map ofReal * derivation_to_triples (disjoint_average_norm_dist_bounds τ) by
          simp only [Matrix.mul_assoc]]
      rw [complex_structure_mul_period h, Matrix.mul_smul, period_product_eq_twice_imaginary, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, complex_im_mul_inv h]; simp
    have e2 : derivation_to_triples (disjoint_average_norm_dist_bounds τ) * toC (complex_of_rooted_direction_system τ) * (stacked_period_matrix (disjoint_average_norm_dist_bounds τ) * ((τ.map im)⁻¹).map ofReal * derivation_to_triples τ) = 0 := by
      rw [show derivation_to_triples (disjoint_average_norm_dist_bounds τ) * toC (complex_of_rooted_direction_system τ) * (stacked_period_matrix (disjoint_average_norm_dist_bounds τ) * ((τ.map im)⁻¹).map ofReal * derivation_to_triples τ) =
        derivation_to_triples (disjoint_average_norm_dist_bounds τ) * (toC (complex_of_rooted_direction_system τ) * stacked_period_matrix (disjoint_average_norm_dist_bounds τ)) * ((τ.map im)⁻¹).map ofReal * derivation_to_triples τ by
          simp only [Matrix.mul_assoc]]
      rw [stacked_period_matrix_neg_imaginary h, Matrix.mul_smul, derivation_mul_stacked_period_matrix_eq_zero]; simp
    rw [Matrix.mul_sub, e1, e2, sub_zero, smul_comm]
  exact smul_right_injective _ (by simp) key

theorem complexify_eq_imaginary_smul {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : derivation_to_triples τ * toC (complex_of_rooted_direction_system τ) = (-I) • derivation_to_triples τ := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (derivation_triples_imaginary h)
  simp only [Matrix.map_mul, conjugate_complexification_eq_self, matrix_conjugate_smul, conjugate_triples, witt_lift_involution,
    Complex.conj_I] at e
  exact e

theorem mul_stacked_period_matrix_injective {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {A B : upper_half_plane_relation g ℝ}
    (hAB : toC A * stacked_period_matrix τ = toC B * stacked_period_matrix τ) : A = B := by
  have hc : toC A * stacked_period_matrix (disjoint_average_norm_dist_bounds τ) = toC B * stacked_period_matrix (disjoint_average_norm_dist_bounds τ) := by
    have e := congrArg (Matrix.map · (starRingEnd ℂ)) hAB
    simp only [conj_mul_real_matrix, map_conj_stacked_period_matrix] at e
    exact e
  apply complexification_injective
  have key : (2 * I) • toC A = (2 * I) • toC B := by
    rw [← Matrix.mul_one (toC A), ← Matrix.mul_one (toC B), ← Matrix.mul_smul, ← Matrix.mul_smul,
      ← split h]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hAB, hc]
  exact smul_right_injective _ (by simp) key

theorem transition_matrix_to_complex (τ s : WittCoordinateLift g) : toC (siegel_transition_matrix τ s) = hermitian_pairing_eq_twice_norm_sq τ s + (hermitian_pairing_eq_twice_norm_sq τ s).map (starRingEnd ℂ) := by
  ext i j; simp [toC, siegel_transition_matrix, Complex.add_conj]

theorem conjugate_period_product (τ s : WittCoordinateLift g) :
    (hermitian_pairing_eq_twice_norm_sq τ s).map (starRingEnd ℂ) = stacked_period_matrix τ * s.map (starRingEnd ℂ) * derivation_to_triples τ := by
  simp only [hermitian_pairing_eq_twice_norm_sq, Matrix.map_mul, map_conj_stacked_period_matrix, conjugate_triples, witt_lift_involution]

theorem lifting_weight_le_relative_weight (τ s : WittCoordinateLift g) : derivation_to_triples τ * toC (siegel_transition_matrix τ s) * stacked_period_matrix τ =
    (4 : ℂ) • ((τ.map im).map ofReal * s * (τ.map im).map ofReal) := by
  rw [transition_matrix_to_complex, conjugate_period_product, Matrix.mul_add, Matrix.add_mul]
  have e1 : derivation_to_triples τ * hermitian_pairing_eq_twice_norm_sq τ s * stacked_period_matrix τ =
      (derivation_to_triples τ * stacked_period_matrix (disjoint_average_norm_dist_bounds τ)) * s * (derivation_to_triples (disjoint_average_norm_dist_bounds τ) * stacked_period_matrix τ) := by simp only [hermitian_pairing_eq_twice_norm_sq, Matrix.mul_assoc]
  have e2 : derivation_to_triples τ * (stacked_period_matrix τ * s.map (starRingEnd ℂ) * derivation_to_triples τ) * stacked_period_matrix τ =
      (derivation_to_triples τ * stacked_period_matrix τ) * s.map (starRingEnd ℂ) * (derivation_to_triples τ * stacked_period_matrix τ) := by simp only [Matrix.mul_assoc]
  rw [e1, e2, derivation_mul_stacked_period_matrix_eq_zero, matrix_difference_eq_smul_im, period_product_eq_twice_imaginary]
  simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_neg, smul_smul, ← neg_smul]; congr 1; linear_combination (-4 : ℂ) * Complex.I_sq

theorem hermitian_pairing_neg_imaginary {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (s : WittCoordinateLift g) : toC (complex_of_rooted_direction_system τ) * hermitian_pairing_eq_twice_norm_sq τ s = (-I) • hermitian_pairing_eq_twice_norm_sq τ s := by
  simp only [hermitian_pairing_eq_twice_norm_sq, ← Matrix.mul_assoc, stacked_period_matrix_neg_imaginary h, Matrix.smul_mul]

theorem hermitian_pairing_complex_structure {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (s : WittCoordinateLift g) : hermitian_pairing_eq_twice_norm_sq τ s * toC (complex_of_rooted_direction_system τ) = I • hermitian_pairing_eq_twice_norm_sq τ s := by
  simp only [hermitian_pairing_eq_twice_norm_sq, Matrix.mul_assoc, derivation_triples_imaginary h, Matrix.mul_smul]

theorem hermitian_pairing_add (τ s t : WittCoordinateLift g) : hermitian_pairing_eq_twice_norm_sq τ (s + t) = hermitian_pairing_eq_twice_norm_sq τ s + hermitian_pairing_eq_twice_norm_sq τ t := by
  simp only [hermitian_pairing_eq_twice_norm_sq, Matrix.mul_add, Matrix.add_mul]

theorem hermitian_pairing_smul_1 (τ s : WittCoordinateLift g) (c : ℂ) : hermitian_pairing_eq_twice_norm_sq τ (c • s) = c • hermitian_pairing_eq_twice_norm_sq τ s := by
  simp only [hermitian_pairing_eq_twice_norm_sq, Matrix.mul_smul, Matrix.smul_mul]

end SiegelGeometry.SiegelMatrices
