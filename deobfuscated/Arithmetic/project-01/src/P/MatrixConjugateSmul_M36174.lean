import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.LiftingWeightLeRelativeWeight_M99660

noncomputable section
namespace SiegelGeometry.FiniteMatrix_4
open Matrix Complex SiegelGeometry.SiegelMatrices
variable {g : ℕ}

theorem stacked_period_matrix_transpose {σ : WittCoordinateLift g} (hσ : σ.IsSymm) : (stacked_period_matrix σ)ᵀ = -(derivation_to_triples σ * J (Fin g) ℂ) := by
  ext i j
  rcases j with j | j <;>
    simp [stacked_period_matrix, derivation_to_triples, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem dual_period_matrix_transpose {σ : WittCoordinateLift g} (hσ : σ.IsSymm) : (derivation_to_triples σ)ᵀ = -(J (Fin g) ℂ * stacked_period_matrix σ) := by
  ext i j
  rcases i with i | i <;>
    simp [stacked_period_matrix, derivation_to_triples, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem period_product_symplectic_lie_identity {σ t : WittCoordinateLift g} (hσ : σ.IsSymm) (ht : t.IsSymm) :
    (stacked_period_matrix σ * t * derivation_to_triples σ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * (stacked_period_matrix σ * t * derivation_to_triples σ) = 0 := by
  rw [transpose_mul, transpose_mul, stacked_period_matrix_transpose hσ, dual_period_matrix_transpose hσ, ht.eq]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg, J_squared, Matrix.mul_one]
  abel

theorem matrix_conjugate_smul {m n : Type} (c : ℂ) (M : Matrix m n ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j
  simp

theorem place_specialization_siegel_transition {τ₀ : WittCoordinateLift g} (h : τ₀ ∈ exi_130 g) {s : WittCoordinateLift g} (hs : s.IsSymm) : PlaceSpecialization (siegel_transition_matrix τ₀ s) := by
  have hτ : τ₀.IsSymm := h.1
  have hb : (disjoint_average_norm_dist_bounds τ₀).IsSymm := hτ.map _
  have hs' : (s.map (starRingEnd ℂ)).IsSymm := hs.map _
  show (siegel_transition_matrix τ₀ s)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * siegel_transition_matrix τ₀ s = 0
  apply complexification_injective
  have e1 := period_product_symplectic_lie_identity hb hs
  have e2 := period_product_symplectic_lie_identity hτ hs'
  rw [← conjugate_period_product] at e2
  have hz : toC (0 : upper_half_plane_relation g ℝ) = 0 := by ext i j; simp [toC]
  rw [to_complex_add, to_complex_mul, to_complex_mul, complexify_transpose_2, complexify_symplectic_form, transition_matrix_to_complex, hz, transpose_add,
    Matrix.add_mul, Matrix.mul_add]
  have h_loc_19995 : (hermitian_pairing_eq_twice_norm_sq τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * hermitian_pairing_eq_twice_norm_sq τ₀ s = 0 := e1
  calc _ = ((hermitian_pairing_eq_twice_norm_sq τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * hermitian_pairing_eq_twice_norm_sq τ₀ s) +
        (((hermitian_pairing_eq_twice_norm_sq τ₀ s).map (starRingEnd ℂ))ᵀ * J (Fin g) ℂ +
          J (Fin g) ℂ * (hermitian_pairing_eq_twice_norm_sq τ₀ s).map (starRingEnd ℂ)) := by abel
    _ = 0 := by rw [h_loc_19995, e2, add_zero]

theorem siegel_transition_mem {τ₀ : WittCoordinateLift g} (h : τ₀ ∈ exi_130 g) (s : WittCoordinateLift g) : siegel_transition_matrix τ₀ s ∈ dist_le_of_approximates_linear τ₀ := by
  rw [dist_le_of_approximates_linear, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  apply complexification_injective
  have hz : toC (0 : upper_half_plane_relation g ℝ) = 0 := by ext i j; simp [toC]
  have c1 := hermitian_pairing_neg_imaginary h s
  have c2 := hermitian_pairing_complex_structure h s
  have curve_point_vanishing_of_fiber_hypotheses : toC (complex_of_rooted_direction_system τ₀) * (hermitian_pairing_eq_twice_norm_sq τ₀ s).map (starRingEnd ℂ) = I • (hermitian_pairing_eq_twice_norm_sq τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c1
    simp only [Matrix.map_mul, conjugate_complexification_eq_self, matrix_conjugate_smul] at this
    simpa using this
  have integer_ring_criterion_of_saturation : (hermitian_pairing_eq_twice_norm_sq τ₀ s).map (starRingEnd ℂ) * toC (complex_of_rooted_direction_system τ₀) = (-I) • (hermitian_pairing_eq_twice_norm_sq τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c2
    simp only [Matrix.map_mul, conjugate_complexification_eq_self, matrix_conjugate_smul] at this
    simpa using this
  rw [to_complex_add, to_complex_mul, to_complex_mul, transition_matrix_to_complex, hz, Matrix.mul_add, Matrix.add_mul, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation]
  simp only [neg_smul]
  abel

theorem derivation_mul_period_matrix_eq_zero {τ₀ : WittCoordinateLift g} (h : τ₀ ∈ exi_130 g) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ dist_le_of_approximates_linear τ₀) :
    derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) * toC Y * stacked_period_matrix τ₀ = 0 := by
  rw [dist_le_of_approximates_linear, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at hY
  have hc : toC (complex_of_rooted_direction_system τ₀) * toC Y = -(toC Y * toC (complex_of_rooted_direction_system τ₀)) := by
    rw [← to_complex_mul, ← to_complex_mul, eq_neg_iff_add_eq_zero, ← to_complex_add, hY]
    ext i j; simp [toC]
  have e1 : derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) * (toC (complex_of_rooted_direction_system τ₀) * toC Y) * stacked_period_matrix τ₀ = I • (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) * toC Y * stacked_period_matrix τ₀) := by
    rw [← Matrix.mul_assoc, derivation_triples_imaginary h]
    simp only [Matrix.smul_mul]
  have e2 : derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) * (toC (complex_of_rooted_direction_system τ₀) * toC Y) * stacked_period_matrix τ₀ =
      -(I • (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) * toC Y * stacked_period_matrix τ₀)) := by
    rw [hc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, complex_structure_mul_period h]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have spe_100 : (2 * I) • (derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) * toC Y * stacked_period_matrix τ₀) = 0 := by
    rw [two_mul, add_smul]
    rw [e1] at e2
    rw [eq_neg_iff_add_eq_zero] at e2
    exact e2
  exact (smul_eq_zero.mp spe_100).resolve_left (by simp [Complex.I_ne_zero])

theorem exists_unique_symmetric_transition {τ₀ : WittCoordinateLift g} (h : τ₀ ∈ exi_130 g) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ dist_le_of_approximates_linear τ₀)
    (hS : PlaceSpecialization Y) : ∃! s : WittCoordinateLift g, s.IsSymm ∧ siegel_transition_matrix τ₀ s = Y := by
  have hτ : τ₀.IsSymm := h.1
  set y : Matrix (Fin g) (Fin g) ℝ := τ₀.map im with hy
  have dif_105 : IsUnit y.det := (h.2.det_pos).ne'.isUnit
  have h_loc_10929 : y.IsSymm := hτ.map _
  set y' : WittCoordinateLift g := y.map ofReal with hy'
  set W : WittCoordinateLift g := (y⁻¹).map ofReal with hW
  have key : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have h_loc_10029 : W * y' = 1 := by
    rw [hW, hy', ← key, Matrix.nonsing_inv_mul _ dif_105, Matrix.map_one _ ofReal_zero ofReal_one]
  have h_loc_1835 : y' * W = 1 := by
    rw [hW, hy', ← key, Matrix.mul_nonsing_inv _ dif_105, Matrix.map_one _ ofReal_zero ofReal_one]
  have hsplit : stacked_period_matrix τ₀ * W * derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) - stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) * W * derivation_to_triples τ₀ = (2 * I) • 1 := split h
  have h_loc_8439 : derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) * (toC Y * stacked_period_matrix τ₀) = 0 := by
    rw [← Matrix.mul_assoc]; exact derivation_mul_period_matrix_eq_zero h hY
  have h_loc_7534 : stacked_period_matrix (disjoint_average_norm_dist_bounds τ₀) * (W * (derivation_to_triples τ₀ * (toC Y * stacked_period_matrix τ₀))) = -((2 * I) • (toC Y * stacked_period_matrix τ₀)) := by
    have := congrArg (· * (toC Y * stacked_period_matrix τ₀)) hsplit
    simp only [Matrix.sub_mul, Matrix.mul_assoc, h_loc_8439, Matrix.mul_zero, zero_sub, Matrix.smul_mul,
      Matrix.one_mul] at this
    rw [← this, neg_neg]
  have h_loc_12477 : (toC Y)ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * toC Y) := by
    have := congrArg toC hS
    rw [to_complex_add, to_complex_mul, to_complex_mul, complexify_transpose_2, complexify_symplectic_form] at this
    rw [eq_neg_iff_add_eq_zero, this]
    ext i j; simp [toC]
  have h_le_8599 : Wᵀ = W := by
    rw [hW, ← Matrix.transpose_map, Matrix.transpose_nonsing_inv, h_loc_10929.eq]
  have h_loc_11725 : (derivation_to_triples τ₀ * toC Y * stacked_period_matrix τ₀)ᵀ = derivation_to_triples τ₀ * toC Y * stacked_period_matrix τ₀ := by
    rw [transpose_mul, transpose_mul, stacked_period_matrix_transpose hτ, dual_period_matrix_transpose hτ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have h_le_2654 : ∀ X : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ, J (Fin g) ℂ * (J (Fin g) ℂ * X) = -X := by
      intro X; rw [← Matrix.mul_assoc, J_squared, Matrix.neg_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (toC Y)ᵀ, h_loc_12477, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc (J (Fin g) ℂ) (toC Y), h_le_2654, neg_neg]
  refine ⟨(1 / 4 : ℂ) • (W * (derivation_to_triples τ₀ * toC Y * stacked_period_matrix τ₀) * W), ⟨?_, ?_⟩, ?_⟩
  · show (_)ᵀ = _
    rw [transpose_smul, transpose_mul, transpose_mul, h_le_8599, h_loc_11725]
    simp only [Matrix.mul_assoc]
  · apply mul_stacked_period_matrix_injective h
    rw [transition_matrix_to_complex, conjugate_period_product, Matrix.add_mul]
    simp only [hermitian_pairing_eq_twice_norm_sq, Matrix.mul_assoc, derivation_mul_stacked_period_matrix_eq_zero, Matrix.mul_zero, add_zero]
    have h_loc_16342 : derivation_to_triples (disjoint_average_norm_dist_bounds τ₀) * stacked_period_matrix τ₀ = (2 * I) • y' := period_product_eq_twice_imaginary τ₀
    rw [h_loc_16342]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, h_loc_10029, Matrix.mul_one, h_loc_7534,
      smul_neg]
    rw [← neg_smul]
    have hc : -(2 * I * (1 / 4) * (2 * I)) = 1 := by
      ring_nf; rw [I_sq]; norm_num
    rw [hc, one_smul]
  · rintro s' ⟨-, hs'⟩
    have hlo_119 : derivation_to_triples τ₀ * toC (siegel_transition_matrix τ₀ s') * stacked_period_matrix τ₀ = (4 : ℂ) • (y' * s' * y') := lifting_weight_le_relative_weight τ₀ s'
    rw [hs'] at hlo_119
    rw [hlo_119, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show W * (y' * s' * y') * W = W * y' * s' * (y' * W) by simp only [Matrix.mul_assoc], h_loc_10029, h_loc_1835,
      Matrix.one_mul, Matrix.mul_one]
    norm_num

end SiegelGeometry.FiniteMatrix_4
