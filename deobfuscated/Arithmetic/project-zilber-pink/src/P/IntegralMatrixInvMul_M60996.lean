import Mathlib
import P.ProjectiveLineZeroCount_M74077
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.analytic_family_algebra
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

theorem integral_matrix_inv_mul_1 {g : ℕ} (γ : GermExpressionBound g) : integral_matrix_over_ring ℝ γ⁻¹ * integral_matrix_over_ring ℝ γ = 1 := by
  have h : ((γ⁻¹ * γ : GermExpressionBound g) : upper_half_plane_relation g ℤ) = 1 := by rw [inv_mul_cancel]; rfl
  have h2 : (((γ⁻¹ : GermExpressionBound g) : upper_half_plane_relation g ℤ) * (γ : upper_half_plane_relation g ℤ)).map (Int.castRingHom ℝ) = 1 := by
    rw [show ((γ⁻¹ : GermExpressionBound g) : upper_half_plane_relation g ℤ) * (γ : upper_half_plane_relation g ℤ) = ((γ⁻¹ * γ : GermExpressionBound g) : upper_half_plane_relation g ℤ) from rfl, h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at h2
  exact h2

theorem map_int_symplectic_form (g : ℕ) : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem integral_matrix_preserves_symplectic_form_2 {g : ℕ} (γ : GermExpressionBound g) : (integral_matrix_over_ring ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * integral_matrix_over_ring ℝ γ = Matrix.J (Fin g) ℝ := by
  have h : (γ : upper_half_plane_relation g ℤ)ᵀ * Matrix.J (Fin g) ℤ * (γ : upper_half_plane_relation g ℤ) = Matrix.J (Fin g) ℤ :=
    SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrArg (fun M : upper_half_plane_relation g ℤ => M.map (Int.castRingHom ℝ)) h
  simp only [Matrix.map_mul] at h2
  rw [Matrix.transpose_map] at h2
  have blo_104 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := map_int_symplectic_form g
  rw [blo_104] at h2
  exact h2

def coordinate_pair_polynomial_1 (g : ℕ) : coordinate_linear_map_2 g → coordinate_linear_map_2 g → MvPolynomial (coordinate_linear_map_2 g × coordinate_linear_map_2 g) ℝ :=
  fun i j => ∑ k, MvPolynomial.C ((-Matrix.J (Fin g) ℝ) i k) * MvPolynomial.X (k, j)

theorem block_matrix_eq_neg_symplectic_mul {g : ℕ} (J : upper_half_plane_relation g ℝ) : blo_100 (coordinate_pair_polynomial_1 g) J = -Matrix.J (Fin g) ℝ * J := by
  ext i j
  simp [blo_100, coordinate_pair_polynomial_1, Matrix.mul_apply, map_sum]

theorem arithmetic_valuation_of_differential_estimates : analytic_polynomial_condition_113 := by
  intro u1 derivation_coordinate_eq_sum tensor_valuation_bound coordinate_ratio_bound g
  have h_le_2654 : ∀ v ∈ weight_submonoid g, lift_paired_indices v * lift_paired_indices v = -1 := fun v wed_100 => (derivation_coordinate_eq_sum g (sym v) wed_100).2.1.1
  have hpos : ∀ v ∈ weight_submonoid g, (-(Matrix.J (Fin g) ℝ * lift_paired_indices v)).PosDef := fun v wed_100 => (derivation_coordinate_eq_sum g (sym v) wed_100).2.1.2.2
  refine ⟨⟨PolynomialMatrixRepresentation.mk (MonoidHom.mk (OneHom.mk (fun γ : GermExpressionBound g => (γ : upper_half_plane_relation g ℤ)) rfl) fun _ _ => rfl) LinearMap.id
      (coordinate_pair_polynomial_1 g) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl, fun v => ?_⟩,
    ⟨PolynomialMatrixRepresentation.mk 1 0 (fun _ _ => 1) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl⟩⟩
  · intro v wed_100
    rw [block_matrix_eq_neg_symplectic_mul, neg_mul]
    exact hpos v wed_100
  · intro γ v wed_100
    change (integral_matrix_over_ring ℝ γ)ᵀ * blo_100 (coordinate_pair_polynomial_1 g) (lift_paired_indices (act_on_analytic_coordinates γ v)) * integral_matrix_over_ring ℝ γ = blo_100 (coordinate_pair_polynomial_1 g) (lift_paired_indices v)
    rw [block_matrix_eq_neg_symplectic_mul, block_matrix_eq_neg_symplectic_mul, ((tensor_valuation_bound g).2.2 γ).2 v wed_100]
    unfold period_relation_action
    have e : (integral_matrix_over_ring ℝ γ)ᵀ * (-Matrix.J (Fin g) ℝ * (integral_matrix_over_ring ℝ γ * lift_paired_indices v * integral_matrix_over_ring ℝ γ⁻¹)) * integral_matrix_over_ring ℝ γ =
        -((integral_matrix_over_ring ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * integral_matrix_over_ring ℝ γ) * lift_paired_indices v * (integral_matrix_over_ring ℝ γ⁻¹ * integral_matrix_over_ring ℝ γ) := by noncomm_ring
    rw [e, integral_matrix_preserves_symplectic_form_2, integral_matrix_inv_mul_1, mul_one]
  · intro v wed_100 w
    have hf : ∀ y, blo_100 (coordinate_pair_polynomial_1 g) (lift_paired_indices y) = -Matrix.J (Fin g) ℝ * lift_paired_indices y := fun y => block_matrix_eq_neg_symplectic_mul _
    simp only [hf]
    obtain ⟨-, hd⟩ := (u1 ℝ (invariant_forms_submodule g) (weight_submonoid g)).1 (coordinate_linear_map_2 g) (coordinate_linear_map_2 g) (coordinate_linear_map_2 g) (fun _ => -Matrix.J (Fin g) ℝ) lift_paired_indices
      (fun i j => analyticOnNhd_const) (tensor_valuation_bound g).2.1
    rw [hd v wed_100 w, (coordinate_ratio_bound g v wed_100 w).1]
    have h0 : matrix_directional_derivative ℝ (fun _ : invariant_forms_submodule g => -Matrix.J (Fin g) ℝ) v w = 0 := by
      ext i j
      simp [matrix_directional_derivative]
    rw [h0, zero_mul, zero_add]
    change -Matrix.J (Fin g) ℝ * matrix_directional_derivative ℝ lift_paired_indices v w = -Matrix.J (Fin g) ℝ * lift_paired_indices v * -(lift_paired_indices v * matrix_directional_derivative ℝ lift_paired_indices v w)
    have e : -Matrix.J (Fin g) ℝ * lift_paired_indices v * -(lift_paired_indices v * matrix_directional_derivative ℝ lift_paired_indices v w) =
        Matrix.J (Fin g) ℝ * (lift_paired_indices v * lift_paired_indices v) * matrix_directional_derivative ℝ lift_paired_indices v w := by noncomm_ring
    rw [e, h_le_2654 v wed_100]
    noncomm_ring
  · exact block_matrix_eq_neg_symplectic_mul _ |>.trans (neg_mul _ _)
  · intro v _
    have : blo_100 (g := g) (fun _ _ : Unit => (1 : MvPolynomial (coordinate_linear_map_2 g × coordinate_linear_map_2 g) ℝ)) (lift_paired_indices v) = 1 := by
      ext i j
      simp [blo_100, Subsingleton.elim i j]
    rw [this]
    exact Matrix.PosDef.one
  · intro γ v _
    simp [blo_100]
  · intro v _ w
    simp [blo_100, matrix_directional_derivative] <;> rfl

end is_admissible_matrix.holds_for_admissible_forms.analytic_family_algebra
