import P.ExistsBoundedReductionOfLocalBounds_M42699

noncomputable section
open Matrix
open scoped InnerProductSpace
namespace SmoothHypersurfaces_1.centralizes_rational_vector
namespace integer_exponent_data
variable {r : ℕ} (Y Z : Matrix (Fin r) (Fin r) ℂ)
theorem integral_field_realization_norm_of_coords : ‖exi_110 Y‖ ^ 2 = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl
theorem exists_uniform_bound_of_small_sq_integral (β : Fin r → ℂ) : exists_bounded_radical_certificate (Y *ᵥ β) ≤ ‖exi_110 Y‖ ^ 2 * exists_bounded_radical_certificate β := by
  rw [integral_field_realization_norm_of_coords, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun j _ => norm_mul_le (Y i j) (β j)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
theorem homogeneous_gradient_estimate : ‖exi_110 (Y * Z)‖ ^ 2 = ∑ j, exists_bounded_radical_certificate (Y *ᵥ fun i => Z i j) := by
  rw [integral_field_realization_norm_of_coords, Finset.sum_comm]
  rfl
end integer_exponent_data
open integer_exponent_data

theorem matrix_euclidean_coordinates_properties : bounded_reduction_derivative_condition := fun r => by
  refine ⟨⟨fun Y Z e => Matrix.ext fun i j => congrArg (fun v : EuclideanSpace ℂ (Fin r × Fin r) => v (i, j)) e,
    fun v => ⟨Matrix.of fun i j => v (i, j), rfl⟩⟩, fun Y Z => ⟨?_, (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_,
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_, integer_exponent_data.homogeneous_gradient_estimate Y Z, exists_uniform_bound_of_small_sq_integral Y, fun a h => ?_⟩⟩
  · rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [integer_exponent_data.homogeneous_gradient_estimate, mul_pow, integral_field_realization_norm_of_coords Z, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => exists_uniform_bound_of_small_sq_integral Y _
  · rw [integral_field_realization_norm_of_coords, integral_field_realization_norm_of_coords, Finset.sum_comm]
    simp
  rcases r.eq_zero_or_pos with rfl | p
  · simp [Subsingleton.elim Y 0]
  have a0 := (norm_nonneg _).trans (h ⟨0, p⟩ ⟨0, p⟩)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((integral_field_realization_norm_of_coords Y).trans_le ((Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SmoothHypersurfaces_1.centralizes_rational_vector
