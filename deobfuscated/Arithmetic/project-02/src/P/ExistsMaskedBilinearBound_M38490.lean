import P.MaskedLocalMass_M59388

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace residue_map_error_bounds

def realization_pairing (A : MaskedCoefficientBounds) (P : A.IntegralFieldRealization) (y z : A.M.F) : ℝ :=
  ∫ p, |p.1 - p.2| ∂Mri_100.theta_add_two_smul (A.map_105 P (y ⊞₂ z)) (A.map_105 P y ⊞₂ A.map_105 P z)

theorem exists_masked_bilinear_bound (A : MaskedCoefficientBounds) (P : A.IntegralFieldRealization) {y z : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) :
    dist (A.map_105 P (y ⊞₂ z)) (A.map_105 P y ⊞₂ A.map_105 P z) ^ 2 ≤ 4 * R * realization_pairing A P y z ∧
      matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P z) - matrix_family_bilinear_form y z ≤ 2 * R * realization_pairing A P y z := by
  have my : scale_radius_condition_1 y 1 R := scale_radius_one_iff.2 hy
  have prime_ideal_matrix_lift : scale_radius_condition_1 z 1 R := scale_radius_one_iff.2 hz
  have h_loc_7924 : scale_radius_condition_1 (y ⊞₂ z) 1 ((R + R : ℕ) : ℝ) := by
    rw [Nat.cast_add]; exact my.box one_pos prime_ideal_matrix_lift
  have m₁ : scale_radius_condition_1 (A.map_105 P (y ⊞₂ z)) 1 ((R + R : ℕ) : ℝ) :=
    scale_radius_one_iff.2 (A.bounded_filtration_map_residue P (scale_radius_one_iff.1 h_loc_7924))
  have m₂ : scale_radius_condition_1 (A.map_105 P y ⊞₂ A.map_105 P z) 1 ((R : ℝ) + R) :=
    (scale_radius_one_iff.2 (A.bounded_filtration_map_residue P hy)).box one_pos (scale_radius_one_iff.2 (A.bounded_filtration_map_residue P hz))
  rw [Nat.cast_add] at m₁
  obtain ⟨h₁, h₂⟩ := Mri_100.second_moment_sub_le_integral_dist m₁.exists_computable_growth_exponent m₂.exists_computable_growth_exponent
  rw [norm_add_sq_1, A.integrality_test_map_residue P, A.integrality_test_map_residue P, A.integrality_test_map_residue P, norm_add_sq_1] at h₂
  unfold realization_pairing
  constructor <;> linarith

end residue_map_error_bounds

open residue_map_error_bounds in
theorem measure_of_binary_sum (l1 : local_binary_sum_bound) : residue_map_error_bounds := by
  intro A y z R _ exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have h_loc_795 := fun (P : Nat.Primes) (s : Finset (A.Pol_101 →+* witt_vector_ring P)) => l1 A y z R P s exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨⟨fun P => sq_nonneg _, fun P s => ?_⟩, ⟨fun P => sub_nonneg.2 (A.pairing_le_residue_pairing P y z), fun P s => ?_⟩⟩
  · calc ∑ τ ∈ s, dist (A.map_105 ⟨P, τ⟩ (y ⊞₂ z)) (A.map_105 ⟨P, τ⟩ y ⊞₂ A.map_105 ⟨P, τ⟩ z) ^ 2
        ≤ ∑ τ ∈ s, 4 * R * realization_pairing A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (exists_masked_bilinear_bound A ⟨P, τ⟩ hy hz).1
      _ = 4 * R * ∑ τ ∈ s, realization_pairing A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * R * (A.dim * (2 * A.B.homogeneous_gradient_estimate P y z)) := mul_le_mul_of_nonneg_left (h_loc_795 P s) (by positivity)
      _ = A.dim * (8 * R * A.B.homogeneous_gradient_estimate P y z) := by ring
  · calc ∑ τ ∈ s, (matrix_family_bilinear_form (A.map_105 ⟨P, τ⟩ y) (A.map_105 ⟨P, τ⟩ z) - matrix_family_bilinear_form y z)
        ≤ ∑ τ ∈ s, 2 * R * realization_pairing A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (exists_masked_bilinear_bound A ⟨P, τ⟩ hy hz).2
      _ = 2 * R * ∑ τ ∈ s, realization_pairing A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * R * (A.dim * (2 * A.B.homogeneous_gradient_estimate P y z)) := mul_le_mul_of_nonneg_left (h_loc_795 P s) (by positivity)
      _ = A.dim * (4 * R * A.B.homogeneous_gradient_estimate P y z) := by ring

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
