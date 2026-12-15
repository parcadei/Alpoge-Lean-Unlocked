import P.MaskedLocalMass_M00037

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace binary_degree_defect

theorem scale_expression_nonneg (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.homogeneous_gradient_estimate ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem summable_log_prime_weights (eq : local_pairing_eq_sum) (fin : summable_log_prime_measure) {A : MaskedCoefficientBounds} {y z : A.M.F} {R : ℕ} (exists_map_of_commuting_action : A.type_a_weight_parity_condition y)
    (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.homogeneous_gradient_estimate ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i exists_map_of_commuting_action finite_of_separating_valuations hy hz).2

theorem step_sum_identity {A : MaskedCoefficientBounds} {y : A.M.F} {R : ℝ} (hy : scale_radius_condition_1 y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.finrank_adjoin_le_card_of_galois_labels (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.finrank_adjoin_le_card_of_galois_labels (y.step (i * 1)) :=
  scale_radius_condition_1.integral_step_eq_sum_1 one_pos hy A.finrank_adjoin_le_card_of_galois_labels A.degree_bound_of_coordinates_mem A.degree_top_1 (by rwa [mul_one])

theorem log_weighted_prime_tsum_le (merge : PrimePlace.number_field_prime_arithmetic_condition) (sup : ArithmeticPrimeBounds.number_field_measure_degree_condition) {A : MaskedCoefficientBounds} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (finite_of_separating_valuations : A.type_a_weight_parity_condition z) (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.homogeneous_gradient_estimate ℓ y z ≤
      A.D y + A.D z - A.D (y ⊞₂ z) + 96 * R * Real.log (2 * R) := by
  have my : scale_radius_condition_1 y 1 R := scale_radius_one_iff.2 hy
  have prime_ideal_matrix_lift : scale_radius_condition_1 z 1 R := scale_radius_one_iff.2 hz
  have h := merge A one_pos (by exact_mod_cast hR) exists_map_of_commuting_action finite_of_separating_valuations my prime_ideal_matrix_lift A.finrank_adjoin_le_card_of_galois_labels A.degree_bound_of_coordinates_mem (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => sup A S S' hS hS'
  have hfl : ⌊(R : ℝ) / 1⌋₊ = R := by rw [div_one, Nat.floor_natCast]
  rw [hfl, Finset.sum_add_distrib, div_one] at h
  have h_loc_19286 := step_sum_identity my (r := R) le_rfl
  have polynomial_index_of_pair := step_sum_identity prime_ideal_matrix_lift (r := R) le_rfl
  have h_loc_10367 := step_sum_identity (my.box one_pos prime_ideal_matrix_lift) (r := 2 * R) (by push_cast; linarith)
  push_cast at h_loc_10367
  simp only [MaskedCoefficientBounds.D, h_loc_19286, polynomial_index_of_pair, h_loc_10367]
  linarith

end binary_degree_defect

open binary_degree_defect in
theorem binary_degree_defect_of_summable (merge : PrimePlace.number_field_prime_arithmetic_condition) (sup : ArithmeticPrimeBounds.number_field_measure_degree_condition) (eq : local_pairing_eq_sum)
    (fin : summable_log_prime_measure) : binary_degree_defect := by
  intro A y z R hR exists_map_of_commuting_action finite_of_separating_valuations hy hz
  refine ⟨fun ℓ => scale_expression_nonneg A ℓ y z, fun s => ?_⟩
  have hs := (summable_log_prime_weights eq fin exists_map_of_commuting_action finite_of_separating_valuations hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (scale_expression_nonneg A ℓ y z)
  have ht := log_weighted_prime_tsum_le merge sup hR exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have exh_100 : 0 ≤ (R : ℝ) * Real.log (2 * R) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.homogeneous_gradient_estimate _ y z)]
  nlinarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
