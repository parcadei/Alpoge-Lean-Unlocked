import P.MaskedLocalMass_M59388

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace local_binary_sum_bound

theorem scale_radius_condition_map_residue (A : MaskedCoefficientBounds) (P : A.IntegralFieldRealization) {y : A.M.F} {δ R : ℝ} (hy : scale_radius_condition_1 y δ R) : scale_radius_condition_1 (A.map_105 P y) δ R :=
  hy.ultraproduct_order_hom_transfer _ _ _

theorem residue_pair_sum_eq_twice_sum (A : MaskedCoefficientBounds) (P : A.IntegralFieldRealization) {y z : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) :
    ∫ p, |p.1 - p.2| ∂Mri_100.theta_add_two_smul (A.map_105 P (y ⊞₂ z)) (A.map_105 P y ⊞₂ A.map_105 P z) =
      2 * ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R),
        Con_101.rel ((A.map_105 P (y ⊞₂ z)).step (i : ℝ)) ((A.map_105 P y ⊞₂ A.map_105 P z).step (i : ℝ)) := by
  have my : scale_radius_condition_1 y 1 R := scale_radius_one_iff.2 hy
  have prime_ideal_matrix_lift : scale_radius_condition_1 z 1 R := scale_radius_one_iff.2 hz
  have hw := scale_radius_condition_map_residue A P (my.box one_pos prime_ideal_matrix_lift)
  have hw' := (scale_radius_condition_map_residue A P my).box one_pos (scale_radius_condition_map_residue A P prime_ideal_matrix_lift)
  have two : ((2 * R : ℕ) : ℝ) * 1 = (R : ℝ) + R := by push_cast; ring
  rw [Mri_100.integral_abs_sub_eq_twice_rel (by simp only [MaskedCoefficientBounds.residue_map_preserves_invariants, Mri_100.filtration_sum_projection]),
    integral_step_eq_sum one_pos (r := 2 * R) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => Con_101.ree_100 (by rw [hw'.exists_computable_growth_exponent.low a (two ▸ ha)]; exact le_top))
      (fun a ha => Con_101.ree_100 (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le)), one_mul]
  push_cast
  simp only [mul_one]

end local_binary_sum_bound

open local_binary_sum_bound in
theorem binary_sum_of_local_step (step : local_step_measure_bound) (eq : local_pairing_eq_sum) : local_binary_sum_bound := by
  intro A y z R P s exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have bound := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R)) => step A y z R P s i exists_map_of_commuting_action finite_of_separating_valuations hy hz
  rw [← Finset.mul_sum] at bound
  simp only [residue_pair_sum_eq_twice_sum A _ hy hz]
  rw [← Finset.mul_sum, Finset.sum_comm, eq A P y z R hy hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound zero_le_two

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
