import P.MaskedLocalMass_M59388
import P.LocalImageBot_M80107
import P.IndexedMeasurePrimePowerWindow_M75743

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace

namespace summable_log_prime_measure
variable {A : MaskedCoefficientBounds}

theorem filtered_subobject_index_formula (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (hz : weighted_atlas_transform.is_bounded_integral_filtration z R)
    (i : ℤ) : masked_local_mass A ℓ y z R i =
      (indexed_subobject_measure R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (scale_radius_one_iff.2 hy).sum_step_eq_finset_sup one_pos (scale_radius_one_iff.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [masked_local_mass, threshold_vanishing_and_translation.index, number_field_prime_bound_1.indexed_measure_fst, number_field_prime_bound_1.intersection_average_sup_bound, h, arithmetic_coordinate_condition.conv]

end summable_log_prime_measure

open summable_log_prime_measure in
theorem summable_log_measure_of_distribution (good : PrimePlace.subobject_lattice_and_prime_index_laws) : summable_log_prime_measure := by
  intro A y z R i exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have hg := number_field_prime_arithmetic_condition.indexed_measure_prime_power_window good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨exists_map_of_commuting_action.2 _, finite_of_separating_valuations.2 _⟩) i
  simp only [filtered_subobject_index_formula _ hy hz]
  exact ⟨hg.fin.valuation_subring_ne_top, hg.fin.summable_weighted_theta⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box

