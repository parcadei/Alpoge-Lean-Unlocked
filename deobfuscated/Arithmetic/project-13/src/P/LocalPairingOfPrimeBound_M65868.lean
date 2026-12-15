import P.MaskedLocalMass_M00037
import P.LocalImageBot_M47155

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace local_pairing_eq_sum
variable {A : MaskedCoefficientBounds}

theorem filtration_index_eq (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : scale_radius_condition_1 y 1 R) (hz : scale_radius_condition_1 z 1 R) (i : ℤ) :
    (PrimePlace.indexed_subobject_measure R (fun j => y.step ((j : ℝ) * 1)) (fun j => z.step ((j : ℝ) * 1)) i).index ℓ =
      masked_local_mass A ℓ y z R i := by
  have h := hy.sum_step_eq_finset_sup one_pos hz i
  simp only [div_one, Nat.floor_natCast, mul_one] at h
  simp only [mul_one]
  rw [PrimePlace.threshold_vanishing_and_translation.index, PrimePlace.number_field_prime_bound_1.indexed_measure_fst, PrimePlace.number_field_prime_bound_1.intersection_average_sup_bound, masked_local_mass, h, arithmetic_coordinate_condition.conv]

end local_pairing_eq_sum

theorem local_pairing_of_prime_bound (relation_term_weight : PrimePlace.number_field_prime_bound_1) : local_pairing_eq_sum := by
  intro A ℓ y z R hy hz
  have hy' : scale_radius_condition_1 y 1 R := scale_radius_one_iff.2 hy
  have hz' : scale_radius_condition_1 z 1 R := scale_radius_one_iff.2 hz
  rw [relation_term_weight A ℓ one_pos hy' hz', one_mul]
  simp only [div_one, Nat.floor_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [local_pairing_eq_sum.filtration_index_eq ℓ hy' hz' i]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.Box
