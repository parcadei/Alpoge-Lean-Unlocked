import P.PrimeConditionOverNumberFields_M89617

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace bounded_integer_labels_data_nonempty

theorem det_prime_extension_step (N : ℤ) : (PrimeResidues_4.prime_ideal_extension_step N).det = 1 := by
  simp [PrimeResidues_4.prime_ideal_extension_step, Matrix.det_fin_two_of]

theorem extension_matrix_size_le {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) : valued_linear_size (PrimeResidues_4.prime_ideal_extension_step N) ≤ H := by
  unfold valued_linear_size
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [PrimeResidues_4.prime_ideal_extension_step]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem cast_extension_entries_ne {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) :
    Pairwise fun v w => cast_int_matrix F (PrimeResidues_4.prime_ideal_extension_step (N v)) 0 0 * cast_int_matrix F (PrimeResidues_4.prime_ideal_extension_step (N w)) 0 1 ≠
      cast_int_matrix F (PrimeResidues_4.prime_ideal_extension_step (N v)) 0 1 * cast_int_matrix F (PrimeResidues_4.prime_ideal_extension_step (N w)) 0 0 := by
  intro v w hvw h
  simp [PrimeResidues_4.prime_ideal_extension_step, cast_int_matrix] at h
  exact hvw (hN h).symm

end bounded_integer_labels_data_nonempty

open bounded_integer_labels_data_nonempty in
theorem number_field_matrix_result : bounded_integer_labels_data_nonempty := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => cast_int_matrix A.F (PrimeResidues_4.prime_ideal_extension_step (N v))
                  det := fun v => by rw [← Int.cast_det, det_prime_extension_step, Int.cast_one]; exact one_ne_zero
                  exists_uniform_weight_relation := cast_extension_entries_ne hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  exists_factorial_unit_threshold_of_std := fun v => PrimeResidues_4.prime_ideal_extension_step (N v)
                  cast := fun _ => rfl
                  one := fun v => det_prime_extension_step (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => extension_matrix_size_le (hle v) hH }
           exists_factorial_unit_threshold_of_std := fun _ => rfl
           scaled_pair_sum := fun _ => rfl
           range := fun _ => rfl
           bounded_weight_decomposition := rfl
           inj := hN
           le := hle }⟩

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
