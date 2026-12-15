import P.NumberFieldPrimeBound_M99255

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

theorem prime_log_bound_of_norm_bound (box : measure_bound_condition) (dirichlet_condition_of_matrix_continuity : PrimePlace.prime_norm_bound) : arithmetic_prime_condition_2 := by
  intro A q n y z R hn hR exists_map_of_commuting_action finite_of_separating_valuations hy hz
  have exh_100 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hy' : scale_radius_condition_1 y 1 R := scale_radius_one_iff.2 hy
  have hz' : scale_radius_condition_1 z 1 R := scale_radius_one_iff.2 hz
  have col := mul_le_mul_of_nonneg_left (dirichlet_condition_of_matrix_continuity A one_pos exists_map_of_commuting_action finite_of_separating_valuations hy' hz' q n hn) exh_100
  have part := (box A y z R hR exists_map_of_commuting_action finite_of_separating_valuations hy hz).1.2 {q}
  rw [Finset.sum_singleton] at part
  simp only [mul_add, mul_sub] at col
  simp only [MaskedCoefficientBounds.prime_local_weight_1]
  nlinarith [part, col]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
