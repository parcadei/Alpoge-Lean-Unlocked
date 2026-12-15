import P.NumberFieldPrimeBound_M99255
import P.MaskedCoefficientBot_M33855

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace prime_norm_bound

theorem abs_prime_log_ratio_bound (ℓ galois_coordinate_eq : Nat.Primes) :
    |(if galois_coordinate_eq = ℓ then (-1 : ℝ) else 0)| ≤ (Real.log ℓ)⁻¹ * Real.log galois_coordinate_eq := by
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  split_ifs with e
  · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
  · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))

end prime_norm_bound

theorem prime_norm_bound_of_sup (merge : number_field_prime_arithmetic_condition) (sup : ArithmeticPrimeBounds.local_mass_supermodular_up_to_discrepancy) : prime_norm_bound := by
  classical
  intro A y z δ R hδ exists_map_of_commuting_action finite_of_separating_valuations hy hz ℓ n hn
  have hy' := (hy.scale_radius_mono (le_max_left R δ)).scale_radius_floor hδ
  have hz' := (hz.scale_radius_mono (le_max_left R δ)).scale_radius_floor hδ
  have h := merge A hδ (le_max_right R δ) exists_map_of_commuting_action finite_of_separating_valuations (hy.scale_radius_mono (le_max_left R δ))
    (hz.scale_radius_mono (le_max_left R δ)) (fun S => A.B.local_subspace_mass ℓ S n) (LocalVolume_2.masked_coefficient_bot A ℓ n)
    (fun galois_coordinate_eq => if galois_coordinate_eq = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (prime_norm_bound.abs_prime_log_ratio_bound ℓ) 0 le_rfl
    fun S S' hS hS' => by
      simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq]
      linarith [sup A ℓ S S' n hS hS']
  simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq, mul_zero, sub_zero] at h
  have top := LocalVolume_2.top_coeff_eq_zero_of_density_eq_zero A ℓ hn
  rw [LocalVolume_2.eq_step_integral_of_vanishing A ℓ exists_map_of_commuting_action.1 hn, LocalVolume_2.eq_step_integral_of_vanishing A ℓ finite_of_separating_valuations.1 hn,
    LocalVolume_2.eq_step_integral_of_vanishing A ℓ (exists_map_of_commuting_action.box finite_of_separating_valuations).1 hn,
    hy'.integral_step_eq_sum_1 hδ (fun S => A.B.local_subspace_mass ℓ S n) (LocalVolume_2.masked_coefficient_bot A ℓ n) top le_rfl,
    hz'.integral_step_eq_sum_1 hδ (fun S => A.B.local_subspace_mass ℓ S n) (LocalVolume_2.masked_coefficient_bot A ℓ n) top le_rfl,
    (hy'.box hδ hz').integral_step_eq_sum_1 hδ (fun S => A.B.local_subspace_mass ℓ S n) (LocalVolume_2.masked_coefficient_bot A ℓ n) top
      (r := 2 * ⌊max R δ / δ⌋₊) (by push_cast; linarith)]
  rw [Finset.sum_add_distrib, mul_add] at h
  push_cast
  linarith

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimePlace
