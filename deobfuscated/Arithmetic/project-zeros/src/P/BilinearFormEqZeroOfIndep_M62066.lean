module

public import P.SquareCornerBounds_M08298
public import P.SqLeSumNormPowSq_M04517
public import P.FinsetSumCharacterCongr_M50030

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}

theorem bilinear_form_eq_zero_of_indep_1 (h : Indep Z Z') {x u : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x) (hu : bou_100 Z' u) :
    matrix_family_bilinear_form x u = 0 := by
  have := PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h hN hx ((box_cone_and_is_closed_of_bounded_parameters Z').1.zero) hu
  rwa [box_zero_eq_top, bilinear_form_zero_left] at this

theorem bounded_sum_assoc (h : Indep Z Z') {x y z : W.M.F} (hN : mem_polar_cone_1 x) (hx : bou_100 Z x) (hy : bou_100 Z' y)
    (hz : bou_100 Z' z) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxz := bilinear_form_eq_zero_of_indep_1 h hN hx hz
  have hxy := bilinear_form_eq_zero_of_indep_1 h hN hx hy
  have h_loc_13204 := bilinear_form_eq_zero_of_indep_1 h hN hx ((box_cone_and_is_closed_of_bounded_parameters Z').1.box _ hz _ hy)
  have hzxy : matrix_family_bilinear_form z (x ⊞₂ y) = matrix_family_bilinear_form z y := by
    rw [matrix_family_pairing_comm, PrimeIndexedMeasures.bilinear_add_eq_right_of_indep h hN hx hy hz, matrix_family_pairing_comm]
  rw [binary_sum_comm (x ⊞₂ y) z, Top.add_left_comm_of_bilinear (by rw [hzxy, matrix_family_pairing_comm z x, hxz, zero_add])
    (by rw [h_loc_13204, hxz, hxy, add_zero]), binary_sum_comm z y]

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_6
