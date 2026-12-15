module

public import P.SiegelProjectionBound_M30320
public import P.EventFunctionalMono_M01722
public import P.BinarySumComm_M19347
public import P.FinsetSumCharacterCongr_M81169
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.FiniteMeasureAverage

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100

variable (A : DenseRationalPlaceSystem) {Γ Δ : Type}

theorem bilinear_form_shift_bound {U : characteristic_locus → Γ} {V : characteristic_locus → Δ} (hUV : Indep U V) (f : A.M.F) :
    dist ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction U) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction V) (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V)) ^ 2 ≤
      2 * matrix_family_bilinear_form (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction U) (witt_lift_matrix_condition A.toNormalizedMeasureAction V) - 2 * matrix_family_bilinear_form f (witt_lift_matrix_condition A.toNormalizedMeasureAction V) := by
  have hU : Loc U := hUV.1
  have hV : Loc V := hUV.2.1
  have h_loc_21559 : Loc (exi_114 U V) := ResidueSums.loc_map_two hU hV Prod.mk
  obtain ⟨hP, hP0⟩ := independent_sum_and_orthogonality (W := A.toNormalizedMeasureAction) hUV
  have h_mem_1963 : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V)) ^ 2 = H U + H V := by
    rw [hP, norm_add_sq_1, local_value_sq_eq hU, local_value_sq_eq hV, hP0]; ring
  have h_loc_16544 : matrix_family_bilinear_form (witt_lift_matrix_condition A.toNormalizedMeasureAction U) (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V)) = H U := by
    rw [matrix_family_pairing_comm]; exact pairing_eq_entropy_of_observable h_loc_21559 (observable_relation_prime_power_zero_one _ _)
  have h_loc_4065 : matrix_family_bilinear_form (witt_lift_matrix_condition A.toNormalizedMeasureAction V) (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V)) = H V := by
    rw [matrix_family_pairing_comm]; exact pairing_eq_entropy_of_observable h_loc_21559 (coordinate_pair_relation _ _)
  have e1 := dist_sq_eq_symm_integral ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction U) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction V)
    (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V))
  have e2 := norm_add_sq_1 (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction U) (witt_lift_matrix_condition A.toNormalizedMeasureAction V)
  have spe_100 := norm_add_sq_1 f (witt_lift_matrix_condition A.toNormalizedMeasureAction U)
  have finite_prime_condition_of_max_valuation_diff := norm_add_sq_1 f (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V))
  have eval_zero_combination_eq_sq := local_value_sq_eq (W := A.toNormalizedMeasureAction) hU
  have h_loc_14860 := local_value_sq_eq (W := A.toNormalizedMeasureAction) hV
  have ist_101 := pairing_box_add_of_opposite (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V)) (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction U) (witt_lift_matrix_condition A.toNormalizedMeasureAction V)
  have ite_101 := pairing_box_add_of_opposite (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V)) f (witt_lift_matrix_condition A.toNormalizedMeasureAction U)
  have ite_102 := pairing_box_add_of_opposite (witt_lift_matrix_condition A.toNormalizedMeasureAction U) f (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V))
  have fou_104 := pairing_box_add_of_opposite (witt_lift_matrix_condition A.toNormalizedMeasureAction V) f (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V))
  have iterate_five_apply := Ari_102.MetricCone.ContinuousWeights.pairing_add_self f (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V))
  have c1 := matrix_family_pairing_comm ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction U) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction V) (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V))
  have c2 := matrix_family_pairing_comm (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V)) f
  have curve_point_vanishing_of_fiber_hypotheses := matrix_family_pairing_comm (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V)) (witt_lift_matrix_condition A.toNormalizedMeasureAction U)
  have integer_ring_criterion_of_saturation := matrix_family_pairing_comm (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V)) (witt_lift_matrix_condition A.toNormalizedMeasureAction V)
  have curve_point_bound_of_auxiliary_bounds := matrix_family_pairing_comm (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction U) (witt_lift_matrix_condition A.toNormalizedMeasureAction V)
  have valuation_extension_of_approximation := matrix_family_pairing_comm f (witt_lift_matrix_condition A.toNormalizedMeasureAction U)
  have polynomial_reduction_of_finite_count := matrix_family_pairing_comm f (witt_lift_matrix_condition A.toNormalizedMeasureAction V)
  have polynomial_criterion_of_valuation_bounds := matrix_family_pairing_comm f (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 U V))
  nlinarith

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.FiniteMeasureAverage
