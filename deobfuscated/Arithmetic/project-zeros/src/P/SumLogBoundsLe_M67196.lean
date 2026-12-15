module
public import P.MapPolynomialFamilyComp_M57794
public import P.SubmoduleMapSmul_M11413
public import P.EvalSumElimEqAlgebraMapMul_M21259
public import P.MemReindexIff_M52419
public import P.DropUnimodularTupleSubspace_M13152
public import P.TupleSubspaceGenerated_M54655
public import P.FiberInvariantAtInfinity_M92136
public import P.StepValuationComparison_M28129
public import P.LocalizedIndicatorWeightSubEq_M07097

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open Ari_102 com_125 com_125.Field MetricCone

namespace LocalPlaceEstimates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) {k : ℕ}

theorem mem_unimodular_tuple_subspace (E : h.IntegralUnimodularLifts k) (R : ℕ) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) R) :
    recursive_weight_bound h E E.z R = ArithmeticMeasures.unimodular_tuple_subspace E (fun _ => 1) (R : ℤ) (antilinear_part_eq k R) := by
  rw [recursive_filtration_eq_iinf h E E.z R hz]
  simp only [ArithmeticMeasures.unimodular_tuple_subspace, ArithmeticMeasures.unimodular_coordinate_submodule, unimodular_lift_subspace, Nat.cast_one, mul_one]

theorem generated_sublattice_lift (E : h.IntegralUnimodularLifts k) (R : ℕ) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) R) : h.W.GeneratedSublattice (lift_subspace_1 h E E.z R) := by
  have hw : h.W.GeneratedSublattice (recursive_weight_bound h E E.z R) := by
    rw [mem_unimodular_tuple_subspace h E R hz]
    exact ArithmeticMeasures.tuple_subspace_generated E _ _ _
  unfold lift_subspace_1
  exact int_102.GeneratedSublattice.comap _ hw

theorem unimodular_tuple_subspace_value (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (R : ℕ)
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (R * (fun _ : Fin k => 1) v)) {r i : ℕ} (hi : i < r) :
    ArithmeticMeasures.submodule_value_eq_limit h i (ArithmeticMeasures.unimodular_tuple_subspace E (fun _ => 1) (R : ℤ) r) =
      (E.exi_113 (0, 1)).step (((k * R : ℕ) : ℝ) - ((r - 1 - i : ℕ) : ℝ)) := by
  have hte := ArithmeticMeasures.drop_unimodular_tuple_subspace E h₀ (fun _ => 1) (R : ℤ) (e := r) (i := i) hi.le
  have hf := ArithmeticMeasures.GaloisEmbeddings_1.binary_monomial_submodule_map E h₀ (fun _ => 1) R hz (r - 1 - i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hf
  rw [mul_comm R k] at hf
  have hr : r - 1 - i + 1 = r - i := by omega
  rw [hr] at hf
  rw [hf]
  simp only [ArithmeticMeasures.submodule_value_eq_limit, hte, ArithmeticMeasures.matrix_eq_binary_monomial_row_1]

theorem lift_subspace_limit_eq_neg_height (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (R : ℕ) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) R) :
    ∑ i ∈ Finset.range (antilinear_part_eq k R), h.finite_model_statistic (ArithmeticMeasures.submodule_value_eq_limit h i (lift_subspace_1 h E E.z R)) = -h.height_1 (E.exi_113 (0, 1)) := by
  let E' : h.IntegralUnimodularLifts k := { E with R := fun _ => R, int := hz }
  have h₀' : E'.uniform_polynomial_criterion (0, 1) := h₀
  have hlo_133 : E'.exi_113 (0, 1) = E.exi_113 (0, 1) := ArithmeticMeasures.GaloisEmbeddings_1.fiber_invariant_at_infinity E (fun _ => R) hz h₀
  have h_loc_4634 : E'.arithmetic_compatibility_of_three_comparisons = k * R := by simp [E', weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons]
  have h_loc_19600 := AdelicMeasure_6.step_valuation_comparison h E' (p := ((0 : L), (1 : L))) (by simp)
  rw [weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E'.toData_1 h₀', hlo_133, h_loc_4634] at h_loc_19600
  have coordinate_height_bound_one : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (R * (fun _ : Fin k => 1) v) := fun v => by simpa using hz v
  have hgr : ∀ i ∈ Finset.range (antilinear_part_eq k R), h.finite_model_statistic (ArithmeticMeasures.submodule_value_eq_limit h i (lift_subspace_1 h E E.z R)) =
      h.finite_model_statistic ((E.exi_113 (0, 1)).step (((k * R : ℕ) : ℝ) - ((antilinear_part_eq k R - 1 - i : ℕ) : ℝ))) := by
    intro i hi
    rw [lift_subspace_value_eq h E h₀ E.z R i, mem_unimodular_tuple_subspace h E R hz, unimodular_tuple_subspace_value h E h₀ R coordinate_height_bound_one (Finset.mem_range.1 hi)]
  have h_loc_12785 := Finset.sum_range_reflect
    (fun j : ℕ => h.finite_model_statistic ((E.exi_113 (0, 1)).step (((k * R : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) (antilinear_part_eq k R)
  try dsimp only at h_loc_12785
  rw [Finset.sum_congr rfl hgr, h_loc_12785, h_loc_19600, Finset.sum_neg_distrib, neg_neg]
  rw [show antilinear_part_eq k R = 2 * (k * R) by unfold antilinear_part_eq; ring]

theorem sum_log_bounds_le (k R : ℕ) (hR : 1 ≤ R) :
    ((antilinear_part_eq k R : ℕ) : ℝ) * (Nat.clog 2 (antilinear_part_eq k R) : ℝ) * Real.log 2 ≤
      2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [antilinear_part_eq]
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_16046 : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have hlk : 0 ≤ Real.log (2 * k + 1) := Real.log_nonneg (by linarith)
  have h_le_8851 : ((antilinear_part_eq k R : ℕ) : ℝ) = 2 * k * R := by simp [antilinear_part_eq]
  have rea_104 : 1 < antilinear_part_eq k R := by
    unfold antilinear_part_eq
    rw [mul_assoc]
    have := Nat.mul_le_mul hk hR
    omega
  have hc : (Nat.clog 2 (antilinear_part_eq k R) : ℝ) * Real.log 2 ≤ Real.log (2 * (2 * k * R)) := by
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) rea_104
    have ten_101 : 2 ^ Nat.clog 2 (antilinear_part_eq k R) ≤ 2 * antilinear_part_eq k R := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 (antilinear_part_eq k R)) with h0 | h0
      · rw [h0]; omega
      · have he : Nat.clog 2 (antilinear_part_eq k R) = (Nat.clog 2 (antilinear_part_eq k R)).pred + 1 := (Nat.succ_pred_eq_of_pos h0).symm
        rw [he, pow_succ]
        omega
    have h_loc_21464 : (2 : ℝ) ^ Nat.clog 2 (antilinear_part_eq k R) ≤ 2 * (2 * k * R) := by
      rw [← h_le_8851]; exact_mod_cast ten_101
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_loc_21464
  have h_le_4077 : Real.log (2 * (2 * k * R)) ≤ (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) := by
    have hsplit : Real.log (2 * (2 * (k : ℝ) * R)) = Real.log (2 * k) + Real.log (2 * R) := by
      rw [← Real.log_mul (by linarith) (by linarith)]; congr 1; ring
    have h_le_515 : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * k + 1) := Real.log_le_log (by linarith) (by linarith)
    have hq : Real.log (2 * k + 1) ≤ Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ exc_100]
      exact mul_le_mul_of_nonneg_left h_loc_16046 hlk
    have hex : (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) =
        Real.log (2 * R) + Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by ring
    rw [hsplit, hex]
    linarith
  calc ((antilinear_part_eq k R : ℕ) : ℝ) * (Nat.clog 2 (antilinear_part_eq k R) : ℝ) * Real.log 2
      = (2 * k * R) * ((Nat.clog 2 (antilinear_part_eq k R) : ℝ) * Real.log 2) := by rw [h_le_8851]; ring
    _ ≤ (2 * k * R) * ((1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R)) :=
        mul_le_mul_of_nonneg_left (hc.trans h_le_4077) (by positivity)
    _ = 2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by ring

end LocalPlaceEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem lift_statistic_le (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.IntegralUnimodularLifts k), E.H ≤ H → E.uniform_polynomial_criterion (0, 1) → ∀ R : ℕ, 1 ≤ R →
    (∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) R) →
      h.height_1 (E.exi_113 (0, 1)) ≤ -h.finite_model_statistic (lift_subspace_1 h E E.z R) + C * R * Real.log (2 * R) := by
  refine ⟨2 * k * (1 + Real.log (2 * k + 1) / Real.log 2), ?_, fun E _ h₀ R hR hz => ?_⟩
  · have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlk : 0 ≤ Real.log (2 * (k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hq := div_nonneg hlk exc_100.le
    exact mul_nonneg (by linarith) (by linarith)
  · have hsum := LocalPlaceEstimates.lift_subspace_limit_eq_neg_height h E h₀ R hz
    have h_loc_10960 := ArithmeticMeasures.MaskedCoefficients.log_le_sum_statistics (LocalPlaceEstimates.generated_sublattice_lift h E R hz)
    have hm := LocalPlaceEstimates.sum_log_bounds_le k R hR
    rw [hsum] at h_loc_10960
    linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
