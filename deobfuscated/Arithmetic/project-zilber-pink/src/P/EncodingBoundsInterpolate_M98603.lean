module
public import P.BaseChangeCompatibility_M95510
public import P.NumberFieldCoordinateConditions_M90321
public import P.EvalSumElimEqAlgebraMapMul_M19241
import P.ExistsDerivationOverAlgebraicExtension_M42796
import P.BoundedMultiplierOfCellBounds_M46026
import P.PrimeConeSummability_M03058
import P.DistLeOfRareResidueError_M62434
import P.EvalWeightedHomogeneousScale_M55214
import P.UniformizationOfEncodingBounds_M73993
import P.AuxiliaryParameterClampFormula_M93623
import P.AuxiliaryParameterLeQuarter_M10284

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.invariant_set_valuation_extension_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AdelicVolume_4

theorem encoding_bounds_interpolate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : w.EncodingSizeBounds ω S n (fun _ : Unit => q₀))
    (h₁ : w.EncodingSizeBounds ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    w.EncodingSizeBounds ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁))
    (by positivity)) (h₁ α).1, fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem encoding_size_bounds_of_le (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n)
    (hq : w.EncodingSizeBounds ω S n (fun _ : Unit => q)) : w.EncodingSizeBounds ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨exh_100, hei_109⟩ := hq α
  refine ⟨exh_100, fun P hP => le_trans ?_ (hei_109 P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

end AdelicVolume_4

set_option maxHeartbeats 800000 in
theorem FlatUltrafilterModel.interval_integral_error_bound (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n n' j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (h_loc_24529 : j ≤ n') {lo hi de e : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de)
    (h_loc_15823 : de ≤ 1 / 10) (h_loc_12586 : 20 / de * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) / 4 ≤ S) (he : 0 ≤ e)
    (lie_bracket_eq_zero_of_ne : e ≤ de / (50 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ))) {packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL : ℝ}
    (hH : 0 < packing_polynomial_bound ∧ packing_polynomial_bound ≤ lo ∧ 8 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) * hi ≤ pairing_degree_bound_1) (hU : 0 < h_mem_1071 ∧ h_mem_1071 ≤ lo ∧ h_loc_318 = 2 * hi)
    (hL : 0 < h_loc_24011 ∧ h_loc_24011 < lL ∧ 2 * lo * (1 / h_loc_24011 - 1 / lL) = 1 ∧ 8 * hi ≤ lL)
    (hz : ∀ i, n' ≤ i → ∀ μ, exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ = 0 ∧ exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ = 0 ∧
      exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ = 0)
    {β : L ≃ₐ[ℚ] L} {q₁ q₀ q : ℕ} [NeZero q₁] [NeZero q₀] [NeZero q] (hq₁ : w.EncodingSizeBounds ω S n' (fun _ : Unit => q₁))
    (hq₀ : w.EncodingSizeBounds ω S n' (fun _ : Unit => q₀)) (hq : w.EncodingSizeBounds ω S n (fun _ : Unit => q)) (h_loc_14766 : (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 ≤ q₁)
    (h_loc_15172 : (q : ℝ) * S ^ 20 ≤ q₀) (h_le_6437 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 20 ≤ q₀)
    {B e₀ : ℝ} (hB : 0 ≤ B) (h_lt_646 : (4 + 40 / de) * B + 40 * S ^ 30 ≤ G) (he₀ : 0 ≤ e₀)
    (h_loc_21617 : (4 + 40 / de) * e₀ + 40 / S ≤ 1)
    (h_loc_2273 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) => exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (h_loc_3192 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) => exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (hLr : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) => exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀) :
    w.BaseChangeCompatibility ω S n (fun _ (_ : Unit) => bal_100 j (Set.Ioc lo hi)) β (fun _ : Unit => q)
      ((4 + 40 / de) * B + 40 * S ^ 30) ((4 + 40 / de) * e₀ + 40 / S + Real.sqrt (3 * j * de)) := by
  have h_loc_2220 : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_1119 : (0 : ℝ) < (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlH : packing_polynomial_bound ≤ pairing_degree_bound_1 := by nlinarith [hH.2.1, hH.2.2, hN1]
  have h_le_8002 : h_mem_1071 ≤ h_loc_318 := by linarith [hU.2.1, hU.2.2]
  have prime_weight_term := fun μ => prime_power_residue_family_condition.weighted_lower_bound_le_one hH.1 hlH μ
  have h_loc_10033 := fun μ => prime_power_residue_family_condition.weighted_lower_bound_le_one hU.1 h_le_8002 μ
  have growth_coordinate_locus := fun μ => prime_power_residue_family_condition.weighted_lower_bound_le_one hL.1 hL.2.1.le μ
  have h_loc_13690 := mul_log_prime_le_encoding_size hS1 (FlatUltrafilterModel.EncodingSizeBounds.exists_derivation_over_algebraic_extension w hq₁)
  have h_loc_787 : (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 ≤ S := by
    have : (1 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    nlinarith
  have residue_fiber_transform := auxiliary_family_nonnegative (prime_power_residue_family_condition.measurable_weighted_lower_bound packing_polynomial_bound pairing_degree_bound_1) prime_weight_term he (fun i hi μ => (hz i hi μ).1)
  have sU := auxiliary_family_nonnegative (prime_power_residue_family_condition.measurable_weighted_lower_bound h_mem_1071 h_loc_318) h_loc_10033 he (fun i hi μ => (hz i hi μ).2.1)
  have witt_pullback := auxiliary_family_nonnegative (prime_power_residue_family_condition.measurable_weighted_lower_bound h_loc_24011 lL) growth_coordinate_locus he (fun i hi μ => (hz i hi μ).2.2)
  have h_loc_11981 : prime_family_estimate ω S n' (fun _ (_ : Unit) => exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3)) :=
    family_bound_of_uniform_bound residue_fiber_transform (fun i μ => (auxiliary_parameter_le_quarter_1 prime_weight_term he _ i μ).trans h_loc_787) hS1 h_loc_13690
  have hceil : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have h_loc_23566 : (1 : ℝ) ≤ (⌈S⌉₊ : ℝ) := hS1.trans hceil
  have h_loc_6700 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have h_loc_14375 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have h_mem_621 : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 20 := pow_le_pow_left₀ hS0.le hceil 20
  have h_loc_6713 : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 ≤ q₁ := by
    push_cast
    calc (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * S ^ 20 ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * (⌈S⌉₊ : ℝ) ^ 20 := by gcongr
      _ = (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 := by ring
      _ ≤ q₁ := h_loc_14766
  have h_loc_4835 : (q₀ : ℝ) * S ^ 20 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by push_cast; gcongr
  have h_lt_526 : 0 < q₀ * ⌈S⌉₊ ^ 20 := by
    have : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr hS0
    exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q₀)) (pow_pos this 20)
  haveI : NeZero (q₀ * ⌈S⌉₊ ^ 20) := ⟨h_lt_526.ne'⟩
  have h_loc_6496 : w.EncodingSizeBounds ω S n' (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) := by
    refine AdelicVolume_4.encoding_bounds_interpolate w hq₀ hq₁ ?_ ?_ h_lt_526
    · exact_mod_cast (le_mul_of_one_le_right h_loc_14375.le h_loc_6700).trans h_loc_4835
    · have := (le_mul_of_one_le_right (by positivity) h_loc_6700).trans h_loc_6713
      exact_mod_cast this
  have hB1 : B ≤ G := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [pow_pos hS0 30]
  have he1 : e₀ ≤ 1 := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [div_pos (by norm_num : (0:ℝ) < 40) hS0]
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have h_loc_4901 : ((RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ) ≤ S := by
    rw [Real.coe_toNNReal _ (RealMeasure_1.auxiliary_parameter_nonneg _ _ _ _)]
    exact (RealMeasure_1.auxiliary_parameter_le_quarter_1 le_rfl le_rfl _ _).trans h_loc_787
  have h1 := FlatUltrafilterModel.BaseChangeCompatibility.mat_100 hreg h_loc_11981 hσ hq₁ h_loc_6496 (fun _ => h_loc_6713) h_loc_4901 hB1 he1 h_loc_2273
  have h_loc_15315 : (400 : ℝ) ≤ 40 / de := by rw [le_div_iff₀ hde]; linarith
  have h_le_7064 : (((4 * j + 2) ^ 3 : ℕ) : ℝ) ≤ S := by
    have h_le_6587 : (4 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    have h := mul_le_mul_of_nonneg_right h_le_6587 (by positivity : (0 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have h_loc_16552 : (0 : ℝ) < 1 / S := by positivity
  have h_loc_23704 : (0 : ℝ) < S ^ 30 := by positivity
  have h_loc_8425 : nonnegative_function_family_bound n' (fun i μ => exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    family_bound_comp_monotone (a := exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3)) (F := fun x => x - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal) residue_fiber_transform
      (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have kappa6_1 : ∀ i μ, ((exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) ≤
      exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ := fun i μ => by exact_mod_cast tsub_le_self
  have h_loc_20692 : prime_family_estimate ω S n' (fun _ (_ : Unit) i μ => exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    family_bound_of_uniform_bound h_loc_8425 (fun i μ => (kappa6_1 i μ).trans ((auxiliary_parameter_le_quarter_1 prime_weight_term he _ i μ).trans h_loc_787)) hS1 h_loc_13690
  have h_loc_21736 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)
      β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) (B + 2 * S ^ 30) (e₀ + 2 / S) := h1
  have h_le_1164 : 4 * B + 40 / de * B + 40 * S ^ 30 ≤ G := by
    have e1 : (4 + 40 / de) * B = 4 * B + 40 / de * B := by ring
    linarith
  have h_le_3153 : 4 * e₀ + 40 / de * e₀ + 40 / S ≤ 1 := by
    have e1 : (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ := by ring
    linarith
  have h_le_2826 : 0 ≤ 40 / de * B := by positivity
  have h_le_682 : 0 ≤ 40 / de * e₀ := by positivity
  have h_loc_25189 : 40 / S = 40 * (1 / S) := by ring
  have h_le_950 : 2 / S = 2 * (1 / S) := by ring
  have h_loc_14583 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by
    intro _ P hP
    push_cast
    have h := h_le_6437 P hP
    calc 8 * (P : ℝ) ^ n' * S ^ 40 = 8 * (P : ℝ) ^ n' * S ^ 20 * S ^ 20 := by ring
      _ ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 := mul_le_mul h h_mem_621 (by positivity) h_loc_14375.le
  have h_loc_5589 : nonnegative_function_family_bound n' (fun i μ => 4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    family_bound_comp_monotone (a := fun i μ => exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal) (F := fun x => 4 * x) h_loc_8425
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero 4) (measurable_id.const_mul 4)
  have h_loc_6592 : prime_family_estimate ω S n' (fun _ (_ : Unit) i μ => 4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    family_bound_of_uniform_bound h_loc_5589 (fun i μ => by
      have := (kappa6_1 i μ).trans (auxiliary_parameter_le_quarter_1 prime_weight_term he _ i μ)
      push_cast
      linarith) hS1 h_loc_13690
  have h2 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => 4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30)) (4 * (e₀ + 2 / S) + 1 / S) :=
    FlatUltrafilterModel.BaseChangeCompatibility.smul hreg h_loc_20692 (c := 4) (by norm_num; linarith) h_loc_6592 h_loc_6496 (by linarith) (by linarith)
      (by push_cast; linarith) h_loc_21736
  have h_loc_4996 : nonnegative_function_family_bound n' (fun i μ => min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    family_bound_comp_monotone (a := fun i μ => 4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) (F := fun x => min x 1) h_loc_5589
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have h_loc_2161 : prime_family_estimate ω S n' (fun _ (_ : Unit) i μ => min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    family_bound_of_uniform_bound h_loc_4996 (fun i μ => by
      have h : ((min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_loc_13690
  have h3 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30) + 2 * S ^ 30) (4 * (e₀ + 2 / S) + 1 / S + 2 / S) :=
    FlatUltrafilterModel.BaseChangeCompatibility.bounded_multiplier_of_cell_bounds hreg h_loc_6592 hσ h_loc_6496 h_loc_14583 (θ := 1) (by norm_num; linarith) (by linarith) (by linarith) h2
  have hρ : ((((20 / de).toNNReal : ℝ≥0)) : ℝ) = 20 / de := Real.coe_toNNReal _ (by positivity)
  have h_mem_1920 : 20 / de ≤ S := by
    have h_le_3777 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by
      have : (4 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by
        have : 4 ≤ (4 * j + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ 4 * j + 2) 3)
        exact_mod_cast this
      linarith
    have h := mul_le_mul_of_nonneg_left h_le_3777 (by positivity : (0 : ℝ) ≤ 20 / de)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have h_loc_13501 : 20 / de * e₀ = 40 / de * e₀ / 2 := by ring
  have h_loc_19621 : 20 / de * B = 40 / de * B / 2 := by ring
  have h_loc_4657 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ (q₁ : ℝ) := by
    intro u P hP
    have h := h_loc_14583 u P hP
    have h' : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 :=
      le_mul_of_one_le_right (by positivity) h_loc_6700
    linarith
  have h_loc_18021 : prime_family_estimate ω S n' (fun _ (_ : Unit) => exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3)) :=
    family_bound_of_uniform_bound sU (fun i μ => (auxiliary_parameter_le_quarter_1 h_loc_10033 he _ i μ).trans h_loc_787) hS1 h_loc_13690
  have h_loc_1746 : nonnegative_function_family_bound n' (fun i μ => (20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) :=
    family_bound_comp_monotone (a := exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) sU
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have h_loc_10049 : prime_family_estimate ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) :=
    family_bound_of_uniform_bound h_loc_1746 (fun i μ => by
      push_cast
      rw [hρ]
      have h := auxiliary_parameter_le_quarter_1 h_loc_10033 he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := h_loc_12586) hS1 h_loc_13690
  have h_loc_13516 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    FlatUltrafilterModel.BaseChangeCompatibility.smul hreg h_loc_18021 (c := (20 / de).toNNReal) (by rw [hρ]; exact h_mem_1920) h_loc_10049 hq₁ hB1 he1 (by rw [hρ]; linarith) h_loc_3192
  have h_loc_10064 : nonnegative_function_family_bound n' (fun i μ => min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1) :=
    family_bound_comp_monotone (a := fun i μ => (20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) h_loc_1746
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have h_loc_7354 : prime_family_estimate ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1) :=
    family_bound_of_uniform_bound h_loc_10064 (fun i μ => by
      have h : ((min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_loc_13690
  have h_loc_1829 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    FlatUltrafilterModel.BaseChangeCompatibility.bounded_multiplier_of_cell_bounds hreg h_loc_10049 hσ hq₁ h_loc_4657 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) h_loc_13516
  have h_loc_25030 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    FlatUltrafilterModel.BaseChangeCompatibility.exi_100 hreg h_loc_7354 hσ hq₁ h_loc_6496 (fun _ => h_loc_6713) (by rw [hρ]; linarith) (by rw [hρ]; linarith) h_loc_1829
  have h_loc_16399 : prime_family_estimate ω S n' (fun _ (_ : Unit) => exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3)) :=
    family_bound_of_uniform_bound witt_pullback (fun i μ => (auxiliary_parameter_le_quarter_1 growth_coordinate_locus he _ i μ).trans h_loc_787) hS1 h_loc_13690
  have h_loc_7988 : nonnegative_function_family_bound n' (fun i μ => (20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) :=
    family_bound_comp_monotone (a := exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) witt_pullback
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have h_loc_21253 : prime_family_estimate ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) :=
    family_bound_of_uniform_bound h_loc_7988 (fun i μ => by
      push_cast
      rw [hρ]
      have h := auxiliary_parameter_le_quarter_1 growth_coordinate_locus he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := h_loc_12586) hS1 h_loc_13690
  have exponential_coordinates : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    FlatUltrafilterModel.BaseChangeCompatibility.smul hreg h_loc_16399 (c := (20 / de).toNNReal) (by rw [hρ]; exact h_mem_1920) h_loc_21253 hq₁ hB1 he1 (by rw [hρ]; linarith) hLr
  have h_loc_19574 : nonnegative_function_family_bound n' (fun i μ => min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    family_bound_comp_monotone (a := fun i μ => (20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) h_loc_7988
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have h_loc_13282 : prime_family_estimate ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    family_bound_of_uniform_bound h_loc_19574 (fun i μ => by
      have h : ((min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 h_loc_13690
  have trace_nondegenerate : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    FlatUltrafilterModel.BaseChangeCompatibility.bounded_multiplier_of_cell_bounds hreg h_loc_21253 hσ hq₁ h_loc_4657 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) exponential_coordinates
  have matrix_polynomial_data_1 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    FlatUltrafilterModel.BaseChangeCompatibility.exi_100 hreg h_loc_13282 hσ hq₁ h_loc_6496 (fun _ => h_loc_6713) (by rw [hρ]; linarith) (by rw [hρ]; linarith) trace_nondegenerate
  have h_loc_6287 : ∀ i μ, ((min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have h_loc_5374 : ∀ i μ, ((min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have h_loc_13899 : ∀ i μ, ((min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have h_loc_2854 : nonnegative_function_family_bound n' (fun i μ => min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1) := nonnegative_family_bound_add_3 h_loc_4996 h_loc_10064
  have h_loc_17240 : prime_family_estimate ω S n' (fun _ (_ : Unit) i μ => min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1) :=
    family_bound_of_uniform_bound h_loc_2854 (fun i μ => by rw [NNReal.coe_add]; linarith [h_loc_6287 i μ, h_loc_5374 i μ]) hS1 h_loc_13690
  have h_le_936 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    FlatUltrafilterModel.BaseChangeCompatibility.add hreg h_loc_2161 h_loc_7354 h_loc_17240 h_loc_6496 (by linarith) (by rw [hρ]; linarith) (by linarith)
      (by rw [hρ]; linarith) h3 h_loc_25030
  have h_loc_17524 : nonnegative_function_family_bound n' (fun i μ => min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1) := nonnegative_family_bound_add_3 h_loc_2854 h_loc_19574
  have h_loc_6238 : prime_family_estimate ω S n' (fun _ (_ : Unit) i μ => min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    family_bound_of_uniform_bound h_loc_17524 (fun i μ => by rw [NNReal.coe_add, NNReal.coe_add]; linarith [h_loc_6287 i μ, h_loc_5374 i μ, h_loc_13899 i μ])
      hS1 h_loc_13690
  have h_loc_1627 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    FlatUltrafilterModel.BaseChangeCompatibility.add hreg h_loc_17240 h_loc_13282 h_loc_6238 h_loc_6496 (by rw [hρ]; linarith) (by rw [hρ]; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) h_le_936 matrix_polynomial_data_1
  have h_loc_11894 : w.BaseChangeCompatibility ω S n' (fun _ (_ : Unit) i μ => min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) β (fun _ : Unit => q₀) _ _ :=
    FlatUltrafilterModel.BaseChangeCompatibility.mat_100 hreg h_loc_6238 hσ h_loc_6496 hq₀ (fun _ => h_loc_4835) (θ := 2) (by norm_num; linarith)
      (by rw [hρ]; linarith) (by rw [hρ]; linarith) h_loc_1627
  have hr : ∀ (γ : ℝ → ℝ) (i : ℕ) (μ : ℝ), ((exists_uniform_auxiliary_parameters γ e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) = RealMeasure_1.exists_uniform_auxiliary_parameters (γ μ) e ((4 * j + 2) ^ 3) i :=
    fun γ i μ => Real.coe_toNNReal _ (RealMeasure_1.auxiliary_parameter_nonneg _ _ _ _)
  have hw : (((RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) = RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j := Real.coe_toNNReal _ (RealMeasure_1.auxiliary_parameter_nonneg _ _ _ _)
  have hb_eq : ∀ i μ, (((min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) = prime_power_residue_family_condition.integral_scale_term j de e packing_polynomial_bound pairing_degree_bound_1 h_mem_1071 h_loc_318 h_loc_24011 lL i μ := by
    intro i μ
    rw [prime_power_residue_family_condition.auxiliary_parameter_clamp_formula j hde he]
    simp only [NNReal.coe_sub_def, NNReal.coe_add, NNReal.coe_min, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat,
      hρ, hr, hw]
  obtain ⟨hp1, -, -, h_mem_1249⟩ := prime_power_residue_family_condition.interval_scale_estimate j hlo hlh hde h_loc_15823 he lie_bracket_eq_zero_of_ne hH hU hL
  have hbz : ∀ i μ, ¬ (i < j ∧ μ ∈ Set.Ioo lo hi) → (min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) = 0 := by
    intro i μ h
    have h1 := (hp1 i μ).2
    rw [← hb_eq] at h1
    simp only [prime_power_residue_family_condition.eval_sum_elim_eq_algebra_map_mul, if_neg h] at h1
    exact NNReal.coe_eq_zero.mp (le_antisymm h1 (NNReal.coe_nonneg _))
  have map_polynomial_family_comp : ∀ i μ, (((min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by
    rw [hb_eq]
    have h := (hp1 i μ).2
    simp only [prime_power_residue_family_condition.eval_sum_elim_eq_algebra_map_mul] at h
    split_ifs at h <;> linarith
  have exists_subst_hom_preserving_constant := family_bound_comp_monotone (a := fun i μ => min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1) (F := fun x => x - 2) h_loc_17524
    (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have h_loc_11982 : nonnegative_function_family_bound j (fun i μ => (min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) := by
    obtain ⟨hm, noe_100, hd, -⟩ := exists_subst_hom_preserving_constant
    exact ⟨hm, noe_100, hd, fun i hi => funext fun μ => hbz i μ (fun h => absurd h.1 (by omega))⟩
  have h_loc_1105 : ∀ P ∈ ω.S, (j : ℝ) * Real.log P ≤ S := fun P hP =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_24529) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
      (h_loc_13690 P hP)
  have iterated_ratio_analytic_criterion : prime_family_estimate ω S n' (fun _ (_ : Unit) i μ => (min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    family_bound_of_uniform_bound exists_subst_hom_preserving_constant (fun i μ => (map_polynomial_family_comp i μ).trans hS1) hS1 h_loc_13690
  have h_loc_10412 : prime_family_estimate ω S j (fun _ (_ : Unit) i μ => (min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    family_bound_of_uniform_bound h_loc_11982 (fun i μ => (map_polynomial_family_comp i μ).trans hS1) hS1 h_loc_1105
  have hei_109 : w.BaseChangeCompatibility ω S j (fun _ (_ : Unit) i μ => (min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q₀) _ _ := fun X hX =>
    FlatUltrafilterModel.prime_weight_estimate_1.eventually_plane_integral_estimate hreg h_loc_24529 (uniformization_of_encoding_bounds w (β := β) hS1 hreg.2.1 iterated_ratio_analytic_criterion hq₀ hX) h_loc_10412 (h_loc_11894 X hX)
  have h_loc_20222 : w.BaseChangeCompatibility ω S j (fun _ (_ : Unit) i μ => (min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q) _ _ :=
    FlatUltrafilterModel.BaseChangeCompatibility.exi_100 hreg h_loc_10412 hσ (AdelicVolume_4.encoding_size_bounds_of_le w h_loc_24529 hq₀) (AdelicVolume_4.encoding_size_bounds_of_le w hjn hq) (fun _ => h_loc_15172) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) hei_109
  have h_loc_16059 : nonnegative_function_family_bound j (bal_100 j (Set.Ioc lo hi)) := interval_family_nonnegative j lo hi
  have h_loc_15293 : ∀ i μ, ((bal_100 j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro i μ
    unfold bal_100
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  have h_loc_16696 : prime_family_estimate ω S j (fun _ (_ : Unit) => bal_100 j (Set.Ioc lo hi)) :=
    family_bound_of_uniform_bound h_loc_16059 (fun i μ => (h_loc_15293 i μ).trans hS1) hS1 h_loc_1105
  have h_loc_12723 : ∀ P ∈ ω.S, ∑ _α : Unit, Cone.subspace_comparison (P : ℕ) j (fun i μ => (min (4 * (exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction packing_polynomial_bound pairing_degree_bound_1) e ((4 * j + 2) ^ 3) i μ - (RealMeasure_1.exists_uniform_auxiliary_parameters 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_mem_1071 h_loc_318) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) (bal_100 j (Set.Ioc lo hi)) ≤
      Real.sqrt (3 * j * de) ^ 2 := by
    intro P _
    rw [Real.sq_sqrt (by positivity), Fintype.sum_unique]
    refine (bounded_measurable_profile_estimate (P : ℕ) j hlo (hi := hi) (C := 1) (fun i => h_loc_11982.1 i) (fun i => h_loc_16059.1 i)
      (fun i μ => ⟨map_polynomial_family_comp i μ, h_loc_15293 i μ⟩) (fun i μ h => ?_)).trans (le_trans (le_of_eq ?_) h_mem_1249)
    · rcases h with h | h
      · by_contra hμ
        exact h (hbz i μ (fun h' => hμ (Set.Ioo_subset_Icc_self h'.2)))
      · by_contra hμ
        apply h
        unfold bal_100
        split_ifs
        · have : μ ∉ Set.Ioc lo hi := fun h' => hμ (Set.Ioc_subset_Icc_self h')
          simp [Set.indicator_apply, this]
        · rfl
    · refine Finset.sum_congr rfl fun i hi' => ?_
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(Set.countable_singleton hi).ae_notMem volume] with μ hμ _
      have hμ' : μ ≠ hi := hμ
      have hij : i < j := Finset.mem_range.mp hi'
      have h_loc_11788 : ((bal_100 j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) = prime_power_residue_family_condition.eval_sum_elim_eq_algebra_map_mul j lo hi i μ := by
        unfold bal_100 prime_power_residue_family_condition.eval_sum_elim_eq_algebra_map_mul
        rw [if_pos hij]
        by_cases h : μ ∈ Set.Ioo lo hi
        · simp [Set.indicator_apply, Set.Ioo_subset_Ioc_self h, hij, h]
        · have : μ ∉ Set.Ioc lo hi := fun h2 => h ⟨h2.1, lt_of_le_of_ne h2.2 hμ'⟩
          simp [Set.indicator_apply, this, h]
      simp only [hb_eq, h_loc_11788]
  intro X hX
  have h_loc_102 := FlatUltrafilterModel.prime_weight_estimate_1.subspace_comparison_sum_bound h_loc_10412 h_loc_16696 (Real.sqrt_nonneg _) h_loc_12723 (h_loc_20222 X hX)
  have hlo_156 := FlatUltrafilterModel.prime_weight_estimate_1.scale_data_of_finite_set hjn h_loc_16696 h_loc_102
  refine FlatUltrafilterModel.prime_weight_estimate_1.mono hlo_156 ?_ ?_
  · rw [hρ]
    linarith [show (4 + 40 / de) * B = 4 * B + 40 / de * B by ring]
  · rw [hρ]
    linarith [show (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ by ring]

end com_125.Field.Quantitative_1
