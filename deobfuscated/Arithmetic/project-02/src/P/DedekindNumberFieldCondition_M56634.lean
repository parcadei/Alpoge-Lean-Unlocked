import P.ExistsCountableCompatibleExtension_M08416
import P.InfinitePlaceApplyLeHouse_M10255
import P.NumberFieldDegreeConditionHolds_M52525

open scoped BigOperators
noncomputable section
namespace w_arith.Flat
open Ari_102 NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module
open w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition.local_coordinates_polynomial_valuation_bound (house_le_of_forall_norm_le generator_bound_of_house_le)

theorem dedekind_number_field_condition_48 : prime_set_extension_condition := by
  intro h_finite_24 h_loc_14001 F _ _ n hn
  obtain ⟨hL, h_le_8774, h_le_2791, -, -⟩ := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F
  unfold w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_height_constant_1 w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_rank_parameter at h_le_2791
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hD0
  have h_le_6417 : (finrank ℚ F : ℝ) * log_discriminant F = Real.log |(discr F : ℝ)| := by
    unfold log_discriminant; field_simp
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (log_discriminant F) ^ w.mult := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, h_le_6417, Real.exp_log hdisc, hI,
      FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
    simp [Nat.cast_natAbs]
  obtain ⟨h_loc_9929, h_loc_12041, h_loc_6396⟩ := h_loc_14001 F I (fun _ => Real.exp (log_discriminant F)) hI0 (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, h_le_2837, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp h_loc_12041
  have hμ : 0 < degree_exponential_bound F := by linarith
  have prime_bound_le : δ ≠ 0 := by
    rintro rfl
    obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have h := (h_loc_6396 (InfinitePlace.mk σ)).1
    rw [map_zero, map_zero] at h
    have : 0 < degree_exponential_bound F * Real.exp (log_discriminant F) := mul_pos hμ (Real.exp_pos _)
    linarith
  set B : ℝ := 3 * degree_exponential_bound F * Real.exp (log_discriminant F) with h_arg_4920
  have hB1 : 1 ≤ B := by
    have : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp hL
    rw [h_arg_4920]; nlinarith
  have hm : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have hlh : lie_hom_of_commutator (δ ^ n ^ 3) ≤ (n : ℝ) ^ 3 * (Real.log (3 * degree_exponential_bound F) + log_discriminant F) := by
    have h := generator_bound_of_house_le (x := δ ^ n ^ 3) (one_le_pow₀ hB1 : 1 ≤ B ^ n ^ 3)
      (house_le_of_forall_norm_le (x := ((δ ^ n ^ 3 : 𝓞 F) : F)) fun w => ?_)
    · rw [Real.log_pow, h_arg_4920, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
      push_cast at h
      exact h
    · change w (algebraMap (𝓞 F) F (δ ^ n ^ 3)) ≤ B ^ n ^ 3
      rw [map_pow]
      calc w (algebraMap (𝓞 F) F δ ^ n ^ 3) = w (algebraMap (𝓞 F) F δ) ^ n ^ 3 := w.1.map_pow _ _
        _ ≤ B ^ n ^ 3 := pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (h_loc_6396 w).2 _
  refine ⟨δ ^ n ^ 3, pow_ne_zero _ prime_bound_le, fun x => h_finite_24 F n δ x h_le_2837, ?_, ?_⟩
  · unfold number_field_bound_1
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ finrank ℚ F by exact_mod_cast Module.finrank_pos])
    set m : ℝ := (n : ℝ) ^ 3
    have h1 : m * Real.log (3 * degree_exponential_bound F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + log_discriminant F)) :=
      mul_le_mul_of_nonneg_left h_le_2791 (by linarith)
    have h2 : 2 * (1 + Real.log (finrank ℚ F) + log_discriminant F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + log_discriminant F)) :=
      le_mul_of_one_le_left (by linarith) hm
    have h3 : 0 ≤ m * Real.log (finrank ℚ F) := mul_nonneg (by linarith) hl
    have h4 : 0 ≤ m * Real.log (finrank ℚ F) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h5 : 0 ≤ m * log_discriminant F := mul_nonneg (by linarith) hL
    nlinarith
  · unfold number_field_bound_1
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have hX : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F := by nlinarith
    have := one_le_mul_of_one_le_of_one_le hm hX
    nlinarith

end w_arith.Flat
