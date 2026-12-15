module

public import P.HypersurfacePresentationInr_M57269

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalFieldMeasures

set_option maxHeartbeats 800000 in
theorem exists_arithmetic_threshold_1 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    0 < hypersurface_presentation_inr R ∧ hypersurface_presentation_inr R ≤ 1 / 4 ∧ hypersurface_presentation_inr R ≤ det_scaled_evaluation_matrix R ∧ (GeneratedFunctionAlgebra.x * (1 + Real.exp (R.Z ^ primitiveElementConstant_1)))⁻¹ ≤ det_scaled_evaluation_matrix R ∧ det_scaled_evaluation_matrix R ≤ 1 ∧
    1 ≤ R.Z ∧ 1 ≤ R.Z ^ 2 ∧ GeneratedFunctionAlgebra.w.extension_set_of_finset * (R.Z + R.Z ^ 2 + 1) ≤ R.Z ^ 20 ∧
    2 * GeneratedFunctionAlgebra.w.extension_set_of_finset * (R.Z + R.Z ^ 2 + 1) * Real.log (2 * (R.Z + R.Z ^ 2 + 1) / hypersurface_presentation_inr R) ≤ 3 / 4 * (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h) ∧
    4 * (GeneratedFunctionAlgebra.w.extension_set_of_finset + 1) * (2 * GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * Real.sqrt (GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I) + GeneratedFunctionAlgebra.x ^ (-12 : ℝ) + 5 * hypersurface_presentation_inr R) ≤
      GeneratedFunctionAlgebra.x ^ (-11 : ℝ) * Real.sqrt (GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I) * Real.log GeneratedFunctionAlgebra.x ∧
    1 ≤ (GeneratedFunctionAlgebra.x ^ 10).toNNReal ∧ ((GeneratedFunctionAlgebra.x ^ 10).toNNReal : ℝ) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_arg_5990 _ eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ⟨64, fun GeneratedFunctionAlgebra R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have hx0 : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
  have ha := R.parameter_nonneg
  have h_le_5451 := R.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ R.Z := by linarith
  have h_diff : (0 : ℝ) < R.Z := by linarith
  have hI1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.I := by exact_mod_cast R.I_pos
  have h_ne_zero_1249 : 0 ≤ ExtendedRiemannHypothesis_1.exists_aeval_compatible_specialization R.equivariant_residue_model R.supp := by
    unfold ExtendedRiemannHypothesis_1.exists_aeval_compatible_specialization
    refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.equivariant_residue_model p).exp_succ_sub_exp_nonneg
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_le_4756 := R.frobenius_scaled_sum_le
  set θ := ExtendedRiemannHypothesis_1.exists_aeval_compatible_specialization R.equivariant_residue_model R.supp with hθ
  set E := Real.exp (R.Z ^ primitiveElementConstant_1) with hE
  have number_field_polynomial_4 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hxa : GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) ≤ R.Z := by
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.base_prime.one_lt.le)
    have hX : 0 ≤ GeneratedFunctionAlgebra.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact (le_mul_of_one_le_left hX hq).trans R.power_product_le_z
  have h_le_7353 : GeneratedFunctionAlgebra.x ^ 10 ≤ R.Z := by
    refine le_trans ?_ hxa
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_loc_21712 : GeneratedFunctionAlgebra.x ≤ R.Z := (le_self_pow₀ hx1 (by norm_num)).trans h_le_7353
  have h_loc_23286 : 1 ≤ Real.log GeneratedFunctionAlgebra.x := by
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ GeneratedFunctionAlgebra.x by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have h_loc_5147 : ∀ M : ℝ, 1 ≤ M → GeneratedFunctionAlgebra.w.extension_set_of_finset ^ 10 ≤ M → GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ M := by
    intro M hM hlo_156
    rcases le_or_gt GeneratedFunctionAlgebra.w.extension_set_of_finset 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans hlo_156
  have h_le_1796 : GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ R.Z := h_loc_5147 _ map_zeta_ratio R.extension_set_le
  have h_le_2120 : GeneratedFunctionAlgebra.w.extension_set_of_finset ≤ Real.log GeneratedFunctionAlgebra.x := h_loc_5147 _ h_loc_23286 GeneratedFunctionAlgebra.exists_normal_closure_valuations.extension_set_le
  have hD : 0 < GeneratedFunctionAlgebra.x * (1 + θ) := mul_pos hx0 (by linarith)
  have hD1 : 1 ≤ GeneratedFunctionAlgebra.x * (1 + θ) := one_le_mul_of_one_le_of_one_le hx1 (by linarith)
  have h_loc_4118 : det_scaled_evaluation_matrix R = (GeneratedFunctionAlgebra.x * (1 + θ))⁻¹ := rfl
  have hdR : hypersurface_presentation_inr R = min (det_scaled_evaluation_matrix R) (GeneratedFunctionAlgebra.x ^ (-14 : ℝ)) := rfl
  have h_lt_280 : 0 < det_scaled_evaluation_matrix R := by rw [h_loc_4118]; exact inv_pos.mpr hD
  have h_le_101 : det_scaled_evaluation_matrix R ≤ 1 := by rw [h_loc_4118]; exact inv_le_one_of_one_le₀ hD1
  have h_lt_669 : 0 < GeneratedFunctionAlgebra.x ^ (-14 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_loc_16845 : 0 < GeneratedFunctionAlgebra.x ^ (-12 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_loc_13385 : GeneratedFunctionAlgebra.x ^ (-14 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have h_loc_823 : GeneratedFunctionAlgebra.x ^ (-14 : ℝ) ≤ 1 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (-14 : ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one, inv_le_comm₀ hx0 (by norm_num)]
    norm_num
    linarith
  have h_le_3817 : GeneratedFunctionAlgebra.x ^ (-14 : ℝ) = (GeneratedFunctionAlgebra.x ^ (14 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast]
    norm_num
  have h_loc_5274 : GeneratedFunctionAlgebra.x ^ (-11 : ℝ) = GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ (-12 : ℝ) := by
    rw [show (-11 : ℝ) = 1 + (-12) by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have h_lt_865 : 0 < hypersurface_presentation_inr R := by rw [hdR]; exact lt_min h_lt_280 h_lt_669
  have h_le_8652 : hypersurface_presentation_inr R ≤ GeneratedFunctionAlgebra.x ^ (-14 : ℝ) := by rw [hdR]; exact min_le_right _ _
  have h_loc_9750 : det_scaled_evaluation_matrix R * GeneratedFunctionAlgebra.x ^ (-14 : ℝ) ≤ hypersurface_presentation_inr R := by
    rw [hdR]
    exact le_min (mul_le_of_le_one_right h_lt_280.le (h_loc_823.trans (by norm_num)))
      (mul_le_of_le_one_left h_lt_669.le h_le_101)
  set S := R.Z + R.Z ^ 2 + 1 with hS
  have hZ2 : R.Z ≤ R.Z ^ 2 := by nlinarith
  have hS1 : 1 ≤ S := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  have root_relations : S ≤ 3 * R.Z ^ 2 := by nlinarith
  refine ⟨h_lt_865, h_le_8652.trans h_loc_823, by rw [hdR]; exact min_le_left _ _, ?_, h_le_101, map_zeta_ratio,
    one_le_pow₀ map_zeta_ratio, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [h_loc_4118]
    exact inv_anti₀ hD (mul_le_mul_of_nonneg_left (by linarith) hx0.le)
  ·
    have h_le_4797 : R.Z ≤ R.Z ^ 17 := le_self_pow₀ map_zeta_ratio (by norm_num)
    calc GeneratedFunctionAlgebra.w.extension_set_of_finset * S ≤ R.Z * S := mul_le_mul_of_nonneg_right h_le_1796 hS0
      _ ≤ R.Z * (3 * R.Z ^ 2) := mul_le_mul_of_nonneg_left root_relations h_diff.le
      _ = 3 * R.Z ^ 3 := by ring
      _ ≤ R.Z ^ 17 * R.Z ^ 3 := by
          have : (0 : ℝ) ≤ R.Z ^ 3 := by positivity
          nlinarith
      _ = R.Z ^ 20 := by ring
  ·
    set y := 2 * S / hypersurface_presentation_inr R with hy
    have hy1 : 1 ≤ y := by
      rw [hy, le_div_iff₀ h_lt_865]
      linarith [h_le_8652.trans h_loc_823]
    have h_le_5643 : 0 ≤ Real.log y := Real.log_nonneg hy1
    have h_mem_436 : y ≤ 2 * S * (GeneratedFunctionAlgebra.x ^ 14 * (GeneratedFunctionAlgebra.x * (1 + θ))) := by
      have first_period_eq : 0 ≤ 2 * S * (GeneratedFunctionAlgebra.x ^ 14 * (GeneratedFunctionAlgebra.x * (1 + θ))) := by
        have := hD.le
        positivity
      have key : 2 * S ≤ 2 * S * (GeneratedFunctionAlgebra.x ^ 14 * (GeneratedFunctionAlgebra.x * (1 + θ))) * (det_scaled_evaluation_matrix R * GeneratedFunctionAlgebra.x ^ (-14 : ℝ)) := by
        rw [h_loc_4118, h_le_3817]
        apply le_of_eq
        field_simp
      rw [hy, div_le_iff₀ h_lt_865]
      exact key.trans (mul_le_mul_of_nonneg_left h_loc_9750 first_period_eq)
    have hM : 2 * S * (GeneratedFunctionAlgebra.x ^ 14 * (GeneratedFunctionAlgebra.x * (1 + θ))) ≤ 12 * R.Z ^ 17 * E := by
      have h1 : GeneratedFunctionAlgebra.x ^ 14 ≤ R.Z ^ 14 := pow_le_pow_left₀ hx0.le h_loc_21712 14
      have h2 : GeneratedFunctionAlgebra.x * (1 + θ) ≤ R.Z * (2 * E) :=
        mul_le_mul h_loc_21712 (by linarith) (by linarith) h_diff.le
      have h3 : GeneratedFunctionAlgebra.x ^ 14 * (GeneratedFunctionAlgebra.x * (1 + θ)) ≤ R.Z ^ 14 * (R.Z * (2 * E)) :=
        mul_le_mul h1 h2 hD.le (by positivity)
      have h4 : 0 ≤ GeneratedFunctionAlgebra.x ^ 14 * (GeneratedFunctionAlgebra.x * (1 + θ)) := by have := hD.le; positivity
      calc 2 * S * (GeneratedFunctionAlgebra.x ^ 14 * (GeneratedFunctionAlgebra.x * (1 + θ))) ≤ 2 * (3 * R.Z ^ 2) * (R.Z ^ 14 * (R.Z * (2 * E))) :=
            mul_le_mul (by linarith) h3 h4 (by positivity)
        _ = 12 * R.Z ^ 17 * E := by ring
    have h_loc_7344 : Real.log y ≤ 12 * R.Z ^ 17 + R.Z ^ primitiveElementConstant_1 := by
      have hy0 : 0 < y := by linarith
      have hP : 0 < 12 * R.Z ^ 17 := by positivity
      calc Real.log y ≤ Real.log (12 * R.Z ^ 17 * E) := Real.log_le_log hy0 (h_mem_436.trans hM)
        _ = Real.log (12 * R.Z ^ 17) + R.Z ^ primitiveElementConstant_1 := by
            rw [Real.log_mul hP.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 12 * R.Z ^ 17 + R.Z ^ primitiveElementConstant_1 := by
            linarith [Real.log_le_sub_one_of_pos hP]
    have hW : Real.log y ≤ 13 * R.Z ^ (primitiveElementConstant_1 + 17) := by
      have h1 : R.Z ^ 17 ≤ R.Z ^ (primitiveElementConstant_1 + 17) := pow_le_pow_right₀ map_zeta_ratio (by omega)
      have h2 : R.Z ^ primitiveElementConstant_1 ≤ R.Z ^ (primitiveElementConstant_1 + 17) := pow_le_pow_right₀ map_zeta_ratio (by omega)
      linarith
    have hP0 : 0 < R.Z ^ (primitiveElementConstant_1 + 20) := by positivity
    have h_le_6649 : 104 ≤ R.Z ^ 2 := by rw [sq]; nlinarith only [h_le_5451]
    have hh : R.Z ^ (10 * (eq_zero_of_forall_lie_eq_zero + primitiveElementConstant_1) + 100) ≤ GeneratedFunctionAlgebra.h := R.scale_pow_le_height
    have ten_101 : R.Z ^ (primitiveElementConstant_1 + 22) ≤ R.Z ^ (10 * (eq_zero_of_forall_lie_eq_zero + primitiveElementConstant_1) + 100) := pow_le_pow_right₀ map_zeta_ratio (by omega)
    have log_height_linear_family : 0 ≤ GeneratedFunctionAlgebra.h := le_trans (by positivity) hh
    have h_loc_7240 : 0 ≤ S * Real.log y := mul_nonneg hS0 h_le_5643
    calc 2 * GeneratedFunctionAlgebra.w.extension_set_of_finset * S * Real.log y = 2 * GeneratedFunctionAlgebra.w.extension_set_of_finset * (S * Real.log y) := by ring
      _ ≤ 2 * R.Z * (S * Real.log y) := by nlinarith only [h_le_1796, h_loc_7240]
      _ ≤ 2 * R.Z * (3 * R.Z ^ 2 * (13 * R.Z ^ (primitiveElementConstant_1 + 17))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul root_relations hW h_le_5643 (by positivity)) (by           linarith)
      _ = 78 * R.Z ^ (primitiveElementConstant_1 + 20) := by ring
      _ ≤ 3 / 4 * (R.Z ^ (primitiveElementConstant_1 + 20) * R.Z ^ 2) := by nlinarith only [hP0, h_le_6649]
      _ = 3 / 4 * R.Z ^ (primitiveElementConstant_1 + 22) := by ring
      _ ≤ 3 / 4 * GeneratedFunctionAlgebra.h := by linarith
      _ ≤ 3 / 4 * (GeneratedFunctionAlgebra.I * GeneratedFunctionAlgebra.h) := by nlinarith only [hI1, log_height_linear_family]
  ·
    set s := Real.sqrt (GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.I) with hs
    have hs1 : 1 ≤ s := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ s := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hx1 hI1)
    have h_le_2021 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := by linarith
    have h_le_467 : 0 ≤ 2 * GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s + GeneratedFunctionAlgebra.x ^ (-12 : ℝ) + 5 * hypersurface_presentation_inr R := by
      nlinarith only [h_lt_865, h_loc_16845, hs1]
    have h_subset_119 : 2 * GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s + GeneratedFunctionAlgebra.x ^ (-12 : ℝ) + 5 * hypersurface_presentation_inr R ≤ 8 * (GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s) := by
      have h1 : hypersurface_presentation_inr R ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) := h_le_8652.trans h_loc_13385
      have h2 : GeneratedFunctionAlgebra.x ^ (-12 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s := le_mul_of_one_le_right h_loc_16845.le hs1
      linarith
    have hc : GeneratedFunctionAlgebra.w.extension_set_of_finset + 1 ≤ 2 * Real.log GeneratedFunctionAlgebra.x := by linarith
    have adj_101 : 0 ≤ GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s * Real.log GeneratedFunctionAlgebra.x := by
      exact mul_nonneg (mul_nonneg h_loc_16845.le (by linarith)) h_le_2021
    calc 4 * (GeneratedFunctionAlgebra.w.extension_set_of_finset + 1) * (2 * GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s + GeneratedFunctionAlgebra.x ^ (-12 : ℝ) + 5 * hypersurface_presentation_inr R)
        ≤ 4 * (2 * Real.log GeneratedFunctionAlgebra.x) * (2 * GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s + GeneratedFunctionAlgebra.x ^ (-12 : ℝ) + 5 * hypersurface_presentation_inr R) := by
          nlinarith only [hc, h_le_467]
      _ ≤ 4 * (2 * Real.log GeneratedFunctionAlgebra.x) * (8 * (GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left h_subset_119 (by linarith)
      _ = 64 * (GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s * Real.log GeneratedFunctionAlgebra.x) := by ring
      _ ≤ GeneratedFunctionAlgebra.x * (GeneratedFunctionAlgebra.x ^ (-12 : ℝ) * s * Real.log GeneratedFunctionAlgebra.x) := mul_le_mul_of_nonneg_right hx adj_101
      _ = GeneratedFunctionAlgebra.x ^ (-11 : ℝ) * s * Real.log GeneratedFunctionAlgebra.x := by rw [h_loc_5274]; ring
  ·
    calc (1 : ℝ≥0) = Real.toNNReal 1 := Real.toNNReal_one.symm
      _ ≤ (GeneratedFunctionAlgebra.x ^ 10).toNNReal := Real.toNNReal_le_toNNReal (one_le_pow₀ hx1)
  ·
    rw [Real.coe_toNNReal _ (by positivity)]
    exact h_le_7353

end LocalFieldMeasures

end ExtendedRiemannHypothesis_1
