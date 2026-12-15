module
public import P.IsTranscendenceBasisSumElim_M90161
import P.SublatticeWeightTop_M83406
import P.FiltrationDegreeResidual_M68759
import P.LintegralWeightedMeasureLe_M36691
import P.BoundedFiltration_M26432
import P.ResidueWeightEqSucc_M71103
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M96917
import P.ExistsComputableGrowthExponent_M88990
import P.GeneratedSublatticeSinf_M46035
import P.FiltrationLevelConditionBoundedFiltrat_M52114

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.ArithmeticMeasure_6
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

section Basic
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem pairing_singleton_eq_integral : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by
  rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass

theorem generated_sublattice_top : h.W.GeneratedSublattice (⊤ : h.W.M.Sub Unit) := int_102.GeneratedSublattice.gen h.W.top_mem_place_system

theorem generated_sublattice_bot : h.W.GeneratedSublattice (⊥ : h.W.M.Sub Unit) := int_102.GeneratedSublattice.bot Unit

theorem weight_parity_of_step_range (hy : h.type_a_weight_parity_condition y) {w : h.W.M.F}
    (hw : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, y.step b = w.step a) : h.type_a_weight_parity_condition w := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact Set.mem_insert _ _
    · rw [e]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [← e]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  · rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact generated_sublattice_top h
    · rw [e]; exact generated_sublattice_bot h
    · rw [← e]; exact hy.2 b

theorem exists_gluing_root : h.type_a_weight_parity_condition (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton (⊥ : h.W.M.Sub Unit)).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [Mri_100.zero_step]; split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [Mri_100.zero_step]; split_ifs
    · exact generated_sublattice_top h
    · exact generated_sublattice_bot h

theorem integrable_step_statistic (hy : h.type_a_weight_parity_condition y) : Integrable fun a => h.finite_model_statistic (y.step a) := by
  exact Mri_100.integrable_comp_step_1 hy.1 (fun S => h.finite_model_statistic S) h.submodule_measure_bot h.sublattice_weight_top

theorem lie_word_height_nonneg (hy : h.type_a_weight_parity_condition y) : 0 ≤ h.height_1 y := by
  unfold Ext.height_1
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.sublattice_weight_nonpos _ (hy.2 a)

theorem number_field_height_zero_1 : h.height_1 0 = 0 := by
  have e : ∀ a, h.finite_model_statistic ((0 : h.W.M.F).step a) = 0 := fun a => by
    rw [Mri_100.zero_step]; split_ifs
    · exact h.sublattice_weight_top
    · exact h.submodule_measure_bot
  simp [Ext.height_1, e]

theorem height_invariant_of_parity (g : configuration_permutation_subgroup prime_measure_index) (hy : h.type_a_weight_parity_condition y) : h.height_1 (h.W.aeval_preserves_congruence g y) = h.height_1 y := by
  unfold Ext.height_1
  congr 2
  funext a
  rw [h.W.action_step]
  exact h.statistic_action_invariant g _ (hy.2 a)

theorem height_smul_translate (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.height_1 ((ξ • y).represents_ultralimit_scalar_action c) = ξ * h.height_1 y := by
  unfold Ext.height_1
  by_cases hξ : ξ = 0
  · subst hξ
    have e : ∀ a, h.finite_model_statistic ((((0 : ℝ≥0) • y).represents_ultralimit_scalar_action c).step a) = 0 := fun a => by
      rw [Mri_100.shift_step, Mri_100.smul_eq_left_mul_matrix, Mri_100.weighted_scale_zero, ← Mri_100.zero_eq_mk_zero, Mri_100.zero_step]; split_ifs
      · exact h.sublattice_weight_top
      · exact h.submodule_measure_bot
    simp only [e, integral_zero, neg_zero, NNReal.coe_zero, zero_mul]
  · have e : ∀ a, h.finite_model_statistic (((ξ • y).represents_ultralimit_scalar_action c).step a) = h.finite_model_statistic (y.step ((a - c) / ξ)) := fun a => by
      rw [Mri_100.shift_step, Mri_100.smul_step_bounds hξ]
    simp only [e]
    rw [integral_sub_right_eq_self (fun b => h.finite_model_statistic (y.step (b / ξ))) c, Measure.integral_comp_div
      (fun b => h.finite_model_statistic (y.step b)) (ξ : ℝ)]
    simp only [NNReal.abs_eq, smul_eq_mul, mul_neg]

theorem finite_chart_images (g : configuration_permutation_subgroup prime_measure_index) (hy : h.type_a_weight_parity_condition y) : h.type_a_weight_parity_condition (h.W.aeval_preserves_congruence g y) := by
  refine ⟨(hy.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨y.step a, ⟨a, rfl⟩, (h.W.action_step g y a).symm⟩
  · rw [h.W.action_step]; exact (hy.2 a).arithmeticAction_1 g

theorem weight_parity_smul (ξ : ℝ≥0) (c : ℝ) (hy : h.type_a_weight_parity_condition y) : h.type_a_weight_parity_condition ((ξ • y).represents_ultralimit_scalar_action c) := by
  refine weight_parity_of_step_range h hy fun a => ?_
  rw [Mri_100.shift_step]
  by_cases hξ : ξ = 0
  · subst hξ
    rw [Mri_100.smul_eq_left_mul_matrix, Mri_100.weighted_scale_zero, ← Mri_100.zero_eq_mk_zero, Mri_100.zero_step]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [Mri_100.smul_step_bounds hξ]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem parity_modular_transition {δ θ : ℝ} (hδ : 0 < δ) (hy : h.type_a_weight_parity_condition y) : h.type_a_weight_parity_condition (y.modular_transition δ θ hδ) := by
  refine weight_parity_of_step_range h hy fun a => ?_
  rw [Mri_100.rounded_filtration_step]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem weight_parity (a : ℝ≥0) (hy : h.type_a_weight_parity_condition y) : h.type_a_weight_parity_condition (y.prime_weight_bound_of_uniform_estimate a) := by
  refine weight_parity_of_step_range h hy fun b => ?_
  rw [Mri_100.truncated_filtration_step]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem estimate_add_pairing_le (hy : h.type_a_weight_parity_condition y) (hz : h.type_a_weight_parity_condition z) : h.type_a_weight_parity_condition (y ⊞₂ z) := by
  exact ⟨Mri_100.finite_step_range_add hy.1 hz.1, Mri_100.finite_step_filtration_closure (𝒟 := {U | h.W.GeneratedSublattice U})
    (fun s hs hsub => Fin_101.generated_sublattice_s_sup hs hsub) (fun s hs hsub => Fin_101.generated_sublattice_sinf hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem height_weight_transform_le (hy : h.type_a_weight_parity_condition y) (a : ℝ≥0) : h.height_1 (y.prime_weight_bound_of_uniform_estimate a) ≤ h.height_1 y := by
  unfold Ext.height_1
  rw [neg_le_neg_iff]
  refine integral_mono (integrable_step_statistic h hy) (integrable_step_statistic h (weight_parity h a hy)) fun b => ?_
  simp only [Mri_100.truncated_filtration_step]
  split_ifs
  · rw [h.sublattice_weight_top]; exact h.sublattice_weight_nonpos _ (hy.2 b)
  · exact le_rfl
  · rw [h.submodule_measure_bot]; exact h.sublattice_weight_nonpos _ (hy.2 b)

theorem exists_agreeing_functional (hy : h.type_a_weight_parity_condition y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.height_1 (y.modular_transition δ θ hδ) ≤ h.height_1 y := by
  obtain ⟨θ, hθ, hle⟩ := Mri_100.exists_shift_integral_le hy.1 hδ (fun S => -h.finite_model_statistic S) (by simp [h.submodule_measure_bot])
    (by simp [h.sublattice_weight_top]) (fun a => neg_nonneg.2 (h.sublattice_weight_nonpos _ (hy.2 a)))
  refine ⟨θ, hθ, ?_⟩
  simpa only [Ext.height_1, integral_neg, neg_le_neg_iff] using hle

theorem height_scalar_action_1 (c : ℝ) (y : h.W.M.F) : h.height_1 (y.represents_ultralimit_scalar_action c) = h.height_1 y := by
  simpa using height_smul_translate h 1 c y

theorem weight_parity_scalar_action (c : ℝ) (hy : h.type_a_weight_parity_condition y) : h.type_a_weight_parity_condition (y.represents_ultralimit_scalar_action c) := by
  simpa using weight_parity_smul h 1 c hy

theorem filtration_level_action (g : configuration_permutation_subgroup prime_measure_index) {R : ℝ} (hy : filtration_level_condition y R) : filtration_level_condition (h.W.aeval_preserves_congruence g y) R := by
  refine ⟨by rw [h.W.action_step, hy.1]; simp, fun a ha => by rw [h.W.action_step, hy.2 a ha]; simp⟩

end Basic

section Rat
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {y z : h.W.M.F} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' := by
  exact ⟨hr.fin, hr.mean, hr.range.mono hR, hr.ht.trans hB⟩

theorem exists_bounded_local_ideal_expansion : h.IsRat 0 0 0 := by
  refine ⟨exists_gluing_root h, Mri_100.projection_eq_zero_of_galois, ⟨by simp [Mri_100.zero_step], fun a ha => ?_⟩, (number_field_height_zero_1 h).le⟩
  rw [Mri_100.zero_step, if_neg (not_le.2 ha)]

theorem aeval_preserves_congruence (hr : h.IsRat y R B) (g : configuration_permutation_subgroup prime_measure_index) : h.IsRat (h.W.aeval_preserves_congruence g y) R B := by
  refine ⟨finite_chart_images h g hr.fin, ?_, filtration_level_action h g hr.range, ?_⟩
  · rw [h.W.projection_coloring_invariant]; exact hr.mean
  · rw [height_invariant_of_parity h g hr.fin]; exact hr.ht

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := by
  refine ⟨by simpa using weight_parity_smul h c 0 hr.fin, ?_, hr.range.smul c, ?_⟩
  · rw [Mri_100.residue_weight_eq_succ, hr.mean, mul_zero]
  · have e := height_smul_translate h c 0 y
    rw [Mri_100.scalar_action_zero] at e
    rw [e]
    exact mul_le_mul_of_nonneg_left hr.ht c.2

theorem exists_maximal_ideal_of_valuation (hy : h.type_a_weight_parity_condition y) (hR : filtration_level_condition y R) : h.IsRat y.exists_maximal_ideal_of_valuation (R + |y.mul_volume_ball_le_lintegral_of_circle_average|) (h.height_1 y) := by
  have hr := hR.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average)
  rw [abs_neg] at hr
  exact ⟨weight_parity_scalar_action h _ hy, Mri_100.filtration_invariant_eq_zero (pairing_singleton_eq_integral h) y, hr, (height_scalar_action_1 h _ y).le⟩

theorem prime_weight_bound_of_uniform_estimate (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.prime_weight_bound_of_uniform_estimate a).exists_maximal_ideal_of_valuation (a + |(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average|) B := by
  exact mono (exists_maximal_ideal_of_valuation (weight_parity h a hr.fin) (filtration_level_of_weight_bound a y)) le_rfl ((height_weight_transform_le h hr.fin a).trans hr.ht)

theorem modular_transition (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.type_a_weight_parity_condition w ∧ scale_radius_condition w δ R' ∧ h.height_1 w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := exists_agreeing_functional h hr.fin hδ
  have hm := pairing_singleton_eq_integral h
  have hW : y.BoundedFiltration R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hr.range.1] at e
    exact top_unique e, hr.range.2⟩
  have hM := Mri_100.scale_radius_translate hδ hW hθ
  set r := y.modular_transition δ θ hδ
  refine ⟨r.represents_ultralimit_scalar_action (-θ), weight_parity_scalar_action h _ (parity_modular_transition h hδ hr.fin), ⟨hM.1, ?_⟩, ?_, ?_, ?_⟩
  · exact filtration_level_condition.mono ⟨hM.2.1, hM.2.2⟩ hR
  · rw [height_scalar_action_1]; exact hle.trans hr.ht
  · have d1 := ContinuousIntegration_3.dist_scalar_action_le r (-θ) 0
    have d2 := Mri_100.dist_discretization_le hδ y (θ := θ)
    rw [Mri_100.scalar_action_zero, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.represents_ultralimit_scalar_action (-θ)) r y
    rw [dist_comm r y] at this
    have h_loc_10794 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith
  · have d1 := ContinuousIntegration_3.dist_scalar_action_le r (-θ) 0
    have d2 := Mri_100.dist_discretization_le hδ y (θ := θ)
    rw [Mri_100.scalar_action_zero, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.represents_ultralimit_scalar_action (-θ)) r y
    rw [dist_comm r y] at this
    have h_loc_10794 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    have e := Mri_100.abs_sub_le_dist_of_normalized hm (r.represents_ultralimit_scalar_action (-θ)) y
    rw [hr.mean, sub_zero] at e
    linarith

end Rat

end com_125.Field.ArithmeticMeasure_6
