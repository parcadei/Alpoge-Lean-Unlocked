module

public import P.IntegralMatrixRealization_M20465
public import P.JointParameterComparison_M07352
public import P.UniformizationOfBasisImages_M24480
public import P.WeightSequenceBounds_M17198
public import P.IterateSatisfiesMask_M21605
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field FiniteMeasureModels

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FiniteProductMeasure

theorem filtration_estimate_of_indep (w : Quantitative_1.FlatUltrafilterModel L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : characteristic_locus → Γ} {T' : characteristic_locus → Δ}
    (hT : siegel_uniformization_1 (exi_114 T T')) {x y z : w.W.M.F} (hx : bou_100 T x) (hy : bou_100 T y) (hz : bou_100 T' z)
    (h_loc_6434 : mem_polar_cone_1 x) (h_le_2894 : mem_polar_cone_1 y) (h_le_7404 : mem_polar_cone_1 z) (h0 : mem_polar_cone_1 (0 : w.W.M.F)) :
    (x ⊞₂ z) ⊞₂ y = x ⊞₂ (y ⊞₂ z) := by
  have pair_eq_code_of_equality : bou_100 T' (0 : w.W.M.F) := fun g _ => pri_109 g
  have e1 := (ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.joint_parameter_comparison w hT hx hy hz pair_eq_code_of_equality h_loc_6434 h_le_2894 h_le_7404 h0).1
  have e2 := (ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.joint_parameter_comparison w hT hx hy pair_eq_code_of_equality hz h_loc_6434 h_le_2894 h0 h_le_7404).1
  rw [box_zero_eq_top, box_zero_eq_top] at e1
  rw [box_zero_eq_top, zero_box_add_1] at e2
  rw [e1, ← e2]

theorem uniformization_first_third_projection {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {a : characteristic_locus → A} {b : characteristic_locus → B}
    {c : characteristic_locus → C} (h : siegel_uniformization_1 fun ω => (a ω, b ω, c ω)) : siegel_uniformization_1 (exi_114 a c) := by
  let e : A × (B × C) ≃ (A × C) × B :=
    { toFun := fun x => ((x.1, x.2.2), x.2.1)
      invFun := fun y => (y.1.1, (y.2, y.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : siegel_uniformization_1 (exi_114 (exi_114 a c) b) := h.comp (uniform_fibers_of_equiv e)
  exact siegel_uniformization_1.exists_level_three_translate h2

theorem uniform_coordinate_family_1 (h : MaskedCoefficientBounds L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ Δ : ι → Type}
    [∀ j, Fintype (Γ j)] [∀ j, Fintype (Δ j)] (Z : ∀ j, characteristic_locus → Γ j) (Z' : ∀ j, characteristic_locus → Δ j)
    (int_109 : siegel_uniformization_1 (exi_114 (fun ω j => Z j ω) (fun ω j => Z' j ω))) (t : ι → ℝ≥0) :
    com_125.exists_iterate_close_to_constant h.W (fun j => exi_114 (Z j) (Z' j)) t = com_125.exists_iterate_close_to_constant h.W Z t ⊞₂ com_125.exists_iterate_close_to_constant h.W Z' t := by
  let e : ((∀ j, Γ j) × (∀ j, Δ j)) ≃ ∀ j, Γ j × Δ j :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : siegel_uniformization_1 fun ω j => exi_114 (Z j) (Z' j) ω := int_109.comp (uniform_fibers_of_equiv e)
  have hP' := joint_iff_marginals_and_independence.1 hP
  exact com_125.Field.Quantitative_1.iterate_close_pair Z Z' hP'.2 (fun j => siegel_uniformization_1.alg_100 (hP'.1 j)) t

end FiniteProductMeasure

namespace FiniteProductMeasure

theorem weight_element_add_assoc (E : BlowupSequenceOpenCover L) (F : E.WeightSequenceData) :
    (weight_sequence_element_2 F ⊞₂ weight_sequence_function F) ⊞₂ weight_sequence_element_1 F = (weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element) ⊞₂ weight_sequence_element_1 F := by
  have hfr := F.X.uniformization_of_basis_images F.S.r le_rfl
  have h_le_5808 : siegel_uniformization_1 (exi_114 (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.X.U) := uniformization_first_third_projection hfr
  let κ : (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) → ∀ j : Fin F.S.r, mem_of_coordinate_extension E.w.D (F.S.N j) :=
    fun u j => -Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (u j)
  have hZU : siegel_uniformization_1 (exi_114 (fun ω (j : Fin F.S.r) => IntegralMatrixRealization F j ω) F.X.U) := by
    have h := h_le_5808.siegel_uniformization_add_right_function κ
    have e : (fun ω (j : Fin F.S.r) => IntegralMatrixRealization F j ω) =
        fun ω => (fun j : Fin F.S.r => F.X.X' j ω) + κ (F.X.U ω) := by
      funext ω j
      simp only [IntegralMatrixRealization, κ, Pi.add_apply, sub_eq_add_neg]
    rw [e]
    exact h
  have h_le_1128 := hZU.swap
  have hUX := h_le_5808.swap
  have dedekind_valuation : ∀ j : Fin F.S.r, siegel_uniformization_1 fun ω => F.X.U ω j := (joint_iff_marginals_and_independence.1 hUX.exists_level_three_translate).1
  have map_zeta_ratio : ∀ j : Fin F.S.r, siegel_uniformization_1 (IntegralMatrixRealization F j) := (joint_iff_marginals_and_independence.1 hZU.exists_level_three_translate).1
  have hX1 : ∀ j : Fin F.S.r, siegel_uniformization_1 (F.X.X' j) := (joint_iff_marginals_and_independence.1 h_le_5808.exists_level_three_translate).1
  have hle_103 := Ext.polar_cone_smul_add E.w.toExt
  have h0 : mem_polar_cone_1 (0 : E.w.W.M.F) := by
    have h := mem_polar_cone_of_local (W := E.w.W) (Loc.smooth_curve_pair_function hUX.exists_level_three_translate.1 (Z' := fun _ : characteristic_locus => ()) (fun _ _ _ => rfl))
    rwa [valuation_matrix_const] at h
  have h_loc_798 : BoxCone {x : E.w.W.M.F | mem_polar_cone_1 x} :=
    ⟨h0, fun c x hx => hle_103.2.2 c x hx, fun x hx y hy => hle_103.2.1 x y hx hy⟩
  have h_loc_25186 := (box_cone_and_is_closed_of_bounded_parameters (X := E.w.W.M.F) F.X.U).1
  have h_loc_24868 := (box_cone_and_is_closed_of_bounded_parameters (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => IntegralMatrixRealization F j ω).1
  have h_loc_3565 := (box_cone_and_is_closed_of_bounded_parameters (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => F.X.X' j ω).1
  have hfU : bou_100 F.X.U (weight_sequence_element_1 F) := h_loc_25186.prime_power_fiber_scaling_finset_sum fun j _ =>
    h_loc_25186.smul _ _ (bou_100.mono (bounded_parameter_set_of_loc (dedekind_valuation j).1) fun ω ω' h => congrFun h j)
  have h_ne_zero_562 : mem_polar_cone_1 (weight_sequence_element_1 F) := h_loc_798.prime_power_fiber_scaling_finset_sum fun j _ => h_loc_798.smul _ _ (mem_polar_cone_of_local (dedekind_valuation j).1)
  have h_linIndep_9 : bou_100 (fun ω (j : Fin F.S.r) => IntegralMatrixRealization F j ω) (weight_sequence_function F) := h_loc_24868.prime_power_fiber_scaling_finset_sum fun j _ =>
    h_loc_24868.smul _ _ (bou_100.mono (bounded_parameter_set_of_loc (map_zeta_ratio j).1) fun ω ω' h => congrFun h j)
  have h_loc_6305 : mem_polar_cone_1 (weight_sequence_function F) := h_loc_798.prime_power_fiber_scaling_finset_sum fun j _ => h_loc_798.smul _ _ (mem_polar_cone_of_local (map_zeta_ratio j).1)
  have hfX : bou_100 (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.weight_sequence_field_element := h_loc_3565.prime_power_fiber_scaling_finset_sum fun j _ =>
    h_loc_3565.smul _ _ (bou_100.mono (bounded_parameter_set_of_loc (hX1 j).1) fun ω ω' h => congrFun h j)
  have h_le_6745 : mem_polar_cone_1 F.weight_sequence_field_element := h_loc_798.prime_power_fiber_scaling_finset_sum fun j _ => h_loc_798.smul _ _ (mem_polar_cone_of_local (hX1 j).1)
  have hm1 : 1 ≤ F.m' := le_trans F.one_le_m F.nat_abs_le_level_bound
  have h_loc_14658 : ∀ j, ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.index_le_scale_size, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j⟩
  have hfu : bou_100 F.X.U (weight_sequence_element_2 F) := h_loc_25186.smul _ _ (h_loc_25186.prime_power_fiber_scaling_finset_sum fun j _ =>
    bou_100.mono (E.ℛ.fix (fun ω => F.X.U ω j) (h_loc_14658 j) F.small_range_sequence (dedekind_valuation j)) fun ω ω' h => congrFun h j)
  have h_loc_6260 : mem_polar_cone_1 (weight_sequence_element_2 F) := h_loc_798.smul _ _ (h_loc_798.prime_power_fiber_scaling_finset_sum fun j _ =>
    E.ℛ.preserved_under_nonneg_shift (fun ω => F.X.U ω j) (h_loc_14658 j) F.small_range_sequence (dedekind_valuation j))
  have eL : (weight_sequence_element_2 F ⊞₂ weight_sequence_function F) ⊞₂ weight_sequence_element_1 F = weight_sequence_element_2 F ⊞₂ (weight_sequence_element_1 F ⊞₂ weight_sequence_function F) :=
    filtration_estimate_of_indep E.w h_le_1128 hfu hfU h_linIndep_9 h_loc_6260 h_ne_zero_562 h_loc_6305 h0
  have projection_relations_vanish : (weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element) ⊞₂ weight_sequence_element_1 F = weight_sequence_element_2 F ⊞₂ (weight_sequence_element_1 F ⊞₂ F.weight_sequence_field_element) :=
    filtration_estimate_of_indep E.w hUX hfu hfU hfX h_loc_6260 h_ne_zero_562 h_le_6745 h0
  let t : Fin F.S.r → ℝ≥0 := fun j => (F.σ j).toNNReal
  have hk : ∀ j : Fin F.S.r, witt_lift_matrix_condition E.w.W (exi_114 (fun ω => F.X.U ω j) (IntegralMatrixRealization F j)) =
      witt_lift_matrix_condition E.w.W (exi_114 (fun ω => F.X.U ω j) (F.X.X' j)) := by
    intro j
    unfold witt_lift_matrix_condition
    congr 2
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.ker_def, exi_114, Prod.mk.injEq, IntegralMatrixRealization]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact ⟨h1, sub_left_inj.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1, h2]⟩
  have mZ := uniform_coordinate_family_1 E.w.toMaskedCoefficientBounds (fun j ω => F.X.U ω j) (IntegralMatrixRealization F) h_le_1128 t
  have mem_span_variables_of_constant_coeff_zero := uniform_coordinate_family_1 E.w.toMaskedCoefficientBounds (fun j ω => F.X.U ω j) (fun j : Fin F.S.r => F.X.X' j) hUX t
  have analytic_condition_on_extension : com_125.exists_iterate_close_to_constant E.w.W (fun j => exi_114 (fun ω => F.X.U ω j) (IntegralMatrixRealization F j)) t =
      com_125.exists_iterate_close_to_constant E.w.W (fun j : Fin F.S.r => exi_114 (fun ω => F.X.U ω j) (F.X.X' j)) t := by
    unfold com_125.exists_iterate_close_to_constant
    congr 1
    funext j
    rw [hk j]
  have leibniz_defect_le_1 : weight_sequence_element_1 F ⊞₂ weight_sequence_function F = weight_sequence_element_1 F ⊞₂ F.weight_sequence_field_element :=
    calc weight_sequence_element_1 F ⊞₂ weight_sequence_function F = com_125.exists_iterate_close_to_constant E.w.W (fun j => exi_114 (fun ω => F.X.U ω j) (IntegralMatrixRealization F j)) t := mZ.symm
      _ = com_125.exists_iterate_close_to_constant E.w.W (fun j : Fin F.S.r => exi_114 (fun ω => F.X.U ω j) (F.X.X' j)) t := analytic_condition_on_extension
      _ = weight_sequence_element_1 F ⊞₂ F.weight_sequence_field_element := mem_span_variables_of_constant_coeff_zero
  rw [eL, projection_relations_vanish, leibniz_defect_le_1]

end FiniteProductMeasure

theorem residue_parameter_le_bilinear_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent ((ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ ArithmeticDistribution.weight_sequence_function F) ⊞₂ ArithmeticDistribution.weight_sequence_element_1 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent ((ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ F.weight_sequence_field_element) ⊞₂ ArithmeticDistribution.weight_sequence_element_1 F)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [FiniteProductMeasure.weight_element_add_assoc E F]
  have hβ : 0 ≤ E.g.β := E.g.beta_condition.le
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hβ (inv_nonneg.2 (pow_nonneg (by linarith) _))
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution

end
