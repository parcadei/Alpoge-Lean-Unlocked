module

public import P.EventuallyOneLeScale_M00617

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

structure PreservesConePairing {X Y : Type*} [MetricConeWithPairing X] [MetricSpace Y] [MetricCone Y] (ι : X → Y) : Prop where
  matrix_family_bilinear_form : ∀ x z, MetricCone.matrix_family_bilinear_form (ι x) (ι z) = matrix_family_bilinear_form x z

namespace PreservesConePairing
variable {X Y : Type*} [MetricConeWithPairing X] [MetricSpace Y] [MetricCone Y] [Had_100 Y] {ι : X → Y} (h : PreservesConePairing ι)
include h

omit [Had_100 Y] in
theorem norm_sq_eq_step_sum (x : X) : MetricCone.isi_100 (ι x) ^ 2 = MetricConeWithPairing.matrix_family_bilinear_form x x := by rw [← pairing_self_eq_norm_sq, h.matrix_family_bilinear_form]

omit [Had_100 Y] in
theorem isi_100 (x : X) : MetricCone.isi_100 (ι x) = isi_100 x := by
  rw [← sq_eq_sq₀ (matrix_norm_nonneg _) dist_nonneg, h.norm_sq_eq_step_sum, MetricConeWithPairing.norm_sq_eq_step_sum]

omit [Had_100 Y] in
theorem finite_place_discrepancy (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_symm_integral, h.norm_sq_eq_step_sum, h.norm_sq_eq_step_sum, h.matrix_family_bilinear_form, MetricConeWithPairing.frame_dist_sq_eq_integral]

omit [Had_100 Y] in
theorem exists_bounded_local_ideal_expansion : ι 0 = 0 := gauge_eq_zero_iff.1 (by rw [h.isi_100, number_field_zeta_condition.isi_100, dist_self])

theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, dist_sq_eq_symm_integral, gauss_valuation_smul, mul_pow, matrix_family_bilinear_form_smul_right, h.norm_sq_eq_step_sum,
    h.norm_sq_eq_step_sum, h.matrix_family_bilinear_form, MetricConeWithPairing.bilinear_form_smul_right, MetricConeWithPairing.bilinear_form_smul_invariant]
  ring

theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have e : MetricCone.isi_100 (ι x ⊞₂ ι z) ^ 2 = MetricConeWithPairing.matrix_family_bilinear_form (x ⊞ z) (x ⊞ z) := by
    rw [norm_add_sq_1, h.norm_sq_eq_step_sum, h.norm_sq_eq_step_sum, h.matrix_family_bilinear_form, MetricConeWithPairing.pairing_box_self]
  refine add_of_eventual_residue_model ((sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by rw [e, h.norm_sq_eq_step_sum])) ?_
  rw [e, h.matrix_family_bilinear_form, h.matrix_family_bilinear_form, MetricConeWithPairing.pairing_box_self, MetricConeWithPairing.matrix_family_pairing_comm (x ⊞ z), MetricConeWithPairing.matrix_family_pairing_comm (x ⊞ z)]
  linarith [MetricConeWithPairing.pairing_box_superadditive x x z, MetricConeWithPairing.pairing_box_superadditive z x z, MetricConeWithPairing.matrix_family_pairing_comm x z]
end PreservesConePairing

namespace ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {u : ℕ → ℕ} (P : S.d.UltrafilterValuationData R.U u S.lam)

theorem dist_class_eq {x z : S.root_coroot_span} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y' z)
    (sl : S.A.is_scale_bounded_sequence S.lam c y) (sl' : S.A.is_scale_bounded_sequence S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.tendsto_scaled_dist_smul (max c c') y y' 1 (ContinuousMeasure_2.scale_bounded_sequence_mono sl (le_max_left _ _))
    (ContinuousMeasure_2.scale_bounded_sequence_mono sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendsto_dist_lift h')

theorem exists_common_closed_extension : ∃ ι : S.X → Mri_100 P.𝔏, PreservesConePairing ι ∧ (∀ x, (ι x).exists_maximal_ideal_of_valuation = ι x) ∧
    ∀ (x : S.X) c y, S.SubmoduleLimitModel y x.1 → S.A.is_scale_bounded_sequence S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.derivation_coordinate_valuation a), ∃ y c, S.SubmoduleLimitModel y x.1.1 ∧ S.A.is_scale_bounded_sequence S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := exists_common_scale_lifts x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have exists_eval_growth_lipschitz : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (dist_class_eq P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.dense_union_valuation_coordinates.lipschitzWith_extend exists_eval_growth_lipschitz).continuous
  have val : ∀ (x : S.X) c y, S.SubmoduleLimitModel y x.1 → S.A.is_scale_bounded_sequence S.lam c y →
      S.dense_union_valuation_coordinates.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := mem_union_coordinate_valuation h sl'
    rw [S.dense_union_valuation_coordinates.extend_eq exists_eval_growth_lipschitz.continuous ⟨x, mem⟩, ← dist_eq_zero, dist_class_eq P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine scale_bounded_model_comparison (f := fun p => MetricCone.matrix_family_bilinear_form (S.dense_union_valuation_coordinates.extend _ p.1) (S.dense_union_valuation_coordinates.extend _ p.2))
      (g := fun p => matrix_family_bilinear_form p.1 p.2) (continuous_bilinear_form_1.comp (cont.prodMap cont)) MetricConeWithPairing.continuous_bilinear_form_1
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.tendsto_normalized_bilinear_form c y y' sl sl') (h.tendsto_bilinear_form_1 h')
  · have mean : Continuous (Mri_100.mul_volume_ball_le_lintegral_of_circle_average : Mri_100 P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, Mri_100.dist_sq_eq_base_add_coord_sq P.v.pairing_singleton_eq_integral a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.dense_union_valuation_coordinates.extend (fun x => P.cls (r x)) x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      refine continuous_ext_of_dense (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.tendsto_normalized_action c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [Mri_100.exists_maximal_ideal_of_valuation, zero, neg_zero, Mri_100.scalar_action_zero]
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
