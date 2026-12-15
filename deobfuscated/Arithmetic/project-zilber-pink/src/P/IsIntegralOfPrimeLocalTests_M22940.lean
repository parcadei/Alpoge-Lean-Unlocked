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
variable {X Y : Type*} [MetricConeWithPairing X] [MetricSpace Y] [MetricCone Y] [Had_100 Y] {ι : X → Y}
  (h : PreservesConePairing ι)
include h

omit [Had_100 Y] in
theorem norm_sq_eq_step_sum (x : X) : MetricCone.isi_100 (ι x) ^ 2 = MetricConeWithPairing.matrix_family_bilinear_form x x := by
  rw [← MetricCone.pairing_self_eq_norm_sq, h.matrix_family_bilinear_form]
omit [Had_100 Y] in
theorem isi_100 (x : X) : MetricCone.isi_100 (ι x) = isi_100 x := by
  rw [← sq_eq_sq₀ (MetricCone.matrix_norm_nonneg _) dist_nonneg, h.norm_sq_eq_step_sum, MetricConeWithPairing.norm_sq_eq_step_sum]
omit [Had_100 Y] in
theorem finite_place_discrepancy (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.dist_sq_eq_symm_integral, MetricConeWithPairing.frame_dist_sq_eq_integral, h.norm_sq_eq_step_sum,
    h.norm_sq_eq_step_sum, h.matrix_family_bilinear_form]
omit [Had_100 Y] in
theorem exists_bounded_local_ideal_expansion : ι 0 = 0 := by
  rw [← MetricCone.gauge_eq_zero_iff, h.isi_100]
  exact dist_self _
theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, MetricCone.dist_sq_eq_symm_integral, MetricCone.gauss_valuation_smul, MetricCone.matrix_family_bilinear_form_smul_right]
  simp only [mul_pow, h.norm_sq_eq_step_sum, h.matrix_family_bilinear_form, MetricConeWithPairing.bilinear_form_smul_invariant, MetricConeWithPairing.bilinear_form_smul_right]
  ring
theorem box (x z : X) : ι (x ⊞ z) = ι x ⊞₂ ι z := by
  have power_growth_estimate_of_le_pow : MetricCone.isi_100 (ι x ⊞₂ ι z) ^ 2 = MetricConeWithPairing.matrix_family_bilinear_form (x ⊞ z) (x ⊞ z) := by
    rw [MetricCone.norm_add_sq_1, h.norm_sq_eq_step_sum, h.norm_sq_eq_step_sum, h.matrix_family_bilinear_form, MetricConeWithPairing.pairing_box_self]
  refine MetricCone.add_of_eventual_residue_model ?_ ?_
  · exact (sq_le_sq₀ (MetricCone.matrix_norm_nonneg _) (MetricCone.matrix_norm_nonneg _)).1 (by rw [power_growth_estimate_of_le_pow, h.norm_sq_eq_step_sum])
  · rw [power_growth_estimate_of_le_pow, h.matrix_family_bilinear_form, h.matrix_family_bilinear_form]
    linarith [MetricConeWithPairing.pairing_box_superadditive x x z, MetricConeWithPairing.pairing_box_superadditive z x z, MetricConeWithPairing.pairing_box_self x z,
      MetricConeWithPairing.matrix_family_pairing_comm (x ⊞ z) x, MetricConeWithPairing.matrix_family_pairing_comm (x ⊞ z) z, MetricConeWithPairing.matrix_family_pairing_comm z x]
end PreservesConePairing

namespace ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {u : ℕ → ℕ} (P : S.d.UltrafilterValuationData R.U u S.lam)

theorem dist_class_eq {x z : S.root_coroot_span} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y' z)
    (sl : S.A.is_scale_bounded_sequence S.lam c y) (sl' : S.A.is_scale_bounded_sequence S.lam c' y') :
    dist (P.cls y) (P.cls y') = dist x z := by
  refine tendsto_nhds_unique ?_ (h.tendsto_dist_lift h')
  simpa using P.tendsto_scaled_dist_smul _ y y' 1 (ContinuousMeasure_2.scale_bounded_sequence_mono sl (le_max_left c c'))
    (ContinuousMeasure_2.scale_bounded_sequence_mono sl' (le_max_right c c'))
theorem exists_common_closed_extension : ∃ ι : S.X → Mri_100 P.𝔏, PreservesConePairing ι ∧ (∀ x, (ι x).exists_maximal_ideal_of_valuation = ι x) ∧
    ∀ (x : S.X) c y, S.SubmoduleLimitModel y x.1 → S.A.is_scale_bounded_sequence S.lam c y → ι x = P.cls y := by
  set D : Set S.X := ⋃ a, S.derivation_coordinate_valuation a
  have ex : ∀ d : D, ∃ c y, S.SubmoduleLimitModel y d.1.1 ∧ S.A.is_scale_bounded_sequence S.lam c y := fun d =>
    let ⟨c, y, _, _, hy, _, _, _, sl, _⟩ := exists_common_scale_lifts d.2 d.2; ⟨c, y, hy, sl⟩
  choose c q hq exists_bounded_automorphy_factor_1 using ex
  have hu : UniformContinuous fun d : D => P.cls (q d) := (Isometry.of_dist_eq fun d d' : D =>
    dist_class_eq P (hq d) (hq d') (exists_bounded_automorphy_factor_1 d) (exists_bounded_automorphy_factor_1 d')).uniformContinuous
  have hi := isUniformInducing_val D
  have hr := S.dense_union_valuation_coordinates.denseRange_val
  obtain ⟨ι, hc, hι⟩ : ∃ ι : S.X → Mri_100 P.𝔏, Continuous ι ∧ ∀ d : D, ι d = P.cls (q d) :=
    ⟨_, (uniformContinuous_uniformly_extend hi hr hu).continuous, uniformly_extend_of_ind hi hr hu⟩
  have key : ∀ (x : S.X) c y, S.SubmoduleLimitModel y x.1 → S.A.is_scale_bounded_sequence S.lam c y → ι x = P.cls y :=
    fun x c y hy sl => (hι ⟨x, mem_union_coordinate_valuation hy sl⟩).trans
      (dist_eq_zero.1 ((dist_class_eq P (hq _) hy (exists_bounded_automorphy_factor_1 _) sl).trans (dist_self _)))
  refine ⟨ι, ⟨fun x z => ?_⟩, fun x => ?_, key⟩
  · refine scale_bounded_model_comparison (f := fun w : S.X × S.X => MetricCone.matrix_family_bilinear_form (ι w.1) (ι w.2)) ?_
      MetricConeWithPairing.continuous_bilinear_form_1 ?_ x z
    · exact MetricCone.continuous_bilinear_form_1.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
    · intro x z c y y' hy hy' sl sl'
      simp only [key x c y hy sl, key z c y' hy' sl']
      exact tendsto_nhds_unique (P.tendsto_normalized_bilinear_form c y y' sl sl') (hy.tendsto_bilinear_form_1 hy')
  · have hm : (ι x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
      refine continuous_ext_of_dense (f := fun w => (ι w).mul_volume_ball_le_lintegral_of_circle_average) ?_ continuous_const ?_ x
      · exact (MetricCone.continuous_bilinear_form_1.comp (continuous_const.prodMk hc)).congr fun w =>
          (Mri_100.bilinear_form_const_left 1 _).trans (one_mul _)
      · intro x c y hy sl
        simp only [key x c y hy sl]
        exact tendsto_nhds_unique (P.tendsto_normalized_action c y sl) hy.1.mean.tendsto_div_nhds_zero
    rw [Mri_100.exists_maximal_ideal_of_valuation, hm, neg_zero, Mri_100.scalar_action_zero]
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
