module
public import P.FieldRangeLeOfRatiosGenerate_M29038
public import P.UniformizationRowSum_M79874
public import P.UniformizationRowSum_M01645
public import P.DenMulMatrixEqOne_M29024
public import P.EstimateAddLimitLeTranslate_M77331
public import P.FrobeniusScalingOfPowMemSubring_M14359
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M17797
public import P.ExistsBoundedCounterexampleCondition_M79179

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}

theorem indicator_weight_le_prime {U : Set ℝ} (hUI : U ⊆ ima_100 p) (μ : ℝ) : recursive_weight_bound U μ ≤ (p : ℝ≥0) := by
  unfold recursive_weight_bound
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

theorem nonnegative_family_bound_smul_4 {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (t : ℝ≥0) : com_125.nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · show t • a m μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB m μ)
  · show t • a (m + 1) μ ≤ t • a m μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd m μ)
  · show t • a m = 0
    rw [hz m hm', _root_.smul_zero]

theorem sign_order_of_lie_vanishing {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : coefficient_level_condition n y) : sign_order_condition_1 n (eq_zero_of_forall_lie_eq_zero y U) := by
  intro i
  refine ⟨fun m => (measurable_real_toNNReal.indicator hU).const_smul (y i m),
    ⟨y i 0 * p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show y i m • recursive_weight_bound U μ ≤ y i 0 * p
    rw [smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.zero_le m)) (indicator_weight_le_prime hUI μ)
  · show y i (m + 1) • recursive_weight_bound U μ ≤ y i m • recursive_weight_bound U μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' (hy.1 i (Nat.le_succ m)) le_rfl
  · show y i m • recursive_weight_bound U = 0
    rw [hy.2 i m hm, _root_.zero_smul]

theorem sign_order_recursive_weights {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) : sign_order_condition_1 n (sign_order_data r n (recursive_weight_bound U)) := by
  intro i
  have hb : com_125.nonnegative_function_family_bound n (com_125.Cone.pri_103 n (recursive_weight_bound U)) :=
    com_125.Cone.projection_bound_of_measurable (measurable_real_toNNReal.indicator hU) ⟨p, indicator_weight_le_prime hUI⟩ le_rfl
  show com_125.nonnegative_function_family_bound n ((r - (i : ℕ)) • com_125.Cone.pri_103 n (recursive_weight_bound U))
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
  exact nonnegative_family_bound_smul_4 hb _

variable {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem theta_signed_value_reindex_1 {a : SignOrderData r} (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) (g : residue_coordinate_space) (v : ℤ) :
    g • theta_signed_value S n a Z v = theta_signed_value S n a (prime_power_lift_condition_reindex g Z) v := by
  unfold theta_signed_value
  rw [(com_125.Cone.equivariant_of_nonnegative_bounds S ha).eqv g _ (witt_coefficient_submodule_membership.uniformization_int_smul int_109 _)]
  rfl

theorem smul_signed_theta {a : SignOrderData r} (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) (g : residue_coordinate_space) :
    g • signed_theta_value S n a Z = signed_theta_value S n a (prime_power_lift_condition_reindex g Z) := by
  unfold signed_theta_value
  exact (com_125.Cone.equivariant_of_nonnegative_bounds S fun i => ha (Fin.rev i)).eqv g Z int_109

theorem residue_weight_reindex {a : SignOrderData r} (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) (g : residue_coordinate_space) (v : marked_geometric_fiber) :
    g • optional_residue_weight S n a Z v = optional_residue_weight S n a (prime_power_lift_condition_reindex g Z) v := by
  cases v with
  | none => exact smul_signed_theta S ha int_109 g
  | some v => exact theta_signed_value_reindex_1 S ha int_109 g v

theorem finite_fiber_map_equivariant (g : residue_coordinate_space) (η : scalar_extension_condition_1 p W.M) (s : OnePoint (padic_matrix_set_transform p)) :
    (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η).exi_113 s = g • η.exi_113 s := by
  rw [TranscendentalParameter.hom_apply_fiber]
  rfl

theorem single_depth_weight_invariant (g : residue_coordinate_space) (η : scalar_extension_condition_1 p W.M) (s : OnePoint (padic_matrix_set_transform p)) (z : W.M.F) :
    TranscendentalParameter.estimate_of_single_depth_weight s (g • z) (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η) = TranscendentalParameter.estimate_of_single_depth_weight s z η :=
  TranscendentalParameter.depth_weight_map η s z (W.act.hom g) (W.ratio_multiplier_eq g Unit)

theorem scalar_extension_of_smul (g : residue_coordinate_space) (z : W.M.F) :
    TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z : scalar_extension_condition_1 p W.M) = (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (g • z) : scalar_extension_condition_1 p W.M) :=
  TranscendentalParameter.ext_of_fiber_eq _ _ fun s => by rw [finite_fiber_map_equivariant, TranscendentalParameter.recover_lattice_coordinate, TranscendentalParameter.recover_lattice_coordinate]

theorem bilinear_form_action_invariant (g : residue_coordinate_space) (η η' : scalar_extension_condition_1 p W.M) :
    matrix_family_bilinear_form (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η) (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η') = matrix_family_bilinear_form η η' := by
  unfold TranscendentalParameter.hom
  exact Mri_100.bilinear_form_transfer _ _ _ (IterateGrowthBounds.map_inf_3 _ _) η η'

theorem norm_action_invariant_1 (g : residue_coordinate_space) (η : scalar_extension_condition_1 p W.M) : isi_100 (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η) = isi_100 η := by
  unfold TranscendentalParameter.hom
  exact (Mri_100.pairing_le_and_norm_eq _ _ _ η η).2

theorem specialization_pairing_eq (g : residue_coordinate_space) (z : W.M.F) (η : scalar_extension_condition_1 p W.M) :
    matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (g • z) : scalar_extension_condition_1 p W.M) (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η) = matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ z) η := by
  rw [← scalar_extension_of_smul, bilinear_form_action_invariant]

theorem inverse_action_pairing_eq (g : residue_coordinate_space) (u : W.M.F) (η : scalar_extension_condition_1 p W.M) :
    matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u : scalar_extension_condition_1 p W.M) (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η) = matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (g⁻¹ • u)) η := by
  rw [← specialization_pairing_eq g (g⁻¹ • u) η, smul_inv_smul]

theorem ideal_tuple_condition_hom_le (g : residue_coordinate_space) (η : scalar_extension_condition_1 p W.M) : (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η).ideal_tuple_condition ≤ η.ideal_tuple_condition := by
  unfold TranscendentalParameter.ideal_tuple_condition TranscendentalParameter.hom
  refine lintegral_mono fun a => ?_
  rw [Mri_100.map_filtration_step]
  exact IterateGrowthBounds.coefficient_bound_hom_le _ _ _

theorem coefficient_level_measure_estimate {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {Z Z' : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 Z) {g : residue_coordinate_space}
    (hg : prime_power_lift_condition_reindex g Z = Z') {v₀ : ℤ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition n c) {η : scalar_extension_condition_1 p W.M}
    (hη : FixedResidueParameters S n U Z v₀ c η) : FixedResidueParameters S n U Z' v₀ c (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) η) := by
  subst hg
  have h_loc_6340 : ∀ {y : Fin (r + 1) → ℕ → ℝ≥0}, coefficient_level_condition n y → sign_order_condition_1 n (eq_zero_of_forall_lie_eq_zero y U) := fun hy => sign_order_of_lie_vanishing hU hUI hy
  have hD := ideal_tuple_condition_hom_le g η
  refine ⟨ne_top_of_le_ne_top hη.frobenius_scaling_of_admissible hD, fun s => ?_, fun u hu => ?_, fun B => ?_, ?_, fun y hy hgy => ?_,
    fun weight_difference_bound => ?_, fun hf => ?_, fun hf x hx => ?_, fun hf y hy hfy hgy => ?_, fun hf y hy hfy v => ?_,
    fun hi v => ?_, fun hi v y hy hgy => ?_⟩
  · rw [finite_fiber_map_equivariant]
    exact (hη.fix s).smul g
  · rw [inverse_action_pairing_eq g]
    obtain ⟨I, hI⟩ := hu
    exact hη.pos _ ((hI.smul g⁻¹).parameter_condition_of_local ((FiniteMeasureModels.loc_finite_coordinate_projection I).prime_power_lift_condition_reindex g⁻¹))
  · rw [inverse_action_pairing_eq g, show g⁻¹ • B.exi_106 W = (B.move g⁻¹).exi_106 W from (mul_smul g⁻¹ B.g _).symm]
    exact hη.neg _
  · rw [norm_action_invariant_1]
    exact hη.norm_sq_eq_step_sum
  · rw [← theta_signed_value_reindex_1 S (h_loc_6340 hy) int_109, single_depth_weight_invariant]
    exact hη.con y hy hgy
  · rw [finite_fiber_map_equivariant, hη.fib weight_difference_bound, theta_signed_value_reindex_1 S (h_loc_6340 hc) int_109]
  · exact (ENNReal.toReal_mono hη.frobenius_scaling_of_admissible hD).trans (hη.dg hf)
  · rw [← smul_signed_theta S (sign_order_recursive_weights hU hUI) int_109, ← smul_comm g x, single_depth_weight_invariant]
    exact hη.unit_interval_condition hf x hx
  · rw [← smul_signed_theta S (h_loc_6340 hy) int_109, single_depth_weight_invariant]
    exact hη.recursive_weight_step hf y hy hfy hgy
  · rw [← residue_weight_reindex S (h_loc_6340 hy) int_109, specialization_pairing_eq]
    exact hη.gen hf y hy hfy v
  · rw [finite_fiber_map_equivariant, hη.fiber_weight_eq hi v, residue_weight_reindex S (h_loc_6340 hc) int_109]
  · rw [← theta_signed_value_reindex_1 S (h_loc_6340 hy) int_109, single_depth_weight_invariant]
    exact hη.integer_weight_condition_1 hi v y hy hgy

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration
