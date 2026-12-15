module

public import P.CoefficientBoundOfAlgebraicIndependenc_M31496
public import P.StepPairingEqIntegral_M95519
import P.InfStepLeSumStep_M77897
import P.PairingSingletonEqIntegral_M11882
import P.EventuallyOneLeScale_M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Mri_100
open MetricCone
variable {L : Type*} [CompleteValuedLattice L] {T K : L} {x : Mri_100 L} {c : ℝ}

theorem bilinear_difference_le_value_gap (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top K) x ≤ c * (val T - val K) := by
  haveI := Fact.mk h
  rw [← specialization_value_eq_pairing_sub K T x, ← show paired_integrals_eq_diagonal (Set.Icc K T) = val T - val K from CompleteValuedLattice.interval_value_formula ⊤,
      ← average_const_1]
  refine projection_coloring_mono (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [const_step_eq_top ha]
    exact le_top
  · rw [const_step_eq_bot_of_lt ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = K from sup_eq_right.2
      ((inf_comm _ _).trans_le ((inf_le_inf_left T (x.anti ha.le)).trans hc)))).le
theorem bilinear_difference_lower_bound (h : K ≤ T) (hc : T ≤ x.step c) :
    c * (val T - val K) ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top K) x := by
  haveI := Fact.mk h
  rw [← specialization_value_eq_pairing_sub K T x, ← show paired_integrals_eq_diagonal (Set.Icc K T) = val T - val K from CompleteValuedLattice.interval_value_formula ⊤,
      ← average_const_1]
  refine projection_coloring_mono (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [const_step_eq_top ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = T by
      rw [inf_eq_right.2 (hc.trans (x.anti ha)), sup_eq_left.2 h])).ge
  · rw [const_step_eq_bot_of_lt ha]
    exact bot_le
private theorem step_inf_le_sup_inf_steps (T K : L) {a b : ℝ} (h : b ≤ a) :
    (algebraic_independent_of_adjoin_eq_top T).step a ⊓ (algebraic_independent_of_adjoin_eq_top K).step b ≤ (algebraic_independent_of_adjoin_eq_top (T ⊔ K)).step a ⊓ (algebraic_independent_of_adjoin_eq_top (T ⊓ K)).step b := by
  simp only [single_step_apply]
  split_ifs <;> first
    | (simp; done)
    | linarith
    | exact le_inf (inf_le_left.trans le_sup_left) le_rfl
theorem residual_rank_join_meet_identity (T K : L) : algebraic_independent_of_adjoin_eq_top T ⊞₂ algebraic_independent_of_adjoin_eq_top K = algebraic_independent_of_adjoin_eq_top (T ⊔ K) ⊞₂ algebraic_independent_of_adjoin_eq_top (T ⊓ K) := by
  refine sum_eq_of_projection_add (fun a b => ?_) (by simp only [filtration_sum_projection, residual_total_eq_val, Con_101.sym_101,
      le_refl])
  rcases le_total b a with hab | hab
  · exact (step_inf_le_sup_inf_steps T K hab).trans (inf_step_le_sum_step_1 _ _ a b)
  · simpa only [inf_comm, sup_comm, add_comm] using
      (step_inf_le_sup_inf_steps K T hab).trans (inf_step_le_sum_step_1 _ _ b a)
theorem inf_step_le_sum_step (x y : Mri_100 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  inf_step_le_sum_step_1 x y a b
end Ari_102.Mri_100

namespace Ari_102.number_field_zeta_condition
open MetricCone Con_101

namespace ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.IteratedIdealBounds}

theorem prime_measure_mass_one : Ari_102.paired_integrals_eq_diagonal S.prime_measure_space = 1 :=
  tendsto_nhds_unique S.exists_adic_ultraproduct_field.tendsto_scaled_residue_pairing (tendsto_const_nhds.congr fun _ => S.A.mass.symm)
private theorem pairing_compatible_sequences (y y' : ℕ → S.A.M.F) (i : ℕ) :
    MetricCone.matrix_family_bilinear_form (S.compatible_add_and_sub y i) (S.compatible_add_and_sub y' i) = MetricCone.matrix_family_bilinear_form (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [compatible_add_and_sub, compatible_add_and_sub, MetricCone.bilinear_form_smul_invariant, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem scaled_step_of_one_le (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.compatible_add_and_sub y i).step a = (y i).step (a * S.lam i) := by
  rw [compatible_add_and_sub, Mri_100.smul_step_bounds (inv_ne_zero (by exact_mod_cast (by linarith : (0 : ℝ) < S.lam i).ne')),
    NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
private theorem SubmoduleLimitModel.small_range_measure_transfer (h : S.SubmoduleLimitModel y x.1) : Mri_100.ultrafilter_family_condition R.U (S.compatible_add_and_sub y) := by
  refine Mri_100.ultrafilter_family_condition.limit_model_of_dist_div_tendsto_zero fun ε hε => ?_
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, y', h', hb⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.compatible_add_and_sub y', Mri_100.ultrafilter_family_condition.complete_filtration_of_local_constancy (a + 1) ?_, ?_⟩
  · filter_upwards [hb, RealScaleEstimates.eventually_one_le_scale_1 S] with i hi hl
    refine Mri_100.BoundedFiltration.truncate_normalized_eq ((hi.exists_computable_growth_exponent.smul ((S.lam i : ℝ≥0)⁻¹)).mono ?_)
    have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
    rw [NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
      inv_mul_le_iff₀ (by linarith)]
    nlinarith
  · filter_upwards [(h.tendsto_dist_lift h').eventually_lt_const hd] with i hi
    rw [compatible_add_and_sub, compatible_add_and_sub, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
    linarith
theorem SubmoduleLimitModel.limit_model_initial_term (h : S.SubmoduleLimitModel y x.1) :
    Mri_100.ultrafilter_family_condition R.U (S.compatible_add_and_sub y) ∧ S.exists_adic_ultraproduct_field.uniform_bound_of_projective_generators (S.compatible_add_and_sub y) = S.exists_map_of_aeval_eq_zero_iff x := by
  refine ⟨SubmoduleLimitModel.small_range_measure_transfer h, ?_⟩
  have hr := S.rep_limit_model x
  rw [exists_map_of_aeval_eq_zero_iff, ← dist_eq_zero]
  refine tendsto_nhds_unique (S.exists_adic_ultraproduct_field.tendsto_dist_lift (SubmoduleLimitModel.small_range_measure_transfer h) (SubmoduleLimitModel.small_range_measure_transfer hr)) ?_
  simpa only [compatible_add_and_sub, compatible_add_and_sub, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div,
      dist_self] using h.tendsto_dist_lift hr
theorem initial_map_preserves_cone_pairing : PreservesConePairing S.exists_map_of_aeval_eq_zero_iff :=
  ⟨fun x z => show _ = MetricCone.matrix_family_bilinear_form x.1 z.1 from tendsto_nhds_unique
    (S.exists_adic_ultraproduct_field.tendsto_bilinear_form_1 (SubmoduleLimitModel.small_range_measure_transfer (S.rep_limit_model x)) (SubmoduleLimitModel.small_range_measure_transfer (S.rep_limit_model z)))
    (by simpa only [pairing_compatible_sequences] using (S.rep_limit_model x).tendsto_bilinear_form_1 (S.rep_limit_model z))⟩
theorem initial_term_projection_zero (x : S.X) : (S.exists_map_of_aeval_eq_zero_iff x).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
  tendsto_nhds_unique (S.exists_adic_ultraproduct_field.tendsto_projective_generators (SubmoduleLimitModel.small_range_measure_transfer (S.rep_limit_model x))) (by
    simpa only [compatible_add_and_sub, Mri_100.residue_weight_eq_succ, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div] using
      (S.rep_limit_model x).1.mean.tendsto_div_nhds_zero)
theorem initial_term_embedding_injective : Function.Injective S.exists_map_of_aeval_eq_zero_iff :=
  fun x z e => dist_eq_zero.1 (by rw [← (initial_map_preserves_cone_pairing (S := S)).finite_place_discrepancy x z, e, dist_self])
private theorem witt_list_bound_mono (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.exists_multiple_of_eigenvalue_mem T ≤ S.exists_multiple_of_eigenvalue_mem T' := by
  have e : S.exists_multiple_of_eigenvalue_mem T = S.exists_multiple_of_eigenvalue_mem (T ⊓ T') := S.exists_adic_ultraproduct_field.cls_eq_of_eventually_eq (h.mono fun i hi => (inf_eq_left.2
      hi).symm)
  rw [e, S.class_inf]
  exact inf_le_right
theorem SubmoduleLimitModel.step_le_initial_term (h : S.SubmoduleLimitModel y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.exists_multiple_of_eigenvalue_mem (fun i => (y i).step (b i)) ≤ (S.exists_map_of_aeval_eq_zero_iff x).step β := by
  rw [← (SubmoduleLimitModel.limit_model_initial_term h).2, S.exists_adic_ultraproduct_field.ultrafilter_step (SubmoduleLimitModel.limit_model_initial_term h).1]
  refine le_iInf₂ fun c hc => witt_list_bound_mono ?_
  filter_upwards [hb.eventually (lt_mem_nhds (hc.trans_le le)),
    RealScaleEstimates.eventually_one_le_scale_1 S] with i hi hl
  rw [scaled_step_of_one_le y hl]
  exact (y i).anti ((lt_div_iff₀ (by linarith)).1 hi).le
theorem SubmoduleLimitModel.filtration_step_le_component_sum (h : S.SubmoduleLimitModel y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.exists_map_of_aeval_eq_zero_iff x).step β ≤ S.exists_multiple_of_eigenvalue_mem fun i => (y i).step (b i) := by
  obtain ⟨c, h₁, h₂⟩ := exists_between lt
  rw [← (SubmoduleLimitModel.limit_model_initial_term h).2, S.exists_adic_ultraproduct_field.ultrafilter_step (SubmoduleLimitModel.limit_model_initial_term h).1]
  refine (iInf₂_le c h₂).trans (witt_list_bound_mono ?_)
  filter_upwards [hb.eventually (gt_mem_nhds h₁), RealScaleEstimates.eventually_one_le_scale_1 S] with i hi hl
  rw [scaled_step_of_one_le y hl]
  exact (y i).anti ((div_lt_iff₀ (by linarith)).1 hi).le
private theorem IsTerm.eventually_degree_sup_inf_lower_bound (h : S.IsTerm T) (h' : S.IsTerm T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 4, ?_⟩
  filter_upwards [hC, hC', RealScaleEstimates.eventually_one_le_scale_1 S, RealScaleEstimates.eventually_one_le_scale R] with i h₁ h₂
      h₃ h₄
  have sup := S.d.generated_sup_and_bound (h.word i) (h'.word i)
  have : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_local_discrepancy ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (by positivity) ENNReal.toReal_nonneg
  norm_num at sup
  nlinarith
theorem IsTerm.ana_100 (h : S.IsTerm T) (h' : S.IsTerm T') : S.IsTerm (T ⊔ T') :=
  let ⟨C, hC⟩ := IsTerm.eventually_degree_sup_inf_lower_bound h h'
  ⟨fun i => (h.word i).sup (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ ((h.word i).inf (h'.word i))))⟩
theorem IsTerm.log_quadratic_bound (h : S.IsTerm T) (h' : S.IsTerm T') : S.IsTerm (T ⊓ T') :=
  let ⟨C, hC⟩ := IsTerm.eventually_degree_sup_inf_lower_bound h h'
  ⟨fun i => (h.word i).inf (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ ((h.word i).sup (h'.word i))))⟩
private theorem IsTerm.eventually_abs_degree_le (h : S.IsTerm T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  let ⟨C, hC⟩ := h.deg
  ⟨C, hC.mono fun i hi => abs_le.2 ⟨hi, by linarith [S.d.nonpos _ (h.word i)]⟩⟩
theorem IsTerm.tendsto_normalized_degree (h : S.IsTerm T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.coefficient_bound_of_algebraic_independence T)) := by
  obtain ⟨C, hC⟩ := IsTerm.eventually_abs_degree_le h
  refine tendsto_ultrafilter_of_bounded_1 R.U (C := C) ?_
  filter_upwards [hC, RealScaleEstimates.eventually_one_le_scale_1 S, RealScaleEstimates.eventually_one_le_scale R] with i h₁ h₂ h₃
  rw [abs_div, abs_of_pos (show (0 : ℝ) < S.lam i * R.J i by nlinarith), div_le_iff₀ (by nlinarith)]
  exact h₁
private theorem subspace_filtration_bound (U : S.A.M.Sub Unit) : weighted_atlas_transform.is_bounded_integral_filtration (Mri_100.algebraic_independent_of_adjoin_eq_top U) 1 := by
  refine ⟨fun a => ?_, Mri_100.step_eq_top_of_nonpos U (by simp), Mri_100.step_eq_bot_of_one_lt U (by simp)⟩
  have e : ∀ z : ℤ, ((⌈a⌉ : ℤ) : ℝ) ≤ z ↔ a ≤ z := fun z => by exact_mod_cast Int.ceil_le
  simp only [Mri_100.single_step_apply, ← Int.cast_zero (R := ℝ), ← Int.cast_one (R := ℝ), e]
private theorem sub_add_mem_lattice_of_weierstrass_eq (T : S.IteratedIdealBounds) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * Fin_101.eta_100 (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) :=
  ⟨by exact_mod_cast Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1 _)),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      rw [← Fin_101.val_eq_ratio_multiplier, ← RealScaleEstimates.pairing_singleton_eq_integral S.A]
      exact CompleteValuedLattice.val_le_total _))⟩
theorem ideal_term_bounded (T : S.IteratedIdealBounds) (i : ℕ) : weighted_atlas_transform.is_bounded_integral_filtration (S.ideal_bound_term T i) (S.lam i) := by
  rcases Nat.eq_zero_or_pos (S.lam i) with h0 | hpos
  · simpa [ideal_bound_term, h0, MetricCone.zero_smul'] using weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion
  have hl : (0 : ℝ) < S.lam i := by exact_mod_cast hpos
  obtain ⟨s0, s1⟩ := sub_add_mem_lattice_of_weierstrass_eq T i
  have base := ((subspace_filtration_bound (T i)).smul (S.lam i)).represents_ultralimit_scalar_action (-⌊(S.lam i : ℝ) * Fin_101.eta_100 (T i)⌋)
  simp only [ideal_bound_term, weighted_atlas_transform.is_bounded_integral_filtration, Mri_100.shift_step, Mri_100.smul_step_bounds (by exact_mod_cast hpos.ne' :
    (S.lam i : ℝ≥0) ≠ 0), NNReal.coe_natCast, Int.cast_neg, sub_neg_eq_add] at base ⊢
  refine ⟨base.1, Mri_100.step_eq_top_of_nonpos _ ?_, Mri_100.step_eq_bot_of_one_lt _ ?_⟩
  · rw [div_le_iff₀ hl]
    linarith
  · rw [lt_div_iff₀ hl]
    linarith
private theorem ideal_bound_term_degree (T : S.IteratedIdealBounds) (i : ℕ) : S.d.D (S.ideal_bound_term T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [ideal_bound_term, S.d.density_shift_smul, S.d.residual_rank_eq_neg, NNReal.coe_natCast]
  ring
private theorem IsTerm.small_range_ideal_term (h : S.IsTerm T) : S.SmallRangeSequence (S.ideal_bound_term T) := by
  obtain ⟨C, hC⟩ := IsTerm.eventually_abs_degree_le h
  refine ⟨fun i => ((DenseRationalPlaceSystem.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top (h.word i)).smul _).represents_ultralimit_scalar_action _,
    ⟨S.lam, fun i => ideal_term_bounded T i, RealScaleEstimates.lambda_is_big_o_tenth S⟩,
    RealScaleEstimates.little_o_of_div_tendsto_zero S
      (RealScaleEstimates.tendsto_div_scale_of_bounded S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [ideal_bound_term, Mri_100.first_moment_translate, Mri_100.residue_weight_eq_succ, Mri_100.residual_total_eq_val, RealScaleEstimates.pairing_singleton_eq_integral,
      Fin_101.val_eq_ratio_multiplier, NNReal.coe_natCast, mul_one, ← sub_eq_add_neg, ← Int.fract,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, RealScaleEstimates.eventually_one_le_scale R] with i h₁ h₂
    have hlo_200 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
    rw [ideal_bound_term_degree, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hlo_200,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.J i)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hlo_200]
theorem IsTerm.submodule_limit_of_lift (h : S.IsTerm T) : S.SubmoduleLimitModel (S.ideal_bound_term T) (S.is_algebraic_of_mem_adjoin_1 T).1 := by
  obtain ⟨x, hx⟩ := (IsTerm.small_range_ideal_term h).differential_cover_transform ⟨1, .of_forall fun i => by
    simpa using (ideal_term_bounded T i).exists_computable_growth_exponent.exists_uniform_weight_power_bound (Nat.cast_nonneg _)
      (RealScaleEstimates.pairing_singleton_eq_integral S.A).le⟩
  have ex : ∃ x : S.X, S.SubmoduleLimitModel (S.ideal_bound_term T) x.1 :=
    ⟨⟨x, DifferentialComparisonFamily.inertia_action_of_finite_order (a := 1) ⟨_, hx, .of_forall fun i => by simpa using ideal_term_bounded T i⟩⟩, hx⟩
  rw [is_algebraic_of_mem_adjoin_1, dif_pos ex]
  exact ex.choose_spec
theorem IsTerm.height_ideal_term (h : S.IsTerm T) : S.ht (S.ideal_bound_term T) = -S.coefficient_bound_of_algebraic_independence T := by
  refine filter_value_eq_of_corner_bounds ((IsTerm.tendsto_normalized_degree h).neg.congr' ?_)
  filter_upwards [RealScaleEstimates.eventually_one_le_scale_1 S, RealScaleEstimates.eventually_one_le_scale R] with i h₁ h₂
  rw [ideal_bound_term_degree]
  field_simp
theorem IsTerm.lift_weight_le_neg_coefficient_bound (h : S.IsTerm T) : S.D (S.is_algebraic_of_mem_adjoin_1 T) ≤ -S.coefficient_bound_of_algebraic_independence T :=
  (S.degree_le_height_of_limit_model (IsTerm.submodule_limit_of_lift h)).trans_eq (IsTerm.height_ideal_term h)
private theorem compatible_ideal_term (T : S.IteratedIdealBounds) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.compatible_add_and_sub (S.ideal_bound_term T) i =
    (Mri_100.algebraic_independent_of_adjoin_eq_top (T i)).represents_ultralimit_scalar_action (-(((⌊(S.lam i : ℝ) * Fin_101.eta_100 (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have hl : (0 : ℝ) < S.lam i := by linarith
  have eva_108 : (S.lam i : ℝ≥0) ≠ 0 := by exact_mod_cast hl.ne'
  ext a
  rw [scaled_step_of_one_le _ hi]
  simp only [ideal_bound_term, Mri_100.shift_step, Mri_100.smul_step_bounds eva_108, NNReal.coe_natCast,
    sub_neg_eq_add]
  congr 1
  field_simp
theorem IsTerm.initial_term_lift_eq (h : S.IsTerm T) : S.exists_map_of_aeval_eq_zero_iff (S.is_algebraic_of_mem_adjoin_1 T) = (Mri_100.algebraic_independent_of_adjoin_eq_top (S.exists_multiple_of_eigenvalue_mem T)).exists_maximal_ideal_of_valuation := by
  obtain ⟨γ, e⟩ : ∃ γ, S.exists_map_of_aeval_eq_zero_iff (S.is_algebraic_of_mem_adjoin_1 T) = (Mri_100.algebraic_independent_of_adjoin_eq_top (S.exists_multiple_of_eigenvalue_mem T)).represents_ultralimit_scalar_action γ := ⟨_, by
    rw [← (SubmoduleLimitModel.limit_model_initial_term (IsTerm.submodule_limit_of_lift h)).2,
      S.exists_adic_ultraproduct_field.filter_value_congr ((RealScaleEstimates.eventually_one_le_scale_1 S).mono fun i hi => compatible_ideal_term T hi),
      (S.exists_adic_ultraproduct_field.ultralimit_scalar_action (S.exists_adic_ultraproduct_field.residual_independence_ultralimit T).1 (tendsto_ultrafilter_of_bounded_1 R.U (C := 1) ?_)).2,
      (S.exists_adic_ultraproduct_field.residual_independence_ultralimit T).2]
    filter_upwards [RealScaleEstimates.eventually_one_le_scale_1 S] with i hi
    rw [abs_neg, abs_div, abs_of_nonneg (sub_add_mem_lattice_of_weierstrass_eq T i).1, Nat.abs_cast, div_le_one (by linarith)]
    exact (sub_add_mem_lattice_of_weierstrass_eq T i).2⟩
  rw [← Mri_100.scalar_action_preserves_valuation prime_measure_mass_one _ γ, ← e, Mri_100.exists_maximal_ideal_of_valuation, initial_term_projection_zero, neg_zero, Mri_100.scalar_action_zero]
theorem IsTerm.initial_term_residual_independence (h : S.IsTerm T) (x : S.X) :
    MetricConeWithPairing.matrix_family_bilinear_form (S.is_algebraic_of_mem_adjoin_1 T) x = MetricCone.matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.exists_multiple_of_eigenvalue_mem T)) (S.exists_map_of_aeval_eq_zero_iff x) := by
  rw [← (initial_map_preserves_cone_pairing (S := S)).matrix_family_bilinear_form, IsTerm.initial_term_lift_eq h, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.pairing_translate_left, initial_term_projection_zero, mul_zero,
    add_zero]
theorem IsTerm.dist_lift_le_indicator_dist (h : S.IsTerm T) (h' : S.IsTerm T') :
    dist (S.is_algebraic_of_mem_adjoin_1 T) (S.is_algebraic_of_mem_adjoin_1 T') ^ 2 ≤ is_term_conditional_prod (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') := by
  rw [← (initial_map_preserves_cone_pairing (S := S)).finite_place_discrepancy, IsTerm.initial_term_lift_eq h, IsTerm.initial_term_lift_eq h', ← Mri_100.dist_sq_eq_controlled_product]
  exact pow_le_pow_left₀ dist_nonneg (Mri_100.dist_normalize_le_of_zero (prime_measure_mass_one (S := S)) _ _) 2
private theorem valuation_data_sum {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) : u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  have e : ∀ (a b : Mri_100 L) (c : ℝ), a ⊞₂ b.represents_ultralimit_scalar_action c = (a ⊞₂ b).represents_ultralimit_scalar_action c := fun a b c => by
    rw [MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm]
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, e, Mri_100.shift_shift_1, Mri_100.filtration_sum_projection]
  congr 1
  ring
theorem IsTerm.lattice_sum_eq_join_meet (h : S.IsTerm T) (h' : S.IsTerm T') :
    (S.is_algebraic_of_mem_adjoin_1 T ⊞ S.is_algebraic_of_mem_adjoin_1 T' : S.X) = S.is_algebraic_of_mem_adjoin_1 (T ⊔ T') ⊞ S.is_algebraic_of_mem_adjoin_1 (T ⊓ T') := by
  refine initial_term_embedding_injective ?_
  rw [(initial_map_preserves_cone_pairing (S := S)).box, (initial_map_preserves_cone_pairing (S := S)).box, IsTerm.initial_term_lift_eq h, IsTerm.initial_term_lift_eq h',
    IsTerm.initial_term_lift_eq (h.ana_100 h'), IsTerm.initial_term_lift_eq (h.log_quadratic_bound h'), valuation_data_sum, valuation_data_sum, S.submodule_transfer_sup, S.class_inf,
    Mri_100.residual_rank_join_meet_identity]
end ResidueDerivationData
end Ari_102.number_field_zeta_condition
