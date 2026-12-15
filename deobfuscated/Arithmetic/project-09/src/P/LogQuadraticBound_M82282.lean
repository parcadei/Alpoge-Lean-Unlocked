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
  have : Fact (K ≤ T) := ⟨h⟩
  have le : exists_residue_specialization K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [const_step_eq_top ha]; exact le_top
    · rw [const_step_eq_bot_of_lt ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := projection_coloring_mono le
  rwa [specialization_value_eq_pairing_sub, average_const_1] at mean

theorem bilinear_difference_lower_bound (h : K ≤ T) (hc : T ≤ x.step c) : c * (val T - val K) ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top K) x := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : const c ≤ exists_residue_specialization K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [const_step_eq_top ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [const_step_eq_bot_of_lt ha]; exact bot_le
  have mean := projection_coloring_mono le
  rwa [specialization_value_eq_pairing_sub, average_const_1] at mean

private theorem step_inf_le_sup_inf_steps (T K : L) {a b : ℝ} (h : b ≤ a) :
    (algebraic_independent_of_adjoin_eq_top T).step a ⊓ (algebraic_independent_of_adjoin_eq_top K).step b ≤ (algebraic_independent_of_adjoin_eq_top (T ⊔ K)).step a ⊓ (algebraic_independent_of_adjoin_eq_top (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((algebraic_independent_of_adjoin_eq_top T).anti h)).trans ?_)
  · simp only [single_step_apply]
    split_ifs <;> simp
  · simp only [single_step_apply]
    split_ifs <;> simp

theorem residual_rank_join_meet_identity (T K : L) : algebraic_independent_of_adjoin_eq_top T ⊞₂ algebraic_independent_of_adjoin_eq_top K = algebraic_independent_of_adjoin_eq_top (T ⊔ K) ⊞₂ algebraic_independent_of_adjoin_eq_top (T ⊓ K) := by
  refine eq_of_le_of_reverse_weight_le (fun c => ?_) ?_
  · rw [sum_step_eq_finset_sup, sum_step_eq_finset_sup]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (step_inf_le_sup_inf_steps T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact step_inf_le_sup_inf_steps K T h
  · simp only [filtration_sum_projection, residual_total_eq_val, Con_101.sym_101, le_refl]

theorem inf_step_le_sum_step (x y : Mri_100 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  inf_step_le_sum_step_1 x y a b

end Ari_102.Mri_100

namespace Ari_102.number_field_zeta_condition
open MetricCone Con_101

namespace ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.IteratedIdealBounds}

theorem prime_measure_mass_one : Ari_102.paired_integrals_eq_diagonal S.prime_measure_space = 1 :=
  tendsto_nhds_unique S.exists_adic_ultraproduct_field.tendsto_scaled_residue_pairing (by simpa only [RealScaleEstimates.pairing_singleton_eq_integral] using tendsto_const_nhds)

private theorem dist_rescaled_coordinates (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.compatible_add_and_sub y i) (S.compatible_add_and_sub y' i) = dist (y i) (y' i) / S.lam i := by
  rw [compatible_add_and_sub, compatible_add_and_sub, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem pairing_compatible_sequences (y y' : ℕ → S.A.M.F) (i : ℕ) :
    MetricCone.matrix_family_bilinear_form (S.compatible_add_and_sub y i) (S.compatible_add_and_sub y' i) = MetricCone.matrix_family_bilinear_form (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [compatible_add_and_sub, compatible_add_and_sub, bilinear_form_smul_left, matrix_family_bilinear_form_smul_right, NNReal.coe_inv, NNReal.coe_natCast]
  ring

private theorem scaled_coordinate_eq_div (y : ℕ → S.A.M.F) (i : ℕ) : (S.compatible_add_and_sub y i).mul_volume_ball_le_lintegral_of_circle_average = (y i).mul_volume_ball_le_lintegral_of_circle_average / S.lam i := by
  rw [compatible_add_and_sub, Mri_100.residue_weight_eq_succ, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem scaled_step_of_one_le (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.compatible_add_and_sub y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [compatible_add_and_sub, Mri_100.smul_step_bounds ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]

private theorem scaling_preserves_ultrafilter_condition {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    Mri_100.ultrafilter_family_condition R.U (S.compatible_add_and_sub y) := by
  refine .complete_filtration_of_local_constancy (a + 1) ?_
  filter_upwards [h, S.eventually_one_le_scale_1] with i hi h₁
  refine ((hi.exists_computable_growth_exponent.smul _).mono ?_).truncate_normalized_eq
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

private theorem SubmoduleLimitModel.small_range_measure_transfer (h : S.SubmoduleLimitModel y x.1) : Mri_100.ultrafilter_family_condition R.U (S.compatible_add_and_sub y) := by
  refine .limit_model_of_dist_div_tendsto_zero fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, scaled_pair_sum⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.compatible_add_and_sub y', scaling_preserves_ultrafilter_condition scaled_pair_sum, ?_⟩
  simp only [dist_rescaled_coordinates]
  exact (h.tendsto_dist_lift rep).eventually_le_const close

theorem SubmoduleLimitModel.limit_model_initial_term (h : S.SubmoduleLimitModel y x.1) : Mri_100.ultrafilter_family_condition R.U (S.compatible_add_and_sub y) ∧ S.exists_adic_ultraproduct_field.uniform_bound_of_projective_generators (S.compatible_add_and_sub y) = S.exists_map_of_aeval_eq_zero_iff x := by
  refine ⟨h.small_range_measure_transfer, dist_eq_zero.1 ?_⟩
  have lim := S.exists_adic_ultraproduct_field.tendsto_dist_lift h.small_range_measure_transfer (SubmoduleLimitModel.small_range_measure_transfer (S.rep_limit_model x))
  simp only [dist_rescaled_coordinates] at lim
  exact (tendsto_nhds_unique lim (h.tendsto_dist_lift (S.rep_limit_model x))).trans (dist_self _)

theorem initial_map_preserves_cone_pairing : PreservesConePairing S.exists_map_of_aeval_eq_zero_iff := by
  refine ⟨fun x z => ?_⟩
  have lim := S.exists_adic_ultraproduct_field.tendsto_bilinear_form_1 (SubmoduleLimitModel.small_range_measure_transfer (S.rep_limit_model x)) (SubmoduleLimitModel.small_range_measure_transfer (S.rep_limit_model z))
  simp only [pairing_compatible_sequences] at lim
  exact tendsto_nhds_unique lim (SubmoduleLimitModel.tendsto_bilinear_form_1 (S.rep_limit_model x) (S.rep_limit_model z))

theorem initial_term_projection_zero (x : S.X) : (S.exists_map_of_aeval_eq_zero_iff x).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have lim := S.exists_adic_ultraproduct_field.tendsto_projective_generators (SubmoduleLimitModel.small_range_measure_transfer (S.rep_limit_model x))
  simp only [scaled_coordinate_eq_div] at lim
  exact tendsto_nhds_unique lim (S.rep_limit_model x).1.mean.tendsto_div_nhds_zero

theorem initial_term_embedding_injective : Function.Injective S.exists_map_of_aeval_eq_zero_iff := fun x z h =>
  dist_eq_zero.1 (by rw [← initial_map_preserves_cone_pairing.finite_place_discrepancy, h, dist_self])

private theorem witt_list_bound_mono (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.exists_multiple_of_eigenvalue_mem T ≤ S.exists_multiple_of_eigenvalue_mem T' :=
  S.exists_adic_ultraproduct_field.class_le_iff_rel_tendsto_zero.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (ree_100 hi).symm))

theorem SubmoduleLimitModel.step_le_initial_term (h : S.SubmoduleLimitModel y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.exists_multiple_of_eigenvalue_mem (fun i => (y i).step (b i)) ≤ (S.exists_map_of_aeval_eq_zero_iff x).step β := by
  rw [← h.limit_model_initial_term.2, S.exists_adic_ultraproduct_field.ultrafilter_step h.small_range_measure_transfer]
  refine le_iInf₂ fun c hc => witt_list_bound_mono ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.eventually_one_le_scale_1] with i hi h₁
  rw [scaled_step_of_one_le y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)

theorem SubmoduleLimitModel.filtration_step_le_component_sum (h : S.SubmoduleLimitModel y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.exists_map_of_aeval_eq_zero_iff x).step β ≤ S.exists_multiple_of_eigenvalue_mem fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.limit_model_initial_term.2, S.exists_adic_ultraproduct_field.ultrafilter_step h.small_range_measure_transfer]
  refine (iInf₂_le c hc').trans (witt_list_bound_mono ?_)
  filter_upwards [hb.eventually_le_const hc, S.eventually_one_le_scale_1] with i hi h₁
  rw [scaled_step_of_one_le y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)

private theorem eventually_le_scale_mul (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.tendsto_lambda_at_top.atTop_mul_atTop₀ UltrafilterScale.index_tendsto_at_top).eventually_ge_atTop c

private theorem IsTerm.eventually_degree_sup_inf_lower_bound (h : S.IsTerm T) (h' : S.IsTerm T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', eventually_le_scale_mul (S := S) 4] with i hi hi' four
  have main := S.d.generated_sup_and_bound (h.word i) (h'.word i)
  have local_derivation_defect : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_local_discrepancy ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith

theorem IsTerm.ana_100 (h : S.IsTerm T) (h' : S.IsTerm T') : S.IsTerm (T ⊔ T') :=
  ⟨fun i => DenseRationalPlaceSystem.generated_sublattice_sup (h.word i) (h'.word i), (h.eventually_degree_sup_inf_lower_bound h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (DenseRationalPlaceSystem.generated_sublattice_inf (h.word i) (h'.word i))))⟩

theorem IsTerm.log_quadratic_bound (h : S.IsTerm T) (h' : S.IsTerm T') : S.IsTerm (T ⊓ T') :=
  ⟨fun i => DenseRationalPlaceSystem.generated_sublattice_inf (h.word i) (h'.word i), (h.eventually_degree_sup_inf_lower_bound h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (DenseRationalPlaceSystem.generated_sublattice_sup (h.word i) (h'.word i))))⟩

private theorem IsTerm.eventually_abs_degree_le (h : S.IsTerm T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith

theorem IsTerm.tendsto_normalized_degree (h : S.IsTerm T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.coefficient_bound_of_algebraic_independence T)) := by
  obtain ⟨C, hC⟩ := h.eventually_abs_degree_le
  refine tendsto_ultrafilter_of_bounded_1 R.U (C := C) ?_
  filter_upwards [hC, eventually_le_scale_mul (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]

private theorem subspace_filtration_bound (U : S.A.M.Sub Unit) : weighted_atlas_transform.is_bounded_integral_filtration (Mri_100.algebraic_independent_of_adjoin_eq_top U) 1 := by
  refine ⟨fun a => ?_, Mri_100.step_eq_top_of_nonpos U (by simp), Mri_100.step_eq_bot_of_one_lt U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [Mri_100.single_step_apply, low, high]

private theorem sub_add_mem_lattice_of_weierstrass_eq (T : S.IteratedIdealBounds) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * Fin_101.eta_100 (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ Fin_101.eta_100 (T i) := CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (T i)
  have h₁ : Fin_101.eta_100 (T i) ≤ 1 := (CompleteValuedLattice.val_le_total (T i)).trans_eq (RealScaleEstimates.pairing_singleton_eq_integral S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩

theorem ideal_term_bounded (T : S.IteratedIdealBounds) (i : ℕ) : weighted_atlas_transform.is_bounded_integral_filtration (S.ideal_bound_term T i) (S.lam i) := by
  have scaled_pair_sum := (subspace_filtration_bound (T i)).smul (S.lam i)
  have shift := sub_add_mem_lattice_of_weierstrass_eq T i
  refine ⟨?_, ?_, scaled_pair_sum.exists_computable_growth_exponent.high _ ?_⟩
  · simpa only [ideal_bound_term, Int.cast_neg] using (scaled_pair_sum.represents_ultralimit_scalar_action (-⌊(S.lam i : ℝ) * Fin_101.eta_100 (T i)⌋)).1
  · rw [ideal_bound_term, Mri_100.shift_step, Mri_100.smul_eq_left_mul_matrix, Mri_100.unitriangular_reduction_step]
    split_ifs
    · exact Mri_100.const_step_eq_top (by linarith [shift.2])
    · exact Mri_100.step_eq_top_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]

private theorem scaling_multiplier_identity (T : S.IteratedIdealBounds) (i : ℕ) : (S.ideal_bound_term T i).mul_volume_ball_le_lintegral_of_circle_average = Int.fract (S.lam i * Fin_101.eta_100 (T i)) := by
  rw [ideal_bound_term, Mri_100.first_moment_translate, Mri_100.residue_weight_eq_succ, Mri_100.residual_total_eq_val, RealScaleEstimates.pairing_singleton_eq_integral, Int.fract, Fin_101.val_eq_ratio_multiplier,
    NNReal.coe_natCast]
  ring

private theorem ideal_bound_term_degree (T : S.IteratedIdealBounds) (i : ℕ) : S.d.D (S.ideal_bound_term T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [ideal_bound_term, S.d.density_shift_smul, S.d.residual_rank_eq_neg, NNReal.coe_natCast, mul_neg]

private theorem IsTerm.small_range_ideal_term (h : S.IsTerm T) : S.SmallRangeSequence (S.ideal_bound_term T) := by
  refine ⟨fun i => ((DenseRationalPlaceSystem.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top (h.word i)).smul _).represents_ultralimit_scalar_action _, ⟨S.lam, ideal_term_bounded T, RealScaleEstimates.lambda_is_big_o_tenth S⟩,
    RealScaleEstimates.little_o_of_div_tendsto_zero S (RealScaleEstimates.tendsto_div_scale_of_bounded S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [scaling_multiplier_identity, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.eventually_abs_degree_le
    refine .of_bound C ?_
    filter_upwards [hC, RealScaleEstimates.weight_pos_and_ratio_ge S] with i hi pos
    rw [ideal_bound_term_degree, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)

theorem IsTerm.submodule_limit_of_lift (h : S.IsTerm T) : S.SubmoduleLimitModel (S.ideal_bound_term T) (S.is_algebraic_of_mem_adjoin_1 T).1 := by
  obtain ⟨w, hw⟩ := h.small_range_ideal_term.differential_cover_transform ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (ideal_term_bounded T i).exists_computable_growth_exponent.exists_uniform_weight_power_bound (Nat.cast_nonneg _) (RealScaleEstimates.pairing_singleton_eq_integral S.A).le⟩
  have bdd : w ∈ S.DifferentialComparisonFamily 1 := ⟨_, hw, .of_forall fun i => by simpa using ideal_term_bounded T i⟩
  have ex : ∃ x : S.X, S.SubmoduleLimitModel (S.ideal_bound_term T) x.1 := ⟨⟨w, DifferentialComparisonFamily.inertia_action_of_finite_order bdd⟩, hw⟩
  rw [is_algebraic_of_mem_adjoin_1, dite_eq_left ex]
  exact ex.choose_spec

theorem IsTerm.height_ideal_term (h : S.IsTerm T) : S.ht (S.ideal_bound_term T) = -S.coefficient_bound_of_algebraic_independence T := by
  refine filter_value_eq_of_corner_bounds (h.tendsto_normalized_degree.neg.congr' ?_)
  filter_upwards [S.eventually_one_le_scale_1] with i h₁
  rw [ideal_bound_term_degree, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]

theorem IsTerm.lift_weight_le_neg_coefficient_bound (h : S.IsTerm T) : S.D (S.is_algebraic_of_mem_adjoin_1 T) ≤ -S.coefficient_bound_of_algebraic_independence T := (S.degree_le_height_of_limit_model h.submodule_limit_of_lift).trans_eq h.height_ideal_term

private theorem compatible_ideal_term (T : S.IteratedIdealBounds) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.compatible_add_and_sub (S.ideal_bound_term T) i =
    (Mri_100.algebraic_independent_of_adjoin_eq_top (T i)).represents_ultralimit_scalar_action (-(((⌊(S.lam i : ℝ) * Fin_101.eta_100 (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine Mri_100.ext (funext fun a => ?_)
  rw [scaled_step_of_one_le _ hi, ideal_bound_term, Mri_100.shift_step, Mri_100.shift_step, Mri_100.smul_step_bounds ne, NNReal.coe_natCast]
  congr 1
  field_simp

private theorem tendsto_div_zpow_translate (T : S.IteratedIdealBounds) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * Fin_101.eta_100 (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.exists_multiple_of_eigenvalue_mem T))) := by
  have small := RealScaleEstimates.tendsto_div_scale_of_bounded S (f := fun i => Int.fract (S.lam i * Fin_101.eta_100 (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.exists_adic_ultraproduct_field.tendsto_val_of_error_tendsto_zero T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.eventually_one_le_scale_1] with i h₁
  rw [Int.fract, Fin_101.val_eq_ratio_multiplier]
  field_simp
  ring

theorem IsTerm.initial_term_lift_eq (h : S.IsTerm T) : S.exists_map_of_aeval_eq_zero_iff (S.is_algebraic_of_mem_adjoin_1 T) = (Mri_100.algebraic_independent_of_adjoin_eq_top (S.exists_multiple_of_eigenvalue_mem T)).exists_maximal_ideal_of_valuation := by
  rw [← h.submodule_limit_of_lift.limit_model_initial_term.2, S.exists_adic_ultraproduct_field.filter_value_congr (S.eventually_one_le_scale_1.mono fun _ => compatible_ideal_term T),
    (S.exists_adic_ultraproduct_field.ultralimit_scalar_action (S.exists_adic_ultraproduct_field.residual_independence_ultralimit T).1 (tendsto_div_zpow_translate T).neg).2, (S.exists_adic_ultraproduct_field.residual_independence_ultralimit T).2, Mri_100.exists_maximal_ideal_of_valuation,
    Mri_100.residual_total_eq_val]

theorem IsTerm.initial_term_residual_independence (h : S.IsTerm T) (x : S.X) : MetricConeWithPairing.matrix_family_bilinear_form (S.is_algebraic_of_mem_adjoin_1 T) x = MetricCone.matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S.exists_multiple_of_eigenvalue_mem T)) (S.exists_map_of_aeval_eq_zero_iff x) := by
  rw [← initial_map_preserves_cone_pairing.matrix_family_bilinear_form, h.initial_term_lift_eq, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.pairing_translate_left, initial_term_projection_zero, mul_zero, add_zero]

theorem IsTerm.dist_lift_le_indicator_dist (h : S.IsTerm T) (h' : S.IsTerm T') : dist (S.is_algebraic_of_mem_adjoin_1 T) (S.is_algebraic_of_mem_adjoin_1 T') ^ 2 ≤ is_term_conditional_prod (S.exists_multiple_of_eigenvalue_mem T) (S.exists_multiple_of_eigenvalue_mem T') := by
  rw [← initial_map_preserves_cone_pairing.finite_place_discrepancy, h.initial_term_lift_eq, h'.initial_term_lift_eq, ← Mri_100.dist_sq_eq_controlled_product]
  exact pow_le_pow_left₀ dist_nonneg (Mri_100.dist_normalize_le_of_zero prime_measure_mass_one _ _) 2

private theorem valuation_data_sum {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) : u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

theorem IsTerm.lattice_sum_eq_join_meet (h : S.IsTerm T) (h' : S.IsTerm T') :
    (S.is_algebraic_of_mem_adjoin_1 T ⊞ S.is_algebraic_of_mem_adjoin_1 T' : S.X) = S.is_algebraic_of_mem_adjoin_1 (T ⊔ T') ⊞ S.is_algebraic_of_mem_adjoin_1 (T ⊓ T') := by
  refine initial_term_embedding_injective ?_
  rw [initial_map_preserves_cone_pairing.box, initial_map_preserves_cone_pairing.box, h.initial_term_lift_eq, h'.initial_term_lift_eq, (h.ana_100 h').initial_term_lift_eq, (h.log_quadratic_bound h').initial_term_lift_eq, valuation_data_sum, valuation_data_sum,
    S.submodule_transfer_sup, S.class_inf, Mri_100.residual_rank_join_meet_identity]

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
