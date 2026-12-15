module
public import P.ThetaLevelEq_M18766
public import P.ArithmeticCompatibilityOfThreeComparis_M91655
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.PairingTopEq_M03773
public import P.NormKroneckerEqMul_M07387
public import P.ResidueWeightEqSucc_M71103
public import P.ResidueMapPreservesInvariants_M93060
public import P.PolynomialExpressionBoundMapOfMonomial_M76271
public import P.RatioMultiplierMono_M87874

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

theorem integrable_matrix_family {L : Type} [CompleteValuedLattice L] (x : Mri_100 L) :
    LipschitzWith (Real.toNNReal (isi_100 x)) fun y : Mri_100 L => matrix_family_bilinear_form x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (matrix_norm_nonneg x)]
  exact pairing_sub_profile_bound x y y'

theorem projective_representative_ne_zero_2 {K : Type} [Field K] (s : OnePoint K) : weighted_atlas_transform.field_range_le_of_ratios_generate s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem exists_step_endpoints {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

theorem exists_fin_step {K : Type} [Field K] {N : Fin_101.{0} K} (c : FixedPairDecomposition N) (p : K × K) (a : ℝ) :
    (c.exi_113 p).step a = (c.step a).exi_113 p := by
  show (c.binary_row_image_bound p).adjoint_sub_eq_smul_imaginary_unit.step a = _
  rw [IsCompleteFiltration.step_eq_1]

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem minor_bound_le_rank_multiplier {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) (U : M.Sub Unit) {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) :
    (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).exi_111 ≤ Fin_101.eta_100 (M := R) ((Z.restrict_model 𝔟).exi_113 p ⊓ Z.red U) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  have hc : (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).polynomial_measure_principle := h.log_quadratic_bound (SaturatedSiegelFamilyData.const_condition_and_bound U).1
  obtain ⟨-, hrk, -, -⟩ := Z.model_transform_bounds hc
  have h1 : Z.restrict_model (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)) ≤ Z.restrict_model 𝔟 := Z.restrict_model_mono (SaturatedSiegelFamilyData.quadratic_bound_le_left _ _)
  have h2 : Z.restrict_model (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)) ≤ SaturatedSiegelFamilyData.const (Z.red U) := by
    rw [← Z.restrict_model_const]; exact Z.restrict_model_mono (SaturatedSiegelFamilyData.quadratic_bound_le_right _ _)
  rw [← hrk, ← SaturatedSiegelFamilyData.fiber_rank_eq _ hp]
  apply Fin_101.ratio_multiplier_mono
  exact le_inf (SaturatedSiegelFamilyData.fiber_bound_mono h1 p) ((SaturatedSiegelFamilyData.fiber_bound_mono h2 p).trans (SaturatedSiegelFamilyData.const_fiber _ p).le)

theorem bounded_filtration_of_step_bounds {𝔟 : SaturatedSiegelFamilyData M} (h : 𝔟.polynomial_measure_principle) {q : 𝔽 × 𝔽} (hq : q ≠ 0) {p : prime_field_alg_closure P × prime_field_alg_closure P}
    (hp : p ≠ 0) {y : M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (h_exists_120 : ∀ U ∈ Set.range y.step, Fin_101.eta_100 (M := M) (𝔟.exi_113 q ⊓ U) ≤ (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).exi_111 + ε) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 q)) y ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((Z.restrict_model 𝔟).exi_113 p)) (Z.map_105 y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := Z.model_transform_bounds h
  have com_102 : val (𝔟.exi_113 q) = val ((Z.restrict_model 𝔟).exi_113 p) := by
    rw [Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, SaturatedSiegelFamilyData.fiber_rank_eq _ hq, SaturatedSiegelFamilyData.fiber_rank_eq _ hp, hrk]
  have hf := Mri_100.IntegrableFunctions_2.integrable_meet_step_sub (𝔟.exi_113 q) y
  have hg := Mri_100.IntegrableFunctions_2.integrable_meet_step_sub ((Z.restrict_model 𝔟).exi_113 p) (Z.map_105 y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ b, (val (𝔟.exi_113 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.exi_113 q) else 0) ≤
      (val ((Z.restrict_model 𝔟).exi_113 p ⊓ (Z.map_105 y).step b) - if b ≤ 0 then val ((Z.restrict_model 𝔟).exi_113 p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    rw [Z.map_to_residue_field_step, com_102]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, Z.red_top, inf_top_eq, inf_top_eq, com_102, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, Z.reduction_bot_1, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [Fin_101.val_eq_ratio_multiplier, Fin_101.bottom_weight_eq_zero]
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := h_exists_120 (y.step b) ⟨b, rfl⟩
        have h2 := Z.minor_bound_le_rank_multiplier h (y.step b) hp
        simp only [Fin_101.val_eq_ratio_multiplier]
        linarith
  rw [Mri_100.IntegrableFunctions_2.step_pairing_eq_integral, Mri_100.IntegrableFunctions_2.step_pairing_eq_integral]
  calc ∫ b, (val (𝔟.exi_113 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.exi_113 q) else 0)
      ≤ ∫ b, ((val ((Z.restrict_model 𝔟).exi_113 p ⊓ (Z.map_105 y).step b) -
          if b ≤ 0 then val ((Z.restrict_model 𝔟).exi_113 p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem residue_pair_map_comparison {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) {y : M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (Z.residue_pair_value_2 D.exi_107 p) (Z.map_105 y) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := exists_step_endpoints hy
  obtain ⟨a₀, ha₀⟩ := D.exi_107.low
  obtain ⟨a₁, ha₁⟩ := D.exi_107.high
  have htop : ∀ a ≤ a₀, D.exi_107.step a = SaturatedSiegelFamilyData.const ⊤ := fun a ha =>
    le_antisymm (SaturatedSiegelFamilyData.model_le_const_top _) (ha₀ ▸ D.exi_107.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.exi_107.step a = SaturatedSiegelFamilyData.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.exi_107.anti ha) (SaturatedSiegelFamilyData.const_bot_le _)
  set padic_matrix_set_transform := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set local_bracket_compatibility := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have h_le_8262 : 0 ≤ local_bracket_compatibility := ENNReal.toReal_nonneg
  have h_le_5319 : 0 ≤ padic_matrix_set_transform := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (local_bracket_compatibility * padic_matrix_set_transform + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have exi_115 : ∀ᶠ s : OnePoint 𝔽 in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.exi_107.step, ∀ U ∈ Set.range y.step,
      Fin_101.eta_100 (M := M) (𝔟.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s) ⊓ U) ≤ (𝔟.log_quadratic_bound (SaturatedSiegelFamilyData.const U)).exi_111 + ε := by
    rw [Filter.eventually_all_finite D.exi_107.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := SaturatedSiegelFamilyData.tendsto_inf_1 (D.exi_107.deg a) (SaturatedSiegelFamilyData.const_condition_and_bound U).1
    simp only [SaturatedSiegelFamilyData.const_fiber] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  have : Infinite (OnePoint 𝔽) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := exi_115.exists
  have hps := projective_representative_ne_zero_2 s
  have h_loc_21451 : (Z.map_105 y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := (Z.residue_map_preserves_invariants y).1
  have hf := Mri_100.IntegrableFunctions_2.integrable_centered_weighted_tail (D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s)) y
  have hg := Mri_100.IntegrableFunctions_2.integrable_centered_weighted_tail (Z.residue_pair_value_2 D.exi_107 p) (Z.map_105 y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => padic_matrix_set_transform * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s)).step a)) y - if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) ≤
      (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((Z.residue_pair_value_2 D.exi_107 p).step a)) (Z.map_105 y) - if a ≤ 0 then (Z.map_105 y).mul_volume_ball_le_lintegral_of_circle_average else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => padic_matrix_set_transform * ε) a := by
    intro a
    have hr : (Z.residue_pair_value_2 D.exi_107 p).step a = (Z.restrict_model (D.exi_107.step a)).exi_113 p := exists_fin_step _ p a
    rw [exists_fin_step, hr, h_loc_21451]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, SaturatedSiegelFamilyData.const_fiber, Z.restrict_model_const, Z.red_top, SaturatedSiegelFamilyData.const_fiber, Set.indicator_of_notMem hnot,
        Mri_100.IntegrableFunctions_2.pairing_top_eq, Mri_100.IntegrableFunctions_2.pairing_top_eq, h_loc_21451]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, SaturatedSiegelFamilyData.const_fiber, Z.restrict_model_const, Z.reduction_bot_1, SaturatedSiegelFamilyData.const_fiber, Set.indicator_of_notMem hnot,
          Mri_100.residual_bot, Mri_100.residual_bot, bilinear_form_zero_left, bilinear_form_zero_left]
        simp
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := Z.bounded_filtration_of_step_bounds (D.exi_107.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have h_loc_3471 : matrix_family_bilinear_form (D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s)) y ≤ matrix_family_bilinear_form (Z.residue_pair_value_2 D.exi_107 p) (Z.map_105 y) + local_bracket_compatibility * (padic_matrix_set_transform * ε) := by
    rw [Mri_100.IntegrableFunctions_2.integrable_and_pairing_eq_integral, Mri_100.IntegrableFunctions_2.integrable_and_pairing_eq_integral (Z.residue_pair_value_2 D.exi_107 p)]
    calc _ ≤ ∫ a, ((matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((Z.residue_pair_value_2 D.exi_107 p).step a)) (Z.map_105 y) -
            if a ≤ 0 then (Z.map_105 y).mul_volume_ball_le_lintegral_of_circle_average else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => padic_matrix_set_transform * ε) a) :=
          MeasureTheory.integral_mono hf (hg.add hi) exists_ad_nilpotent_eigenvector_of_row_pairings
      _ = _ := by
          rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
          simp [MeasureTheory.Measure.real, smul_eq_mul, local_bracket_compatibility]
  have h_loc_18716 : local_bracket_compatibility * (padic_matrix_set_transform * ε) ≤ δ := by
    have : local_bracket_compatibility * (padic_matrix_set_transform * ε) = δ * (local_bracket_compatibility * padic_matrix_set_transform / (local_bracket_compatibility * padic_matrix_set_transform + 1)) := by
      simp only [ε]; field_simp
    rw [this]
    have : local_bracket_compatibility * padic_matrix_set_transform / (local_bracket_compatibility * padic_matrix_set_transform + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  calc ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s)) y := weighted_atlas_transform.localized_indicator_weight_sub_eq D (weighted_atlas_transform.field_range_le_of_ratios_generate s) hps y
    _ ≤ _ := h_loc_3471
    _ ≤ _ := by linarith

theorem residue_pair_value_estimate {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) {p : prime_field_alg_closure P × prime_field_alg_closure P} (hp : p ≠ 0) (y : M.F) :
    ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (Z.residue_pair_value_2 D.exi_107 p) (Z.map_105 y) := by
  have h_loc_10644 : LipschitzWith 1 Z.map_105 :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using Z.dist_residue_map_le_1 y z
  have hL : Continuous fun y : M.F => ∑ v, matrix_family_bilinear_form (D.z v) y :=
    continuous_finsetSum _ fun v _ => (integrable_matrix_family (D.z v)).continuous
  have hR : Continuous fun y : M.F => matrix_family_bilinear_form (Z.residue_pair_value_2 D.exi_107 p) (Z.map_105 y) :=
    (integrable_matrix_family _).continuous.comp h_loc_10644.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (Z.residue_pair_value_2 D.exi_107 p) (Z.map_105 y)} :=
    fun y hy => Z.residue_pair_map_comparison D hp hy
  have szp_100 := (Mri_100.dense_finite_range_steps.mono hsub).closure_eq
  rw [hC.closure_eq] at szp_100
  have hy : y ∈ {y : M.F | ∑ v, matrix_family_bilinear_form (D.z v) y ≤ matrix_family_bilinear_form (Z.residue_pair_value_2 D.exi_107 p) (Z.map_105 y)} := by
    rw [szp_100]; exact Set.mem_univ y
  exact hy

end GradedCoefficientSystem

end com_125.Field
