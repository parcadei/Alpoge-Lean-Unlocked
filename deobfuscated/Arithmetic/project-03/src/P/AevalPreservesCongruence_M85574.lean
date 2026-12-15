module

public import P.SmallRangeSequence_M63347
public import P.TendstoFstUltrafilter_M98904
import P.PairingSingletonEqIntegral_M11882
import P.EventuallyOneLeScale_M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone RealScaleEstimates
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
abbrev root_coroot_span := Ari_102.number_field_zeta_condition.root_coroot_span R S.lam S.A
abbrev SmallRangeSequence := Ari_102.number_field_zeta_condition.SmallRangeSequence S.d R S.lam
abbrev SubmoduleLimitModel := Ari_102.number_field_zeta_condition.SubmoduleLimitModel S.d R S.lam
abbrev DifferentialComparisonFamily := Ari_102.number_field_zeta_condition.DifferentialComparisonFamily S.d R S.lam
abbrev SublatticeShiftAndTailConditions := Ari_102.number_field_zeta_condition.SublatticeShiftAndTailConditions S.d R S.lam
abbrev prime_measure_value := Ari_102.number_field_zeta_condition.prime_measure_value S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := exists_pointwise_ultrafilter_limit R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem lipschitz_smul (g : ProjectiveVarieties_1) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toNormalizedMeasureAction.isometry_configuration_permutation (g i)).lipschitzWith
theorem eventually_bounded_scaled_displacement (g : ProjectiveVarieties_1) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.eventually_bounded_scaled_displacement, dist_self, mul_zero]⟩
def projective_action (g : ProjectiveVarieties_1) : S.root_coroot_span → S.root_coroot_span := (pointed_metric_ultralimit.exists_hom_of_period_map (fun i y => g i • y) 1 (S.lipschitz_smul g) (S.eventually_bounded_scaled_displacement g)).choose
theorem lipschitz_scaled_projection (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation :=
  .of_dist_le_mul fun y z => (Mri_100.dist_normalize_le_of_zero (pairing_singleton_eq_integral S.A) _ _).trans ((Mri_100.lipschitz_scaled_projection _).dist_le_mul y z)
theorem eventually_bounded_scaled_estimate (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [RealScaleEstimates.eventually_bounded_scaled_estimate, Mri_100.valuation_zero_2, dist_self, mul_zero]⟩
def root_span_scale (a : ℝ≥0) : S.root_coroot_span → S.root_coroot_span :=
  (pointed_metric_ultralimit.exists_hom_of_period_map (fun i y => (y.prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation) 1 (S.lipschitz_scaled_projection a) (S.eventually_bounded_scaled_estimate a)).choose

private abbrev FermionicVacuumRelations := BoundedScaledSequence R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem projective_action_lipschitz (g : ProjectiveVarieties_1) : LipschitzWith 1 (S.projective_action g) :=
  (pointed_metric_ultralimit.exists_hom_of_period_map _ 1 (S.lipschitz_smul g) (S.eventually_bounded_scaled_displacement g)).choose_spec.1

private def FermionicVacuumRelations.map {S : ResidueDerivationData R} (f : ℕ → S.A.M.F → S.A.M.F) (exists_eval_growth_lipschitz : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.FermionicVacuumRelations) : S.FermionicVacuumRelations :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (exists_eval_growth_lipschitz i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
private def FermionicVacuumRelations.aeval_preserves_congruence {S : ResidueDerivationData R} (g : ProjectiveVarieties_1) : S.FermionicVacuumRelations → S.FermionicVacuumRelations :=
  FermionicVacuumRelations.map (fun i y => g i • y) (S.lipschitz_smul g) fun i => S.A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement (g i)
private def FermionicVacuumRelations.prime_weight_bound_of_uniform_estimate {S : ResidueDerivationData R} (a : ℝ≥0) : S.FermionicVacuumRelations → S.FermionicVacuumRelations :=
  FermionicVacuumRelations.map (fun i y => (y.prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation) (S.lipschitz_scaled_projection a) fun i => by rw [RealScaleEstimates.eventually_bounded_scaled_estimate, Mri_100.valuation_zero_2]

private theorem action_mk (g : ProjectiveVarieties_1) (p : S.FermionicVacuumRelations) : S.projective_action g (pointed_metric_ultralimit.mk p) = pointed_metric_ultralimit.mk (p.aeval_preserves_congruence g) :=
  (pointed_metric_ultralimit.exists_hom_of_period_map _ 1 (S.lipschitz_smul g) (S.eventually_bounded_scaled_displacement g)).choose_spec.2 p _ fun _ => rfl
private theorem ultralimit_map_mk (a : ℝ≥0) (p : S.FermionicVacuumRelations) : S.root_span_scale a (pointed_metric_ultralimit.mk p) = pointed_metric_ultralimit.mk (p.prime_weight_bound_of_uniform_estimate a) :=
  (pointed_metric_ultralimit.exists_hom_of_period_map _ 1 (S.lipschitz_scaled_projection a) (S.eventually_bounded_scaled_estimate a)).choose_spec.2 p _ fun _ => rfl

variable {S} {x z : S.root_coroot_span} {y y' : ℕ → S.A.M.F}
private theorem FermionicVacuumRelations.tendsto_dist_lift (p q : S.FermionicVacuumRelations) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (pointed_metric_ultralimit.mk p) (pointed_metric_ultralimit.mk q))) :=
  (pointed_metric_ultralimit.tendsto_dist_lift p q).congr fun i => abs_inv_mul_eq_div S i _

private theorem FermionicVacuumRelations.rep (p : S.FermionicVacuumRelations) (h : S.SmallRangeSequence y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.SubmoduleLimitModel y (pointed_metric_ultralimit.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, pointed_metric_ultralimit.scheme_with_ideal_mk_congr.2 (e.congr fun i => (abs_inv_mul_eq_div S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [abs_inv_mul_eq_div] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁

private theorem coordinate_size_is_little_o (h : (fun i => (y i).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).mul_volume_ball_le_lintegral_of_circle_average - (y' i).mul_volume_ball_le_lintegral_of_circle_average) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (Mri_100.abs_sub_le_dist_of_normalized (pairing_singleton_eq_integral S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (little_o_of_div_tendsto_zero S e))

private theorem square_corner_bounds_of_eventual_dist_le {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_div_scale_of_bounded S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)

private theorem SmallRangeSequence.height_is_big_o_of_le (h : S.SmallRangeSequence y) (fin : ∀ i, S.A.type_a_weight_parity_condition (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.degree_nonneg_of_rank_zero (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)

theorem SubmoduleLimitModel.tendsto_dist_lift (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact FermionicVacuumRelations.tendsto_dist_lift ⟨y, b⟩ ⟨y', b'⟩
theorem SubmoduleLimitModel.tendsto_bilinear_form_1 (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y' z) :
    Tendsto (fun i => MetricCone.matrix_family_bilinear_form (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (MetricCone.matrix_family_bilinear_form x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (pointed_metric_ultralimit.tendsto_bilinear_form_1 ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
theorem SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit (h : S.SubmoduleLimitModel y x) :
    Tendsto (fun i => MetricCone.isi_100 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.isi_100 x)) ∧
    Tendsto (fun i => MetricCone.isi_100 (y i).exists_maximal_ideal_of_valuation / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.isi_100 x)) ∧
    Tendsto (fun i => dist (y i) (y i).exists_maximal_ideal_of_valuation / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).exists_maximal_ideal_of_valuation / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_normalized_eq_abs_shift (pairing_singleton_eq_integral S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have exists_int_of_linear_tests : Tendsto (fun i => MetricCone.isi_100 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.isi_100 x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (pointed_metric_ultralimit.tendsto_scaled_values_of_submodule_limit ⟨y, b⟩).congr fun i => abs_inv_mul_eq_div S i _
  refine ⟨exists_int_of_linear_tests, exists_int_of_linear_tests.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
theorem SmallRangeSequence.tendsto_height_and_nonneg (h : S.SmallRangeSequence y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := eventually_bounded_normalized_ratio S h.height
  have lim := tendsto_ultrafilter_of_bounded_1 R.U hC
  exact ⟨lim, ge_of_tendsto lim ((weight_pos_and_ratio_ge S).mono fun i hi => div_nonneg (S.d.degree_nonneg_of_rank_zero (h.fin i)) hi.le)⟩
theorem SmallRangeSequence.differential_cover_transform (h : S.SmallRangeSequence y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), MetricCone.isi_100 (y i) ≤ C * S.lam i) :
    ∃ x, S.SubmoduleLimitModel y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, eventually_one_le_scale_1 S] with i hi h₁
  rwa [abs_inv_mul_eq_div, div_le_iff₀ (by linarith)]
theorem SubmoduleLimitModel.limit_model_of_dist_div_tendsto_zero (h : S.SubmoduleLimitModel y x) (h' : S.SmallRangeSequence y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.SubmoduleLimitModel y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact FermionicVacuumRelations.rep ⟨y, b⟩ h' e
theorem eventual_weight_estimate (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.SmallRangeSequence y' ∧ (∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.type_a_weight_parity_condition (y' i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.exists_bounded_local_ideal_expansion, weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.hei_100 (Nat.zero_le _)⟩]
  have sta_101 : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩,
    hm.congr' (sta_101.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (sta_101.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, sta_101⟩
private theorem SmallRangeSequence.pointed_extension_bound (h : S.SmallRangeSequence y) (h' : S.SmallRangeSequence y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.tendsto_height_and_nonneg.1 (h.tendsto_height_and_nonneg.1.const_mul t) ((weight_pos_and_ratio_ge S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)

theorem zero_section_action : S.SubmoduleLimitModel (fun _ => 0) 0 :=
  ⟨⟨fun _ => .exists_bounded_local_ideal_expansion, ⟨fun _ => 0, fun _ => .exists_bounded_local_ideal_expansion, const_is_big_o_tenth_power R _⟩,
    by simpa only [Mri_100.projection_eq_zero_of_galois] using isLittleO_zero _ _,
    by simpa only [S.d.degree_zero_1] using isBigO_zero _ _⟩, _, pointed_metric_ultralimit.zero_eq_mk_zero⟩
private theorem SmallRangeSequence.box (h : S.SmallRangeSequence y) (h' : S.SmallRangeSequence y') :
    S.SmallRangeSequence (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, scaled_pair_sum, hρ⟩ := h.range
  obtain ⟨ρ', extend_pair_index, h_loc_17569⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add h_loc_17569).add (const_is_big_o_tenth_power R _)
  have height_margin_inequality := (sq_is_little_o_scale S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (y i ⊞₂ y' i) ≤
      S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    complexity_sum_le_1 S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((scaled_pair_sum i).hei_100 (by omega))
      ((extend_pair_index i).hei_100 (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.SmallRangeSequence fun i => y i ⊞₂ y' i := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (scaled_pair_sum i).bounded_integral_filtration_add_1 (extend_pair_index i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add h_loc_17569
    · simpa only [Mri_100.filtration_sum_projection] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add height_margin_inequality.isBigO)
      exact (Real.norm_of_nonneg (S.d.degree_nonneg_of_rank_zero (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.tendsto_height_and_nonneg.1.add h'.tendsto_height_and_nonneg.1).add height_margin_inequality.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.tendsto_height_and_nonneg.1 lim ((weight_pos_and_ratio_ge S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem SubmoduleLimitModel.box (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y' z) :
    S.SubmoduleLimitModel (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨h_loc_106, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := pointed_metric_ultralimit.exists_representative_of_quotient_sum (⟨y, b⟩ : S.FermionicVacuumRelations) ⟨y', b'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext e
  exact ⟨⟨(SmallRangeSequence.box adm h_loc_106).1, hw, sum⟩, (SmallRangeSequence.box adm h_loc_106).2⟩
theorem SubmoduleLimitModel.smul (h : S.SubmoduleLimitModel y x) (t : ℝ≥0) : ∃ y', S.SubmoduleLimitModel y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, weighted_atlas_transform.is_bounded_integral_filtration (y i) ρ → weighted_atlas_transform.is_bounded_integral_filtration (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD mab_100 scaled_pair_sum using fun i => exists_nonzero_smul_of_common_image S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    square_corner_bounds_of_eventual_dist_le (.of_forall fun i => (dist_comm _ _).trans_le (mab_100 i))
  have h_loc_106 : S.SmallRangeSequence y' :=
    ⟨fin, ⟨_, fun i => scaled_pair_sum i _ (hy i), ceil_add_is_big_o_tenth_power (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      coordinate_size_is_little_o (by simpa only [Mri_100.residue_weight_eq_succ] using adm.mean.const_mul_left t) e, SmallRangeSequence.height_is_big_o_of_le adm fin hD⟩
  exact ⟨y', FermionicVacuumRelations.rep (pointed_metric_ultralimit.scale_bounded_sequence t ⟨y, b⟩) h_loc_106 e, SmallRangeSequence.pointed_extension_bound adm h_loc_106 hD, mab_100, scaled_pair_sum⟩
theorem SubmoduleLimitModel.aeval_preserves_congruence (h : S.SubmoduleLimitModel y x) (g : ProjectiveVarieties_1) :
    S.SubmoduleLimitModel (fun i => g i • y i) (S.projective_action g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.degree_invariant_of_weight_parity (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).aeval_preserves_congruence _, ⟨ρ, fun i => bounded_filtration_permute (hy i) _, hρ⟩, ?_, ?_⟩, _, S.action_mk g ⟨y, b⟩⟩, ?_⟩
  · simpa only [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.projection_coloring_invariant] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
theorem SubmoduleLimitModel.prime_weight_bound_of_uniform_estimate (h : S.SubmoduleLimitModel y x) (a : ℝ≥0) : ∃ y', S.SubmoduleLimitModel y' (S.root_span_scale a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation) ≤ 3) ∧
    ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD mab_100 scaled_pair_sum using fun i => exists_supported_approximation S.d (adm.fin i) (hy i) (a * S.lam i)
  have extend_pair_index : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using scaled_pair_sum i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    square_corner_bounds_of_eventual_dist_le (.of_forall fun i => (dist_comm _ _).trans_le (mab_100 i))
  have h_loc_106 : S.SmallRangeSequence y' :=
    ⟨fin, ⟨_, extend_pair_index, ceil_add_is_big_o_tenth_power (fun i => by positivity) ((lambda_is_big_o_tenth S).const_mul_left _) 0⟩,
      coordinate_size_is_little_o (by simpa only [Mri_100.filtration_invariant_eq_zero (pairing_singleton_eq_integral S.A)] using isLittleO_zero _ _) e,
      SmallRangeSequence.height_is_big_o_of_le adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ SmallRangeSequence.pointed_extension_bound adm h_loc_106 hD', fun i => (mab_100 i).trans (by norm_num), extend_pair_index⟩
  rw [S.ultralimit_map_mk a ⟨y, b⟩]
  exact FermionicVacuumRelations.rep _ h_loc_106 e

theorem DifferentialComparisonFamily.inertia_action_of_finite_order {a} (h : x ∈ S.DifferentialComparisonFamily a) : x ∈ S.SublatticeShiftAndTailConditions :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem DifferentialComparisonFamily.mono {a a'} (h : x ∈ S.DifferentialComparisonFamily a) (ha : a ≤ a') : x ∈ S.DifferentialComparisonFamily a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.hei_100 (Nat.ceil_mono (by gcongr))⟩
theorem DifferentialComparisonFamily.smul {a} (h : x ∈ S.DifferentialComparisonFamily a) (t : ℝ≥0) : t • x ∈ S.DifferentialComparisonFamily (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', sum_coeff_smul_monomial_eq_aeval, -, -, scaled_pair_sum⟩ := SubmoduleLimitModel.smul rep t
  obtain ⟨ρ, hy', -⟩ := sum_coeff_smul_monomial_eq_aeval.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).prime_weight_bound_of_uniform_estimate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine square_corner_bounds_of_eventual_dist_le (c := t + 2) (hy.mono fun i hi => ?_)
    have move := dist_prime_weights_le_abs_sub (pairing_singleton_eq_integral S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [truncate_normalized_eq (scaled_pair_sum i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (sum_coeff_smul_monomial_eq_aeval.1.fin i).prime_weight_bound_of_uniform_estimate (n i)
  have extend_pair_index := fun i => truncation_bounded (hy' i) (n i)
  refine ⟨fun i => (y' i).prime_weight_bound_of_uniform_estimate (n i), sum_coeff_smul_monomial_eq_aeval.limit_model_of_dist_div_tendsto_zero ⟨fin, ⟨n, extend_pair_index, ?_⟩, coordinate_size_is_little_o sum_coeff_smul_monomial_eq_aeval.1.mean e, ?_⟩ e,
    .of_forall extend_pair_index⟩
  · exact ceil_add_is_big_o_tenth_power (fun i => by positivity) ((lambda_is_big_o_tenth S).const_mul_left _) 0
  · exact SmallRangeSequence.height_is_big_o_of_le sum_coeff_smul_monomial_eq_aeval.1 fin fun i => (S.d.level_bound_antitone (sum_coeff_smul_monomial_eq_aeval.1.fin i) _).trans_eq (one_mul _).symm
private theorem DifferentialComparisonFamily.box {a a'} (h : x ∈ S.DifferentialComparisonFamily a) (h' : z ∈ S.DifferentialComparisonFamily a') : x ⊞₂ z ∈ S.DifferentialComparisonFamily (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', sum_coeff_smul_monomial_eq_aeval, hy'⟩ := h'
  refine ⟨_, (SubmoduleLimitModel.box rep sum_coeff_smul_monomial_eq_aeval).1, ?_⟩
  filter_upwards [hy, hy', eventually_one_le_scale_1 S] with i hi hi' h₁
  refine (hi.bounded_integral_filtration_add_1 hi').hei_100 (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
private theorem DifferentialComparisonFamily.aeval_preserves_congruence {a} (h : x ∈ S.DifferentialComparisonFamily a) (g : ProjectiveVarieties_1) : S.projective_action g x ∈ S.DifferentialComparisonFamily a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (SubmoduleLimitModel.aeval_preserves_congruence rep g).1, hy.mono fun i hi => bounded_filtration_permute hi (g i)⟩
private theorem SubmoduleLimitModel.comparison_mem_double_radius (h : S.SubmoduleLimitModel y x) (a : ℝ≥0) : S.root_span_scale a x ∈ S.DifferentialComparisonFamily (2 * a) := by
  obtain ⟨y', rep, -, -, scaled_pair_sum⟩ := h.prime_weight_bound_of_uniform_estimate a
  exact ⟨y', rep, .of_forall scaled_pair_sum⟩
theorem SubmoduleLimitModel.inertia_action_of_finite_order (h : S.SubmoduleLimitModel y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.SublatticeShiftAndTailConditions := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.root_span_scale a x, Set.mem_iUnion.2 ⟨_, h.comparison_mem_double_radius a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendsto_scaled_values_of_submodule_limit.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.ultralimit_map_mk a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (FermionicVacuumRelations.tendsto_dist_lift _ _) bound ?_
  filter_upwards [ha, eventually_one_le_scale_1 S] with i hi h₁
  have exi_200 := dist_triangle (y i) (y i).exists_maximal_ideal_of_valuation ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation
  have short := Mri_100.dist_normalize_le_of_zero (pairing_singleton_eq_integral S.A) (y i) ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (exi_200.trans (by linarith)) (Nat.cast_nonneg _)
private theorem maps_to_bounded_absolute_sum {f : S.root_coroot_span → S.root_coroot_span} (hf : Continuous f) (rep : ∀ y x, S.SubmoduleLimitModel y x → ∃ y', S.SubmoduleLimitModel y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.DifferentialComparisonFamily a, ∃ a', f x ∈ S.DifferentialComparisonFamily a') : ∀ x ∈ S.SublatticeShiftAndTailConditions, f x ∈ S.SublatticeShiftAndTailConditions := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
theorem zero_mem_bounded_sum : (0 : S.root_coroot_span) ∈ S.SublatticeShiftAndTailConditions :=
  DifferentialComparisonFamily.inertia_action_of_finite_order (a := 0) ⟨_, zero_section_action, .of_forall fun _ => weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.hei_100 (Nat.zero_le _)⟩
theorem smul_mem_bounded_sum (t : ℝ≥0) : ∀ x ∈ S.SublatticeShiftAndTailConditions, t • x ∈ S.SublatticeShiftAndTailConditions :=
  maps_to_bounded_absolute_sum (LipschitzWith.of_dist_le_mul fun x z => (MetricCone.dist_smul_smul t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, DifferentialComparisonFamily.smul h t⟩
theorem bounded_square_range_card : ∀ x ∈ S.SublatticeShiftAndTailConditions, ∀ z ∈ S.SublatticeShiftAndTailConditions, x ⊞₂ z ∈ S.SublatticeShiftAndTailConditions := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (SubmoduleLimitModel.box hy hy').1⟩, map_mem_closure₂ continuous_pair_add hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, DifferentialComparisonFamily.box ha ha'⟩
theorem projective_action_mem_bounded_sum (g : ProjectiveVarieties_1) : ∀ x ∈ S.SublatticeShiftAndTailConditions, S.projective_action g x ∈ S.SublatticeShiftAndTailConditions :=
  maps_to_bounded_absolute_sum (S.projective_action_lipschitz g).continuous (fun _ _ h => ⟨_, (h.aeval_preserves_congruence g).1⟩) fun a _ h => ⟨a, DifferentialComparisonFamily.aeval_preserves_congruence h g⟩
theorem comparison_mem_double_radius (a : ℝ≥0) : ∀ x ∈ S.SublatticeShiftAndTailConditions, S.root_span_scale a x ∈ S.DifferentialComparisonFamily (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => SubmoduleLimitModel.comparison_mem_double_radius hy a
theorem projective_action_one (x : S.root_coroot_span) : S.projective_action 1 x = x := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  exact (S.action_mk 1 p).trans (pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => one_smul _ (p.val i)))
theorem projective_action_mul (g h : ProjectiveVarieties_1) (x : S.root_coroot_span) : S.projective_action (g * h) x = S.projective_action g (S.projective_action h x) := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  rw [S.action_mk, S.action_mk, S.action_mk]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem projective_action_add (g : ProjectiveVarieties_1) (x z : S.root_coroot_span) : S.projective_action g (x ⊞₂ z) = S.projective_action g x ⊞₂ S.projective_action g z := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 z
  obtain ⟨w, hw, sum⟩ := pointed_metric_ultralimit.exists_representative_of_quotient_sum p q
  obtain ⟨w', hw', sum'⟩ := pointed_metric_ultralimit.exists_representative_of_quotient_sum (FermionicVacuumRelations.aeval_preserves_congruence g p) (FermionicVacuumRelations.aeval_preserves_congruence g q)
  rw [sum, S.action_mk, S.action_mk, S.action_mk, sum']
  refine pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toNormalizedMeasureAction.action_map_add (g i) _ _)
theorem projective_action_smul (g : ProjectiveVarieties_1) (t : ℝ≥0) (x : S.root_coroot_span) : S.projective_action g (t • x) = t • S.projective_action g x := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  rw [pointed_metric_ultralimit.ultralimit_mk_action, S.action_mk, S.action_mk, pointed_metric_ultralimit.ultralimit_mk_action]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => S.A.toNormalizedMeasureAction.permutation_smul (g i) t (p.val i))
theorem projective_action_preserves_form (g : ProjectiveVarieties_1) (x z : S.root_coroot_span) : MetricCone.matrix_family_bilinear_form (S.projective_action g x) (S.projective_action g z) = MetricCone.matrix_family_bilinear_form x z := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 z
  rw [S.action_mk, S.action_mk]
  refine tendsto_nhds_unique (pointed_metric_ultralimit.tendsto_bilinear_form_1 _ _) ((pointed_metric_ultralimit.tendsto_bilinear_form_1 p q).congr fun i => ?_)
  exact congrArg _ (S.A.toNormalizedMeasureAction.pairing_permutation_invariant (g i) (p.val i) (q.val i)).symm
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
