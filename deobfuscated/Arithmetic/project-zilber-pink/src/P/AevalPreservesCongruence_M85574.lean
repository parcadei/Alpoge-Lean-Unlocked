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

theorem lipschitz_smul (g : ProjectiveVarieties_1) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y := by
  exact (isometry_smul _ (g i)).lipschitzWith
theorem eventually_bounded_scaled_displacement (g : ProjectiveVarieties_1) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by simp [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.eventually_bounded_scaled_displacement]⟩
def projective_action (g : ProjectiveVarieties_1) : S.root_coroot_span → S.root_coroot_span :=
  (pointed_metric_ultralimit.exists_hom_of_period_map (fun i y => g i • y) 1 (S.lipschitz_smul g) (S.eventually_bounded_scaled_displacement g)).choose
theorem lipschitz_scaled_projection (a : ℝ≥0) (i : ℕ) :
    LipschitzWith 1 fun y : S.A.M.F => (y.prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation := by
  exact .of_dist_le_mul fun x y =>
    (Mri_100.dist_normalize_le_of_zero (pairing_singleton_eq_integral S.A) _ _).trans ((Mri_100.lipschitz_scaled_projection (a * S.lam i)).dist_le_mul x y)
theorem eventually_bounded_scaled_estimate (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by rw [RealScaleEstimates.eventually_bounded_scaled_estimate, Mri_100.valuation_zero_2, dist_self, mul_zero]⟩
def root_span_scale (a : ℝ≥0) : S.root_coroot_span → S.root_coroot_span :=
  (pointed_metric_ultralimit.exists_hom_of_period_map (fun i y => (y.prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation) 1 (S.lipschitz_scaled_projection a) (S.eventually_bounded_scaled_estimate a)).choose

private abbrev FermionicVacuumRelations := BoundedScaledSequence R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem projective_action_lipschitz (g : ProjectiveVarieties_1) : LipschitzWith 1 (S.projective_action g) := by
  exact (pointed_metric_ultralimit.exists_hom_of_period_map _ 1 (S.lipschitz_smul g) (S.eventually_bounded_scaled_displacement g)).choose_spec.1
private def FermionicVacuumRelations.map {S : ResidueDerivationData R} (f : ℕ → S.A.M.F → S.A.M.F) (exists_eval_growth_lipschitz : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.FermionicVacuumRelations) : S.FermionicVacuumRelations :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (exists_eval_growth_lipschitz i).dist_le_mul (p.val i) 0)
      (abs_nonneg _)) hi⟩
private def FermionicVacuumRelations.aeval_preserves_congruence {S : ResidueDerivationData R} (g : ProjectiveVarieties_1) : S.FermionicVacuumRelations → S.FermionicVacuumRelations :=
  FermionicVacuumRelations.map (fun i y => g i • y) (S.lipschitz_smul g) fun i => S.A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement (g i)
private def FermionicVacuumRelations.prime_weight_bound_of_uniform_estimate {S : ResidueDerivationData R} (a : ℝ≥0) : S.FermionicVacuumRelations → S.FermionicVacuumRelations :=
  FermionicVacuumRelations.map (fun i y => (y.prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation) (S.lipschitz_scaled_projection a) fun i => by
    rw [RealScaleEstimates.eventually_bounded_scaled_estimate, Mri_100.valuation_zero_2]

private theorem action_mk (g : ProjectiveVarieties_1) (p : S.FermionicVacuumRelations) : S.projective_action g (pointed_metric_ultralimit.mk p) = pointed_metric_ultralimit.mk (p.aeval_preserves_congruence g) := by
  exact (pointed_metric_ultralimit.exists_hom_of_period_map _ 1 (S.lipschitz_smul g) (S.eventually_bounded_scaled_displacement g)).choose_spec.2 p _ fun _ => rfl
private theorem ultralimit_map_mk (a : ℝ≥0) (p : S.FermionicVacuumRelations) : S.root_span_scale a (pointed_metric_ultralimit.mk p) = pointed_metric_ultralimit.mk (p.prime_weight_bound_of_uniform_estimate a) := by
  exact (pointed_metric_ultralimit.exists_hom_of_period_map _ 1 (S.lipschitz_scaled_projection a) (S.eventually_bounded_scaled_estimate a)).choose_spec.2 p _ fun _ => rfl
variable {S} {x z : S.root_coroot_span} {y y' : ℕ → S.A.M.F}
private theorem FermionicVacuumRelations.tendsto_dist_lift (p q : S.FermionicVacuumRelations) :
    Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (pointed_metric_ultralimit.mk p) (pointed_metric_ultralimit.mk q))) := by
  exact (pointed_metric_ultralimit.tendsto_dist_lift p q).congr fun i => abs_inv_mul_eq_div S i _
private theorem FermionicVacuumRelations.rep (p : S.FermionicVacuumRelations) (h : S.SmallRangeSequence y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    S.SubmoduleLimitModel y (pointed_metric_ultralimit.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, pointed_metric_ultralimit.scheme_with_ideal_mk_congr.2 (e.congr fun i => (abs_inv_mul_eq_div S i _).symm)⟩
  filter_upwards [hC, e.eventually (Iic_mem_nhds one_pos)] with i h₁ h₂
  rw [abs_inv_mul_eq_div] at h₁ ⊢
  have := div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i))
    (Nat.cast_nonneg (S.lam i))
  rw [add_div] at this
  linarith
private theorem coordinate_size_is_little_o (h : (fun i => (y i).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine (h.add (little_o_of_div_tendsto_zero S (squeeze_zero_norm (fun i => ?_) e))).congr_left
    fun i => add_sub_cancel _ _
  rw [norm_div, Real.norm_natCast, Real.norm_eq_abs, abs_sub_comm]
  exact div_le_div_of_nonneg_right (Mri_100.abs_sub_le_dist_of_normalized (pairing_singleton_eq_integral S.A) _ _) (Nat.cast_nonneg _)
private theorem square_corner_bounds_of_eventual_dist_le {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendsto_div_scale_of_bounded S (h.mono fun i hi => by rwa [abs_of_nonneg dist_nonneg])
private theorem ceiling_error_growth_bound (c : ℝ≥0) :
    (fun i => ((⌈(c : ℝ) * S.lam i⌉₊ : ℕ) : ℝ)) =O[(R.U : Filter ℕ)]
      fun i => R.J i ^ (1 / 10 : ℝ) := by
  simpa using ceil_add_is_big_o_tenth_power (fun i => by positivity) ((lambda_is_big_o_tenth S).const_mul_left _) 0
private theorem SmallRangeSequence.height_is_big_o_of_le (h : S.SmallRangeSequence y) (fin : ∀ i, S.A.type_a_weight_parity_condition (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  exact (IsBigO.of_norm_le fun i => by
    rw [Real.norm_of_nonneg (S.d.degree_nonneg_of_rank_zero (fin i))]; exact le i).trans (h.height.const_mul_left t)
theorem SubmoduleLimitModel.tendsto_dist_lift (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact FermionicVacuumRelations.tendsto_dist_lift ⟨y, hy⟩ ⟨y', hy'⟩
theorem SubmoduleLimitModel.tendsto_bilinear_form_1 (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y' z) :
    Tendsto (fun i => MetricCone.matrix_family_bilinear_form (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 (MetricCone.matrix_family_bilinear_form x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact (pointed_metric_ultralimit.tendsto_bilinear_form_1 (⟨y, hy⟩ : S.FermionicVacuumRelations) ⟨y', hy'⟩).congr fun i => by ring
theorem SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit (h : S.SubmoduleLimitModel y x) :
    Tendsto (fun i => MetricCone.isi_100 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.isi_100 x)) ∧
    Tendsto (fun i => MetricCone.isi_100 (y i).exists_maximal_ideal_of_valuation / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.isi_100 x)) ∧
    Tendsto (fun i => dist (y i) (y i).exists_maximal_ideal_of_valuation / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨ha, hy, rfl⟩ := h
  have n₁ := (pointed_metric_ultralimit.tendsto_scaled_values_of_submodule_limit (⟨y, hy⟩ : S.FermionicVacuumRelations)).congr
    (f₂ := fun i => MetricCone.isi_100 (y i) / S.lam i) fun i => abs_inv_mul_eq_div S i _
  have n₃ : Tendsto (fun i => dist (y i) (y i).exists_maximal_ideal_of_valuation / S.lam i) R.U (𝓝 0) := by
    simpa [RealScaleEstimates.dist_normalized_eq_abs_shift (pairing_singleton_eq_integral S.A), abs_div] using
      ha.mean.tendsto_div_nhds_zero.abs
  refine ⟨n₁, n₁.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) n₃), n₃⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (Nat.cast_nonneg _)
theorem SmallRangeSequence.tendsto_height_and_nonneg (h : S.SmallRangeSequence y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧
      0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := eventually_bounded_normalized_ratio S h.height
  have t := tendsto_ultrafilter_of_bounded_1 R.U hC
  refine ⟨t, ge_of_tendsto t ?_⟩
  filter_upwards [weight_pos_and_ratio_ge S] with i hi
  exact div_nonneg (S.d.degree_nonneg_of_rank_zero (h.fin i)) hi.le
theorem SmallRangeSequence.differential_cover_transform (h : S.SmallRangeSequence y)
    (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), MetricCone.isi_100 (y i) ≤ C * S.lam i) :
    ∃ x, S.SubmoduleLimitModel y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨pointed_metric_ultralimit.mk ⟨y, C, ?_⟩, h, _, rfl⟩
  filter_upwards [hC, eventually_one_le_scale_1 S] with i hi hl
  rw [abs_inv_mul_eq_div, div_le_iff₀ (by linarith)]
  exact hi
theorem SubmoduleLimitModel.limit_model_of_dist_div_tendsto_zero (h : S.SubmoduleLimitModel y x) (h' : S.SmallRangeSequence y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.SubmoduleLimitModel y' x := by
  obtain ⟨-, hy, rfl⟩ := h
  exact FermionicVacuumRelations.rep ⟨y, hy⟩ h' e
theorem eventual_weight_estimate (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.SmallRangeSequence y' ∧ (∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  obtain ⟨y', k, e⟩ : ∃ y' : ℕ → S.A.M.F, (∀ i, S.A.type_a_weight_parity_condition (y' i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ i)) ∧
      y' =ᶠ[(R.U : Filter ℕ)] y :=
    ⟨fun i => if S.A.type_a_weight_parity_condition (y i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) then y i else 0, fun i => by
      dsimp only
      split_ifs with hi
      exacts [hi, ⟨.exists_bounded_local_ideal_expansion, weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion.hei_100 (Nat.zero_le _)⟩], h.mono fun i hi => ite_eq_left hi⟩
  exact ⟨y', ⟨fun i => (k i).1, ⟨ρ, fun i => (k i).2, hρ⟩,
    hm.congr' (e.fun_comp Mri_100.mul_volume_ball_le_lintegral_of_circle_average).symm .rfl,
    hD.congr' (e.fun_comp S.d.D).symm .rfl⟩, fun i => (k i).2, e⟩
private theorem SmallRangeSequence.pointed_extension_bound (h : S.SmallRangeSequence y) (h' : S.SmallRangeSequence y') {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y := by
  refine le_of_tendsto_of_tendsto (SmallRangeSequence.tendsto_height_and_nonneg h').1 ((SmallRangeSequence.tendsto_height_and_nonneg h).1.const_mul t) ?_
  filter_upwards [weight_pos_and_ratio_ge S] with i hi
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem zero_section_action : S.SubmoduleLimitModel (fun _ => 0) 0 := by
  refine ⟨⟨fun _ => .exists_bounded_local_ideal_expansion, ⟨fun _ => 0, fun _ => weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion, ?_⟩, ?_, ?_⟩, _, pointed_metric_ultralimit.zero_eq_mk_zero⟩
  · simp only [Nat.cast_zero]; exact isBigO_zero _ _
  · simp only [Mri_100.projection_eq_zero_of_galois]; exact isLittleO_zero _ _
  · simp only [SubspaceDegree.degree_zero_1]; exact isBigO_zero _ _
private theorem SmallRangeSequence.box (h : S.SmallRangeSequence y) (h' : S.SmallRangeSequence y') :
    S.SmallRangeSequence (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, hρ, h_loc_22068⟩ := h.range
  obtain ⟨ρ', h_loc_17569, h_mem_595⟩ := h'.range
  have box (i : ℕ) := complexity_sum_le_1 S.d S.hA.nonneg S.hA.box (r := ρ i + ρ' i + 1) (by omega)
    (h.fin i) (h'.fin i) ((hρ i).hei_100 (by omega)) ((h_loc_17569 i).hei_100 (by omega))
  have m := (sq_is_little_o_scale S (f := fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ))
    (by simpa using (h_loc_22068.add h_mem_595).add (const_is_big_o_tenth_power R 1))).const_mul_left (2 * S.c₀)
  have adm : S.SmallRangeSequence (fun i => y i ⊞₂ y' i) := ⟨fun i => (h.fin i).box (h'.fin i),
    ⟨_, fun i => (hρ i).box (h_loc_17569 i), by push_cast; exact h_loc_22068.add h_mem_595⟩,
    by simpa only [Mri_100.filtration_sum_projection] using h.mean.add h'.mean,
    (IsBigO.of_norm_le fun i => by
      rw [Real.norm_of_nonneg (S.d.degree_nonneg_of_rank_zero ((h.fin i).box (h'.fin i)))]
      exact box i).trans ((h.height.add h'.height).add m.isBigO)⟩
  refine ⟨adm, (le_of_tendsto_of_tendsto (SmallRangeSequence.tendsto_height_and_nonneg adm).1 (((SmallRangeSequence.tendsto_height_and_nonneg h).1.add
    (SmallRangeSequence.tendsto_height_and_nonneg h').1).add m.tendsto_div_nhds_zero) ?_).trans_eq (add_zero _)⟩
  filter_upwards [weight_pos_and_ratio_ge S] with i hi
  exact (div_le_div_of_nonneg_right (box i) hi.le).trans_eq (by ring)
theorem SubmoduleLimitModel.box (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y' z) :
    S.SubmoduleLimitModel (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ha', hy', rfl⟩ := h'
  have hb := SmallRangeSequence.box ha ha'
  obtain ⟨⟨w, exists_diagonalizing_matrix⟩, hw, e⟩ := pointed_metric_ultralimit.exists_representative_of_quotient_sum (⟨y, hy⟩ : S.FermionicVacuumRelations) ⟨y', hy'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext hw
  exact ⟨⟨hb.1, exists_diagonalizing_matrix, e⟩, hb.2⟩
theorem SubmoduleLimitModel.smul (h : S.SubmoduleLimitModel y x) (t : ℝ≥0) : ∃ y', S.SubmoduleLimitModel y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, weighted_atlas_transform.is_bounded_integral_filtration (y i) ρ → weighted_atlas_transform.is_bounded_integral_filtration (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨ha, hy, rfl⟩ := h
  choose y' fin le mab_100 scaled_pair_sum using fun i => exists_nonzero_smul_of_common_image S.d (ha.fin i) t
  obtain ⟨ρ, hρ, h_loc_22068⟩ := ha.range
  have e := square_corner_bounds_of_eventual_dist_le (y := fun i => t • y i) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (mab_100 i))
  have adm : S.SmallRangeSequence y' := ⟨fin, ⟨_, fun i => scaled_pair_sum i _ (hρ i),
      ceil_add_is_big_o_tenth_power (fun i => by positivity) (h_loc_22068.const_mul_left _) 1⟩,
    coordinate_size_is_little_o (by simpa only [Mri_100.residue_weight_eq_succ] using ha.mean.const_mul_left (t : ℝ)) e,
    SmallRangeSequence.height_is_big_o_of_le ha fin le⟩
  refine ⟨y', ?_, SmallRangeSequence.pointed_extension_bound ha adm le, mab_100, scaled_pair_sum⟩
  exact FermionicVacuumRelations.rep (pointed_metric_ultralimit.scale_bounded_sequence t ⟨y, hy⟩) adm e
theorem SubmoduleLimitModel.aeval_preserves_congruence (h : S.SubmoduleLimitModel y x) (g : ProjectiveVarieties_1) :
    S.SubmoduleLimitModel (fun i => g i • y i) (S.projective_action g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, h_loc_22068⟩ := ha.range
  have hD i : S.d.D (g i • y i) = S.d.D (y i) := S.d.degree_invariant_of_weight_parity (g i) (ha.fin i)
  have adm : S.SmallRangeSequence (fun i => g i • y i) :=
    ⟨fun i => (ha.fin i).aeval_preserves_congruence (g i), ⟨ρ, fun i => bounded_filtration_permute (hρ i) (g i), h_loc_22068⟩,
      ha.mean.congr_left fun i => (S.A.toNormalizedMeasureAction.projection_coloring_invariant (g i) (y i)).symm,
      ha.height.congr_left fun i => (hD i).symm⟩
  exact ⟨⟨adm, _, S.action_mk g ⟨y, hy⟩⟩, by simp only [ResidueDerivationData.ht, hD]⟩
theorem SubmoduleLimitModel.prime_weight_bound_of_uniform_estimate (h : S.SubmoduleLimitModel y x) (a : ℝ≥0) : ∃ y', S.SubmoduleLimitModel y' (S.root_span_scale a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation) ≤ 3) ∧
    ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, -⟩ := ha.range
  choose y' fin le mab_100 scaled_pair_sum using fun i => exists_supported_approximation S.d (ha.fin i) (hρ i) (a * S.lam i)
  have extend_pair_index i : weighted_atlas_transform.is_bounded_integral_filtration (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
    convert scaled_pair_sum i using 2; push_cast; ring
  have e := square_corner_bounds_of_eventual_dist_le (y := fun i => ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (mab_100 i))
  have diagonal_exponent_le_add_one i : S.d.D (y' i) ≤ 1 * S.d.D (y i) := by rw [one_mul]; exact le i
  have adm : S.SmallRangeSequence y' := ⟨fin, ⟨_, extend_pair_index, ceiling_error_growth_bound (2 * a)⟩, coordinate_size_is_little_o (by
    simp only [Mri_100.filtration_invariant_eq_zero (pairing_singleton_eq_integral S.A)]; exact isLittleO_zero _ _) e,
    SmallRangeSequence.height_is_big_o_of_le ha fin diagonal_exponent_le_add_one⟩
  refine ⟨y', ?_, by simpa using SmallRangeSequence.pointed_extension_bound ha adm diagonal_exponent_le_add_one, fun i => (mab_100 i).trans (by norm_num), extend_pair_index⟩
  rw [S.ultralimit_map_mk]
  exact FermionicVacuumRelations.rep (FermionicVacuumRelations.prime_weight_bound_of_uniform_estimate a ⟨y, hy⟩) adm e
theorem DifferentialComparisonFamily.inertia_action_of_finite_order {a} (h : x ∈ S.DifferentialComparisonFamily a) : x ∈ S.SublatticeShiftAndTailConditions := by
  exact ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem DifferentialComparisonFamily.mono {a a'} (h : x ∈ S.DifferentialComparisonFamily a) (ha : a ≤ a') : x ∈ S.DifferentialComparisonFamily a' := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨y, hy, hl.mono fun i hi => hi.hei_100 (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Nat.cast_nonneg _)))⟩
theorem DifferentialComparisonFamily.smul {a} (h : x ∈ S.DifferentialComparisonFamily a) (t : ℝ≥0) : t • x ∈ S.DifferentialComparisonFamily (t * a) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y₁, h₁, -, -, h_loc_8336⟩ := SubmoduleLimitModel.smul hy t
  obtain ⟨ρ₁, h_le_7006, -⟩ := h₁.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e := square_corner_bounds_of_eventual_dist_le (y' := fun i => (y₁ i).prime_weight_bound_of_uniform_estimate (n i)) (c := t + 2) (by
    filter_upwards [hl] with i hi
    set c := ⌈(a : ℝ) * S.lam i⌉₊
    have := dist_prime_weights_le_abs_sub (pairing_singleton_eq_integral S.A) (y₁ i) (⌈(t : ℝ) * c⌉₊ + 1 : ℕ) (n i)
    rw [RealScaleEstimates.truncate_normalized_eq (h_loc_8336 i _ hi)] at this
    have c₁ : (c : ℝ) < a * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    have c₂ : (a : ℝ) * S.lam i ≤ c := Nat.le_ceil _
    have c₃ : ((t * a : ℝ≥0) : ℝ) * S.lam i ≤ n i := Nat.le_ceil _
    have c₄ : (n i : ℝ) < (t * a : ℝ≥0) * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast at this c₃ c₄
    refine this.trans (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [Nat.le_ceil ((t : ℝ) * c), t.coe_nonneg,
      Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ t * c)])
  have integrable_base_shift_point i : S.A.type_a_weight_parity_condition ((y₁ i).prime_weight_bound_of_uniform_estimate (n i)) := (h₁.1.fin i).prime_weight_bound_of_uniform_estimate _
  exact ⟨_, SubmoduleLimitModel.limit_model_of_dist_div_tendsto_zero h₁ ⟨integrable_base_shift_point, ⟨n, fun i => truncation_bounded (h_le_7006 i) _, ceiling_error_growth_bound (t * a)⟩,
    coordinate_size_is_little_o h₁.1.mean e, SmallRangeSequence.height_is_big_o_of_le h₁.1 integrable_base_shift_point (t := 1) fun i => by
      rw [one_mul]; exact S.d.level_bound_antitone (h₁.1.fin i) _⟩ e, .of_forall fun i => truncation_bounded (h_le_7006 i) _⟩
private theorem DifferentialComparisonFamily.box {a a'} (h : x ∈ S.DifferentialComparisonFamily a) (h' : z ∈ S.DifferentialComparisonFamily a') :
    x ⊞₂ z ∈ S.DifferentialComparisonFamily (a + a' + 2) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y', hy', hl'⟩ := h'
  refine ⟨_, (SubmoduleLimitModel.box hy hy').1, ?_⟩
  filter_upwards [hl, hl', eventually_one_le_scale_1 S] with i h₁ h₂ h₃
  refine (h₁.box h₂).hei_100 ((Nat.cast_le (α := ℝ)).1 ?_)
  have := Nat.le_ceil (((a + a' + 2 : ℝ≥0) : ℝ) * S.lam i)
  push_cast at this ⊢
  linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a * S.lam i),
    Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a' * S.lam i)]
private theorem DifferentialComparisonFamily.aeval_preserves_congruence {a} (h : x ∈ S.DifferentialComparisonFamily a) (g : ProjectiveVarieties_1) : S.projective_action g x ∈ S.DifferentialComparisonFamily a := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨_, (SubmoduleLimitModel.aeval_preserves_congruence hy g).1, hl.mono fun i hi => bounded_filtration_permute hi (g i)⟩
private theorem SubmoduleLimitModel.comparison_mem_double_radius (h : S.SubmoduleLimitModel y x) (a : ℝ≥0) : S.root_span_scale a x ∈ S.DifferentialComparisonFamily (2 * a) := by
  obtain ⟨y', hy', -, -, scaled_pair_sum⟩ := SubmoduleLimitModel.prime_weight_bound_of_uniform_estimate h a
  exact ⟨y', hy', .of_forall scaled_pair_sum⟩
theorem SubmoduleLimitModel.inertia_action_of_finite_order (h : S.SubmoduleLimitModel y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
      dist (y i) ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.SublatticeShiftAndTailConditions := by
  have hn := (SubmoduleLimitModel.tendsto_scaled_values_of_submodule_limit h).2.2
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 4) (by positivity)
  refine ⟨S.root_span_scale a x, Set.mem_iUnion.2 ⟨2 * a, SubmoduleLimitModel.comparison_mem_double_radius h a⟩, ?_⟩
  obtain ⟨-, hy, rfl⟩ := h
  rw [S.ultralimit_map_mk]
  refine (le_of_tendsto_of_tendsto (FermionicVacuumRelations.tendsto_dist_lift _ _) (hn.add_const (ε / 4)) ?_).trans_lt
    (by linarith)
  filter_upwards [ha, (RealScaleEstimates.tendsto_lambda_at_top_1 S).eventually_gt_atTop 0] with i hi hl
  show dist (y i) ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation / S.lam i ≤ _
  rw [div_add' _ _ _ hl.ne', div_le_div_iff_of_pos_right hl]
  linarith [dist_triangle (y i) (y i).exists_maximal_ideal_of_valuation ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation,
    Mri_100.dist_normalize_le_of_zero (pairing_singleton_eq_integral S.A) (y i) ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i))]
private theorem maps_to_bounded_absolute_sum {f : S.root_coroot_span → S.root_coroot_span} (hf : Continuous f)
    (rep : ∀ y x, S.SubmoduleLimitModel y x → ∃ y', S.SubmoduleLimitModel y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.DifferentialComparisonFamily a, ∃ a', f x ∈ S.DifferentialComparisonFamily a') : ∀ x ∈ S.SublatticeShiftAndTailConditions, f x ∈ S.SublatticeShiftAndTailConditions := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, closure_mono ?_ (image_closure_subset_closure_image hf ⟨x, hx, rfl⟩)⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hw
  obtain ⟨a', h'⟩ := bdd a w ha
  exact Set.mem_iUnion.2 ⟨a', h'⟩
variable (S)
theorem zero_mem_bounded_sum : (0 : S.root_coroot_span) ∈ S.SublatticeShiftAndTailConditions := by
  exact DifferentialComparisonFamily.inertia_action_of_finite_order (a := 0) ⟨fun _ => 0, zero_section_action, .of_forall fun i => by
    simpa using weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion⟩
theorem smul_mem_bounded_sum (t : ℝ≥0) : ∀ x ∈ S.SublatticeShiftAndTailConditions, t • x ∈ S.SublatticeShiftAndTailConditions := by
  exact maps_to_bounded_absolute_sum (LipschitzWith.of_dist_le_mul fun x y => (MetricCone.dist_smul_smul t x y).le).continuous
    (fun _ _ h => (SubmoduleLimitModel.smul h t).imp fun _ h => h.1) fun a _ h => ⟨t * a, DifferentialComparisonFamily.smul h t⟩
theorem bounded_square_range_card : ∀ x ∈ S.SublatticeShiftAndTailConditions, ∀ z ∈ S.SublatticeShiftAndTailConditions, x ⊞₂ z ∈ S.SublatticeShiftAndTailConditions := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (SubmoduleLimitModel.box hy hy').1⟩,
    map_mem_closure₂ (f := fun a b => a ⊞₂ b) MetricCone.continuous_pair_add hx hz ?_⟩
  intro a ha b hb
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 ha
  obtain ⟨c', hc'⟩ := Set.mem_iUnion.1 hb
  exact Set.mem_iUnion.2 ⟨_, DifferentialComparisonFamily.box hc hc'⟩
theorem projective_action_mem_bounded_sum (g : ProjectiveVarieties_1) : ∀ x ∈ S.SublatticeShiftAndTailConditions, S.projective_action g x ∈ S.SublatticeShiftAndTailConditions := by
  exact maps_to_bounded_absolute_sum (S.projective_action_lipschitz g).continuous (fun _ _ h => ⟨_, (SubmoduleLimitModel.aeval_preserves_congruence h g).1⟩)
    fun a _ h => ⟨a, DifferentialComparisonFamily.aeval_preserves_congruence h g⟩
theorem comparison_mem_double_radius (a : ℝ≥0) : ∀ x ∈ S.SublatticeShiftAndTailConditions, S.root_span_scale a x ∈ S.DifferentialComparisonFamily (2 * a) := by
  rintro x ⟨⟨y, hy⟩, -⟩
  exact SubmoduleLimitModel.comparison_mem_double_radius hy a
theorem projective_action_one (x : S.root_coroot_span) : S.projective_action 1 x = x := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  rw [S.action_mk]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => one_smul _ (p.val i))
theorem projective_action_mul (g h : ProjectiveVarieties_1) (x : S.root_coroot_span) : S.projective_action (g * h) x = S.projective_action g (S.projective_action h x) := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  rw [S.action_mk, S.action_mk, S.action_mk]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem projective_action_add (g : ProjectiveVarieties_1) (x z : S.root_coroot_span) : S.projective_action g (x ⊞₂ z) = S.projective_action g x ⊞₂ S.projective_action g z := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 z
  obtain ⟨w, hw, e⟩ := pointed_metric_ultralimit.exists_representative_of_quotient_sum p q
  obtain ⟨w', hw', e'⟩ := pointed_metric_ultralimit.exists_representative_of_quotient_sum (FermionicVacuumRelations.aeval_preserves_congruence g p) (FermionicVacuumRelations.aeval_preserves_congruence g q)
  rw [e, S.action_mk, S.action_mk, S.action_mk, e']
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => (congrArg _ (hw i)).trans
    ((S.A.toNormalizedMeasureAction.action_map_add _ _ _).trans (hw' i).symm))
theorem projective_action_smul (g : ProjectiveVarieties_1) (t : ℝ≥0) (x : S.root_coroot_span) : S.projective_action g (t • x) = t • S.projective_action g x := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  rw [pointed_metric_ultralimit.ultralimit_mk_action, S.action_mk, S.action_mk, pointed_metric_ultralimit.ultralimit_mk_action]
  exact pointed_metric_ultralimit.ideal_sheaf_data_congr (.of_forall fun i => S.A.toNormalizedMeasureAction.permutation_smul (g i) t (p.val i))
theorem projective_action_preserves_form (g : ProjectiveVarieties_1) (x z : S.root_coroot_span) : MetricCone.matrix_family_bilinear_form (S.projective_action g x) (S.projective_action g z) = MetricCone.matrix_family_bilinear_form x z := by
  obtain ⟨p, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 x
  obtain ⟨q, rfl⟩ := pointed_metric_ultralimit.mk_surjective_1 z
  rw [S.action_mk, S.action_mk]
  exact tendsto_nhds_unique (pointed_metric_ultralimit.tendsto_bilinear_form_1 (FermionicVacuumRelations.aeval_preserves_congruence g p) (FermionicVacuumRelations.aeval_preserves_congruence g q)) ((pointed_metric_ultralimit.tendsto_bilinear_form_1 p q).congr
    fun i => congrArg _ (NormalizedMeasureAction.pairing_permutation_invariant _ (g i) (p.val i) (q.val i)).symm)
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
