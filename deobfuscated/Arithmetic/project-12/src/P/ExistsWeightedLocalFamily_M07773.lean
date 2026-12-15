module

public import P.AevalPreservesCongruence_M85574
import P.PairingSingletonEqIntegral_M11882
import P.EventuallyOneLeScale_M11041
import P.ExistsConstantStepBounds_M81629

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace Ari_102.number_field_zeta_condition.HeightConvergence
open RealScaleEstimates
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x x' : S.root_coroot_span} {y y' : ℕ → S.A.M.F}

theorem submodule_limit_of_approximation (h : S.SubmoduleLimitModel y x) (fin : ∀ i, S.A.type_a_weight_parity_condition (y' i)) {ρ : ℕ → ℕ} (scaled_pair_sum : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (mab_100 : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.SubmoduleLimitModel y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).mul_volume_ball_le_lintegral_of_circle_average - (y' i).mul_volume_ball_le_lintegral_of_circle_average) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (Mri_100.abs_sub_le_dist_of_normalized (pairing_singleton_eq_integral S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (little_o_of_div_tendsto_zero S mab_100))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, weight_pos_and_ratio_ge S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.degree_nonneg_of_rank_zero (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.SmallRangeSequence y' := ⟨fin, ⟨ρ, scaled_pair_sum, hρ⟩, mean, bound⟩
  exact ⟨h.limit_model_of_dist_div_tendsto_zero adm mab_100,
    le_of_forall_pos_le_add fun ε hε => le_of_tendsto (ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg adm).1 (height ε hε)⟩

theorem limit_model_unique (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.tendsto_dist_lift h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))

theorem normalized_distance_tendsto_zero (h : S.SubmoduleLimitModel y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.DifferentialComparisonFamily a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).prime_weight_bound_of_uniform_estimate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, scaled_pair_sum⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [scaled_pair_sum, range, (h.tendsto_dist_lift rep).eventually_lt_const close] with i hb hn hi
  have tail := Mri_100.dist_truncation_le_twice_1 (x := y i) (R := n i) (hb.hei_100 hn).exists_computable_growth_exponent
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith

theorem exists_nearby_comparison (h : S.SubmoduleLimitModel y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.DifferentialComparisonFamily a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.SubmoduleLimitModel y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (n i) := by
  obtain ⟨ρ, scaled_pair_sum, -⟩ := h.1.range
  have extend_pair_index := fun i => truncation_bounded (scaled_pair_sum i) (n i)
  have main := submodule_limit_of_approximation h (fun i => (h.1.fin i).prime_weight_bound_of_uniform_estimate (n i)) extend_pair_index hn (normalized_distance_tendsto_zero h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), weight_pos_and_ratio_ge S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.level_bound_antitone (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, extend_pair_index⟩

variable (S) in
theorem lambda_sq_is_big_o :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.bounded_basis_of_large_gap, eventually_one_le_scale R] with i hi blo_104
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)

theorem exists_bounded_filtered_lift (hx : x ∈ S.SublatticeShiftAndTailConditions) (h : S.SubmoduleLimitModel y x) :
    ∃ y', S.SubmoduleLimitModel y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (S.lam i ^ 2) := by
  refine exists_nearby_comparison h (lambda_sq_is_big_o S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((tendsto_lambda_at_top_1 S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem exists_limit_model_of_approx (h : S.SubmoduleLimitModel y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.SublatticeShiftAndTailConditions, ∃ y', S.SubmoduleLimitModel y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.SubmoduleLimitModel y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.type_a_weight_parity_condition (w i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
        S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', inertia_action_of_finite_order, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, sum_coeff_smul_monomial_eq_aeval, le, scaled_pair_sum⟩ := exists_bounded_filtered_lift inertia_action_of_finite_order rep
    exact ⟨w, fun i => ⟨sum_coeff_smul_monomial_eq_aeval.1.fin i, scaled_pair_sum i⟩, ((h.tendsto_dist_lift sum_coeff_smul_monomial_eq_aeval).eventually_lt_const close).and
      ((ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg sum_coeff_smul_monomial_eq_aeval.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := exists_weighted_local_family R.U R.hU _ small
  have frobenius_lift_approximation : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, submodule_limit_of_approximation h (fun i => (good _ i).1) (fun i => (good _ i).2) (lambda_sq_is_big_o S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) frobenius_lift_approximation)
    fun ε hε => ?_⟩
  filter_upwards [diag, frobenius_lift_approximation.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]

variable (S) in
theorem lipschitz_weight_projection (a : ℝ≥0) : LipschitzWith 1 (S.root_span_scale a) :=
  (pointed_metric_ultralimit.exists_hom_of_period_map _ 1 (S.lipschitz_scaled_projection a) (S.eventually_bounded_scaled_estimate a)).choose_spec.1

theorem weight_projection_fixed {a : ℝ≥0} (h : S.SubmoduleLimitModel y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).prime_weight_bound_of_uniform_estimate (a * S.lam i) = y i) : S.root_span_scale a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.prime_weight_bound_of_uniform_estimate a
  refine limit_model_unique rep (h.limit_model_of_dist_div_tendsto_zero rep.1 ?_)
  have bound := h.tendsto_scaled_values_of_submodule_limit.2.2.add (tendsto_div_scale_of_bounded S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).exists_maximal_ideal_of_valuation).trans (by linarith)) (Nat.cast_nonneg _)

theorem comparison_map_eq_self {a a' : ℝ≥0} (h : x ∈ S.DifferentialComparisonFamily a) (ha : a + 1 ≤ a') : S.root_span_scale a' x = x := by
  obtain ⟨y, rep, scaled_pair_sum⟩ := h
  refine weight_projection_fixed rep ?_
  filter_upwards [scaled_pair_sum, eventually_one_le_scale_1 S] with i hi h₁
  refine Mri_100.BoundedFiltration.truncate_normalized_eq (hi.exists_computable_growth_exponent.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith

end Ari_102.number_field_zeta_condition.HeightConvergence
