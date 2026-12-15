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
  have mean : (fun i => (y' i).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    refine IsBigO.trans_isLittleO (.of_bound' (.of_forall fun i => ?_))
      (h.1.mean.abs_left.add (little_o_of_div_tendsto_zero S mab_100))
    have h₁ := abs_sub_abs_le_abs_sub (y' i).mul_volume_ball_le_lintegral_of_circle_average (y i).mul_volume_ball_le_lintegral_of_circle_average
    have h₂ := Mri_100.abs_sub_le_dist_of_normalized (pairing_singleton_eq_integral S.A) (y i) (y' i)
    rw [abs_sub_comm] at h₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)
  have exi_138 : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, weight_pos_and_ratio_ge S] with i hi hs
    rw [Real.norm_of_nonneg (S.d.degree_nonneg_of_rank_zero (fin i)), Real.norm_of_nonneg hs.le]
    exact (div_le_iff₀ hs).1 hi
  have adm : S.SmallRangeSequence y' := ⟨fin, ⟨ρ, scaled_pair_sum, hρ⟩, mean, exi_138⟩
  exact ⟨h.limit_model_of_dist_div_tendsto_zero adm mab_100, le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg adm).1 (height ε hε)⟩

theorem limit_model_unique (h : S.SubmoduleLimitModel y x) (h' : S.SubmoduleLimitModel y x') : x = x' := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  rfl

theorem normalized_distance_tendsto_zero (h : S.SubmoduleLimitModel y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.DifferentialComparisonFamily a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).prime_weight_bound_of_uniform_estimate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le
    (div_nonneg dist_nonneg (Nat.cast_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨z, sum_mul_vec_smul, hz⟩, close, hn⟩ := approx (ε / 3) (by positivity)
  filter_upwards [(h.tendsto_dist_lift sum_mul_vec_smul).eventually (gt_mem_nhds close), hz, hn] with i h₁ h₂ h₃
  have w : (z i).BoundedFiltration ((n i : ℝ≥0) : ℝ) :=
    h₂.exists_computable_growth_exponent.mono (by rw [NNReal.coe_natCast]; exact_mod_cast h₃)
  have two := Mri_100.dist_truncation_le_twice_1 (x := y i) w
  calc _ ≤ 2 * (dist (y i) (z i) / S.lam i) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right two (Nat.cast_nonneg _)
    _ < ε := by linarith

theorem exists_nearby_comparison (h : S.SubmoduleLimitModel y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.DifferentialComparisonFamily a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.SubmoduleLimitModel y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (n i) := by
  obtain ⟨ρ, scaled_pair_sum, -⟩ := h.1.range
  have fin := fun i => (h.1.fin i).prime_weight_bound_of_uniform_estimate (n i : ℝ≥0)
  have extend_pair_index := fun i => truncation_bounded (scaled_pair_sum i) (n i)
  have low : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ),
      S.d.D ((y i).prime_weight_bound_of_uniform_estimate (n i)) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ S.ht y + ε := fun ε hε => by
    filter_upwards [(ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg (S := S) h.1).1.eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε)), weight_pos_and_ratio_ge S] with i hi hs
    exact (div_le_div_of_nonneg_right (S.d.level_bound_antitone (h.1.fin i) _) hs.le).trans hi
  obtain ⟨rep, le⟩ := submodule_limit_of_approximation h fin extend_pair_index hn (normalized_distance_tendsto_zero h approx) low
  exact ⟨_, rep, le, extend_pair_index⟩

variable (S) in
theorem lambda_sq_is_big_o :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.bounded_basis_of_large_gap, eventually_one_le_scale R] with i hi blo_104
  have e : (R.J i ^ (1 / 20 : ℝ)) ^ 2 = R.J i ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, Nat.cast_pow, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← e]
  gcongr

theorem exists_bounded_filtered_lift (hx : x ∈ S.SublatticeShiftAndTailConditions) (h : S.SubmoduleLimitModel y x) :
    ∃ y', S.SubmoduleLimitModel y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y' i) (S.lam i ^ 2) := by
  obtain ⟨-, nonvanishing_on_closed_ball_of_frequently⟩ := hx
  refine exists_nearby_comparison h (n := fun i => S.lam i ^ 2) (lambda_sq_is_big_o S) fun ε hε => ?_
  obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 nonvanishing_on_closed_ball_of_frequently ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  refine ⟨a, z, ha, close, ?_⟩
  filter_upwards [(tendsto_lambda_at_top_1 S).eventually_ge_atTop (a : ℝ)] with i hi
  refine Nat.ceil_le.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (S.lam i))]

private theorem exists_weighted_local_family {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∀ᶠ i in (U : Filter ℕ), P k i) :
    ∃ κ : ℕ → ℕ, ∀ K, ∀ᶠ i in (U : Filter ℕ), K ≤ κ i ∧ P (κ i) i := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun K => ∀ j ≤ K, P j i) i, fun K => ?_⟩
  have all : ∀ᶠ i in (U : Filter ℕ), ∀ j ∈ {j | j ≤ K}, P j i :=
    (Set.finite_le_nat K).eventually_all.2 fun j _ => hP j
  filter_upwards [all, hU (eventually_ge_atTop K)] with i hi h_loc_7226
  exact ⟨Nat.le_findGreatest h_loc_7226 hi, Nat.findGreatest_spec (P := fun K => ∀ j ≤ K, P j i) h_loc_7226 hi _ le_rfl⟩

theorem exists_limit_model_of_approx (h : S.SubmoduleLimitModel y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.SublatticeShiftAndTailConditions, ∃ y', S.SubmoduleLimitModel y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.SubmoduleLimitModel y' x ∧ S.ht y' ≤ c := by
  have ε_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose x' inertia_action_of_finite_order y'' rep close low using fun k => approx _ (ε_pos k)
  choose z sum_mul_vec_smul hz scaled_pair_sum using fun k => exists_bounded_filtered_lift (inertia_action_of_finite_order k) (rep k)
  have good : ∀ k : ℕ, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z k i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
      S.d.D (z k i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k =>
    ((h.tendsto_dist_lift (sum_mul_vec_smul k)).eventually (gt_mem_nhds (close k))).and
      ((ResidueDerivationData.SmallRangeSequence.tendsto_height_and_nonneg (S := S) (sum_mul_vec_smul k).1).1.eventually (gt_mem_nhds ((hz k).trans_lt (low k))))
  obtain ⟨κ, hκ⟩ := exists_weighted_local_family R.hU good
  have small : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z (κ i) i) / S.lam i < ε ∧
      S.d.D (z (κ i) i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + ε := fun ε hε => by
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    filter_upwards [hκ K] with i ⟨hi, h₁, h₂⟩
    have : 1 / ((κ i : ℝ) + 1) < ε := (Nat.one_div_le_one_div hi).trans_lt hK
    exact ⟨h₁.trans this, h₂.trans (by linarith)⟩
  exact ⟨_, submodule_limit_of_approximation h (fun i => (sum_mul_vec_smul (κ i)).1.fin i) (fun i => scaled_pair_sum (κ i) i) (lambda_sq_is_big_o S)
    (tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (div_nonneg dist_nonneg (Nat.cast_nonneg _)),
      fun a ha => (small a ha).mono fun i hi => hi.1⟩) fun ε hε => (small ε hε).mono fun i hi => hi.2.le⟩

variable (S) in
theorem lipschitz_weight_projection (a : ℝ≥0) : LipschitzWith 1 (S.root_span_scale a) :=
  (pointed_metric_ultralimit.exists_hom_of_period_map _ 1 (S.lipschitz_scaled_projection a) (S.eventually_bounded_scaled_estimate a)).choose_spec.1

theorem weight_projection_fixed {a : ℝ≥0} (h : S.SubmoduleLimitModel y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).prime_weight_bound_of_uniform_estimate (a * S.lam i) = y i) : S.root_span_scale a x = x := by
  have centre := h.tendsto_scaled_values_of_submodule_limit.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  have bdd : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation 0 ≤ C := by
    refine ⟨C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩
    simpa [RealScaleEstimates.eventually_bounded_scaled_estimate, Mri_100.valuation_zero_2] using (S.lipschitz_scaled_projection a i).dist_le_mul (y i) 0
  have e : S.root_span_scale a (pointed_metric_ultralimit.mk ⟨y, ⟨C, hC⟩⟩) = pointed_metric_ultralimit.mk ⟨_, bdd⟩ :=
    (pointed_metric_ultralimit.exists_hom_of_period_map _ 1 (S.lipschitz_scaled_projection a) (S.eventually_bounded_scaled_estimate a)).choose_spec.2 _ _ fun _ => rfl
  refine e.trans (pointed_metric_ultralimit.scheme_with_ideal_mk_congr.2 (centre.congr' ?_))
  filter_upwards [keep] with i hi
  show dist (y i) (y i).exists_maximal_ideal_of_valuation / S.lam i = |1 / (S.lam i : ℝ)| * dist ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation (y i)
  rw [hi, abs_inv_mul_eq_div, dist_comm]

theorem comparison_map_eq_self {a a' : ℝ≥0} (h : x ∈ S.DifferentialComparisonFamily a) (ha : a + 1 ≤ a') : S.root_span_scale a' x = x := by
  obtain ⟨y, rep, hy⟩ := h
  refine weight_projection_fixed rep ?_
  filter_upwards [hy, eventually_one_le_scale_1 S] with i hi hl
  refine (hi.exists_computable_growth_exponent.mono ?_).truncate_normalized_eq
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₂ : (a : ℝ) + 1 ≤ a' := by exact_mod_cast ha
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (S.lam i))
  push_cast
  nlinarith

end Ari_102.number_field_zeta_condition.HeightConvergence
