module

public import P.ShiftFiltrationBound_M65033
import P.PairingSingletonEqIntegral_M11882
import P.EventuallyOneLeScale_M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition.NumberFieldApproximationData
open MetricCone Mri_100 ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def residue_sequence_condition (S : ResidueDerivationData R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.BoundedFiltration (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem filter_condition_of_submodule_limit (h : S.SubmoduleLimitModel y x.1) : residue_sequence_condition S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.limit_model_initial_term.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.eventually_one_le_scale_1] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.compatible_add_and_sub y i).prime_weight_bound_of_uniform_estimate c, mul_comm (c : ℝ) _ ▸ (bounded_filtration_truncate _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [MetricCone.dist_smul_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem exists_limit_model_of_coprime_sequences (h : S.SmallRangeSequence y) (ht : residue_sequence_condition S y) : ∃ x : S.X, S.SubmoduleLimitModel y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.SubmoduleLimitModel y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine SmallRangeSequence.differential_cover_transform h ⟨1 + c, hc.mono fun i ⟨v, wed_100, mab_100⟩ => ?_⟩
    have short := wed_100.exists_uniform_weight_power_bound (by positivity) (RealScaleEstimates.pairing_singleton_eq_integral S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add mab_100 short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.inertia_action_of_finite_order fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, wed_100, mab_100⟩ => (dist_approximation_le_1 wed_100 _).trans (by linarith)⟩

theorem submodule_limit_unique (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)

theorem tendsto_scaled_dist_2 (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).exists_maximal_ideal_of_valuation (t • (y' i).exists_maximal_ideal_of_valuation) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, mab_100, -⟩ := h'.smul t
  have err := (h.tendsto_scaled_values_of_submodule_limit.2.2.add (h'.tendsto_scaled_values_of_submodule_limit.2.2.const_mul (t : ℝ))).add
    (RealScaleEstimates.tendsto_div_scale_of_bounded S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.tendsto_dist_lift rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).exists_maximal_ideal_of_valuation), mab_100 i, MetricCone.dist_smul_smul t (y' i) (y' i).exists_maximal_ideal_of_valuation]

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem odd_width_is_big_o (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (RealScaleEstimates.lambda_is_big_o_tenth S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi

private theorem height_is_big_o_of_le (h : S.SmallRangeSequence y) (fin : ∀ i, S.A.type_a_weight_parity_condition (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.degree_nonneg_of_rank_zero (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height

private theorem projection_action_is_little_o (y : ℕ → S.A.M.F) :
    (fun i => (ring_complexity_filtration_1 (a i) (k i) (y i)).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  RealScaleEstimates.little_o_of_div_tendsto_zero S (RealScaleEstimates.tendsto_div_scale_of_bounded S (.of_forall fun _ => abs_filtration_coordinate_le_one _ _ _ (RealScaleEstimates.pairing_singleton_eq_integral S.A)))

theorem ring_filtration_limit (h : S.SmallRangeSequence y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ summand_witt_lift : S.X, S.SubmoduleLimitModel (fun i => ring_complexity_filtration_1 (a i) (k i) (y i)) summand_witt_lift.1 := by
  obtain ⟨ρ, scaled_pair_sum, -⟩ := h.range
  have fin := fun i => ring_filtration_weight_parity (a i) (k i) (h.fin i)
  refine exists_limit_model_of_coprime_sequences ⟨fin, ⟨_, fun i => ring_filtration_bounded_integral _ _ (RealScaleEstimates.pairing_singleton_eq_integral S.A) (scaled_pair_sum i), odd_width_is_big_o hk⟩,
    projection_action_is_little_o y, height_is_big_o_of_le h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (ring_filtration_bounded _ (k i) _ (RealScaleEstimates.pairing_singleton_eq_integral S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [lattice_degree_add_ring_degree (a i) (k i) (scaled_pair_sum i), S.d.degree_nonneg_of_rank_zero (lattice_filtration_weight_parity (a i) (k i) (h.fin i))]

theorem lattice_filtration_limit (h : S.SubmoduleLimitModel y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ real_coordinates : S.X, S.SubmoduleLimitModel (fun i => lattice_filtration (a i) (k i) (y i)) real_coordinates.1 := by
  obtain ⟨ρ, scaled_pair_sum, hρ⟩ := h.1.range
  have fin := fun i => lattice_filtration_weight_parity (a i) (k i) (h.1.fin i)
  refine exists_limit_model_of_coprime_sequences ⟨fin, ⟨_, fun i => lattice_filtration_bounded_integral _ _ (RealScaleEstimates.pairing_singleton_eq_integral S.A) (scaled_pair_sum i), ?_⟩, ?_,
    height_is_big_o_of_le h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (odd_width_is_big_o hk)
  · refine (h.1.mean.sub (projection_action_is_little_o (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← filtration_sum_projection, filtration_components_add]
  · linarith [lattice_degree_add_ring_degree (a i) (k i) (scaled_pair_sum i), S.d.degree_nonneg_of_rank_zero (ring_filtration_weight_parity (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := filter_condition_of_submodule_limit h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, wed_100, mab_100⟩ hi
    obtain ⟨w, hw, valuation_aeval_lt_one_iff_specialize⟩ := exists_bounded_lattice_approximation (a i) (k i) (y i) (RealScaleEstimates.pairing_singleton_eq_integral S.A) wed_100
    exact ⟨w, hw.mono (by push_cast; linarith), valuation_aeval_lt_one_iff_specialize.trans mab_100⟩

theorem exists_limit_lift_of_minimal_height (h : S.SubmoduleLimitModel y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ summand_witt_lift : S.X, S.SubmoduleLimitModel (fun i => ring_complexity_filtration_1 (a i) (k i) (y i)) summand_witt_lift.1 ∧ ∀ z, S.valuation_estimate_of_local_coordinates.Top (P₀ R) z → S.point_pair_value x z = S.D x →
      S.ht (fun i => ring_complexity_filtration_1 (a i) (k i) (y i)) ≤ S.point_pair_value summand_witt_lift z := by
  obtain ⟨summand_witt_lift, hm⟩ := ring_filtration_limit (a := a) h.1 hk
  obtain ⟨real_coordinates, hr⟩ := lattice_filtration_limit (a := a) h hk
  refine ⟨summand_witt_lift, hm, fun z top eq_zero_of_mem_kernel => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), filtration_pair_condition_1 (lattice_filtration (a i) (k i) (y i)) (ring_complexity_filtration_1 (a i) (k i) (y i)) :=
    .of_forall fun i => lattice_ring_filtration_pair _ _ _
  have eventually_uniform_galois_estimate := hr.height_add_of_compatible hm chain
  have sum := (hr.box hm).1
  simp only [filtration_components_add] at eventually_uniform_galois_estimate sum
  obtain rfl : x = real_coordinates ⊞ summand_witt_lift := submodule_limit_unique h sum
  have com_108 : S.point_pair_value real_coordinates z ≤ S.D real_coordinates := top real_coordinates
  linarith [hr.point_pair_value_add_left hm chain z, S.degree_le_height_of_limit_model hr, show S.ht (fun i => y i) = S.ht y from rfl]

end Ari_102.number_field_zeta_condition.NumberFieldApproximationData
