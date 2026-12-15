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

theorem filter_condition_of_submodule_limit (h : S.SubmoduleLimitModel y x.1) : residue_sequence_condition S y := by
  intro ε hε
  obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', h', outside_exceptional_primes⟩ := Set.mem_iUnion.1 hx'
  have hlim := (ResidueDerivationData.SubmoduleLimitModel.tendsto_dist_lift h h').eventually (gt_mem_nhds hd)
  refine ⟨a + 1, ?_⟩
  filter_upwards [hlim, outside_exceptional_primes, RealScaleEstimates.eventually_one_le_scale_1 S] with i hi hl h1
  refine ⟨y' i, hl.exists_computable_growth_exponent.mono ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ a * S.lam i by positivity)
    push_cast
    nlinarith
  · rw [div_lt_iff₀ (by linarith)] at hi
    exact hi.le

theorem exists_limit_model_of_coprime_sequences (h : S.SmallRangeSequence y) (ht : residue_sequence_condition S y) : ∃ x : S.X, S.SubmoduleLimitModel y x.1 := by
  obtain ⟨c, hc⟩ := ht 1 one_pos
  obtain ⟨x, hx⟩ := ResidueDerivationData.SmallRangeSequence.differential_cover_transform h ⟨(c : ℝ) + 1, by
    filter_upwards [hc] with i ⟨v, wed_100, hd⟩
    have e : MetricCone.isi_100 (y i) ≤ dist (y i) v + MetricCone.isi_100 v := dist_triangle _ _ _
    have := wed_100.exists_uniform_weight_power_bound (by positivity) (RealScaleEstimates.pairing_singleton_eq_integral S.A).le
    nlinarith⟩
  refine ⟨(⟨x, ResidueDerivationData.SubmoduleLimitModel.inertia_action_of_finite_order hx fun ε hε => ?_⟩ : S.SublatticeShiftAndTailConditions), hx⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (by positivity)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with i ⟨v, wed_100, hd⟩
  have := dist_approximation_le_1 (r := c * (S.lam i : ℝ≥0)) (by push_cast; exact wed_100) (y i)
  linarith

theorem submodule_limit_unique (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y x'.1) : x = x' := by
  obtain ⟨-, p, hp⟩ := h
  obtain ⟨-, p', hp'⟩ := h'
  exact Subtype.ext (hp.trans hp'.symm)

theorem tendsto_scaled_dist_2 (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).exists_maximal_ideal_of_valuation (t • (y' i).exists_maximal_ideal_of_valuation) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := by
  obtain ⟨z, hz, -, hd, -⟩ := h'.smul t
  have e₀ : Tendsto (fun i => dist (y i) (z i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := h.tendsto_dist_lift hz
  have e₃ : Tendsto (fun i => (2 : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    RealScaleEstimates.tendsto_div_scale_of_bounded S (c := 2) (Eventually.of_forall fun _ => by norm_num)
  have e : Tendsto (fun i => (dist (y i) (y i).exists_maximal_ideal_of_valuation + t * dist (y' i) (y' i).exists_maximal_ideal_of_valuation + 2) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    have := (h.tendsto_scaled_values_of_submodule_limit.2.2.add (h'.tendsto_scaled_values_of_submodule_limit.2.2.const_mul (t : ℝ))).add e₃
    simp only [mul_zero, add_zero] at this
    refine this.congr fun i => ?_
    ring
  have key : ∀ i, |dist (y i).exists_maximal_ideal_of_valuation (t • (y' i).exists_maximal_ideal_of_valuation) - dist (y i) (z i)| ≤
      dist (y i) (y i).exists_maximal_ideal_of_valuation + t * dist (y' i) (y' i).exists_maximal_ideal_of_valuation + 2 := fun i => by
    have h₁ := dist_dist_dist_le (y i).exists_maximal_ideal_of_valuation (t • (y' i).exists_maximal_ideal_of_valuation) (y i) (z i)
    have h₂ := dist_triangle (t • (y' i).exists_maximal_ideal_of_valuation) (t • y' i) (z i)
    rw [MetricCone.dist_smul_smul_1, dist_comm (y' i).exists_maximal_ideal_of_valuation] at h₂
    rw [Real.dist_eq] at h₁
    linarith [hd i, dist_comm (y i).exists_maximal_ideal_of_valuation (y i), dist_comm (y' i).exists_maximal_ideal_of_valuation (y' i),
      dist_comm (t • y' i) (z i)]
  have d : Tendsto (fun i => (dist (y i).exists_maximal_ideal_of_valuation (t • (y' i).exists_maximal_ideal_of_valuation) - dist (y i) (z i)) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) e
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (key i) (Nat.cast_nonneg _)
  simpa [sub_div] using e₀.add d

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem odd_width_is_big_o (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine (Asymptotics.IsBigO.of_bound (c : ℝ) (hk.mono fun i hi => ?_)).trans
    (RealScaleEstimates.lambda_is_big_o_tenth S)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  exact hi

private theorem height_is_big_o_of_le (h : S.SmallRangeSequence y) (fin : ∀ i, S.A.type_a_weight_parity_condition (y' i))
    (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  refine (Asymptotics.isBigO_of_le _ fun i => ?_).trans h.height
  rw [Real.norm_of_nonneg (S.d.degree_nonneg_of_rank_zero (fin i)), Real.norm_of_nonneg (S.d.degree_nonneg_of_rank_zero (h.fin i))]
  exact le i

private theorem projection_action_is_little_o (y : ℕ → S.A.M.F) :
    (fun i => (ring_complexity_filtration_1 (a i) (k i) (y i)).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine RealScaleEstimates.little_o_of_div_tendsto_zero S (RealScaleEstimates.tendsto_div_scale_of_bounded S (c := 1)
    (Eventually.of_forall fun i => ?_))
  exact abs_filtration_coordinate_le_one _ _ _ (RealScaleEstimates.pairing_singleton_eq_integral S.A)

theorem ring_filtration_limit (h : S.SmallRangeSequence y)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ summand_witt_lift : S.X, S.SubmoduleLimitModel (fun i => ring_complexity_filtration_1 (a i) (k i) (y i)) summand_witt_lift.1 := by
  have hm := RealScaleEstimates.pairing_singleton_eq_integral S.A
  obtain ⟨ρ, hρ, -⟩ := h.range
  have fin := fun i => ring_filtration_weight_parity (S := S) (a i) (k i) (h.fin i)
  refine exists_limit_model_of_coprime_sequences ⟨fin, ⟨fun i => 2 * k i + 1, fun i => ring_filtration_bounded_integral _ _ hm (hρ i),
    odd_width_is_big_o hk⟩, projection_action_is_little_o y, height_is_big_o_of_le h fin fun i => ?_⟩ fun ε hε => ?_
  · have := lattice_degree_add_ring_degree (S := S) (a i) (k i) (hρ i)
    have := S.d.degree_nonneg_of_rank_zero (lattice_filtration_weight_parity (S := S) (a i) (k i) (h.fin i))
    linarith
  · refine ⟨c, hk.mono fun i hi => ⟨ring_complexity_filtration_1 (a i) (k i) (y i),
      (ring_filtration_bounded (a i) (k i) (y i) hm).mono ?_, ?_⟩⟩
    · push_cast at hi ⊢
      linarith
    · rw [dist_self]
      exact mul_nonneg hε.le (by positivity)

theorem lattice_filtration_limit (h : S.SubmoduleLimitModel y x.1)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ real_coordinates : S.X, S.SubmoduleLimitModel (fun i => lattice_filtration (a i) (k i) (y i)) real_coordinates.1 := by
  have hm := RealScaleEstimates.pairing_singleton_eq_integral S.A
  obtain ⟨ρ, hρ, h_loc_22068⟩ := h.1.range
  have fin := fun i => lattice_filtration_weight_parity (S := S) (a i) (k i) (h.1.fin i)
  refine exists_limit_model_of_coprime_sequences ⟨fin, ⟨fun i => ρ i + (2 * k i + 1), fun i => lattice_filtration_bounded_integral _ _ hm (hρ i),
    (h_loc_22068.add (odd_width_is_big_o hk)).congr_left fun i => by push_cast; ring⟩,
    (h.1.mean.sub (projection_action_is_little_o (a := a) (k := k) y)).congr_left fun i => ?_,
    height_is_big_o_of_le h.1 fin fun i => ?_⟩
    fun ε hε => ?_
  · have := filtration_sum_projection (lattice_filtration (a i) (k i) (y i)) (ring_complexity_filtration_1 (a i) (k i) (y i))
    rw [filtration_components_add] at this
    linarith
  · have := lattice_degree_add_ring_degree (S := S) (a i) (k i) (hρ i)
    have := S.d.degree_nonneg_of_rank_zero (ring_filtration_weight_parity (S := S) (a i) (k i) (h.1.fin i))
    linarith
  · obtain ⟨c', hc'⟩ := filter_condition_of_submodule_limit h ε hε
    refine ⟨c' + c, (hc'.and hk).mono fun i ⟨⟨v, wed_100, hd⟩, hi⟩ => ?_⟩
    obtain ⟨w, hw, h_loc_18223⟩ := exists_bounded_lattice_approximation (a i) (k i) (y i) hm wed_100
    refine ⟨w, hw.mono ?_, h_loc_18223.trans hd⟩
    push_cast at hi ⊢
    linarith

theorem exists_limit_lift_of_minimal_height (h : S.SubmoduleLimitModel y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ summand_witt_lift : S.X, S.SubmoduleLimitModel (fun i => ring_complexity_filtration_1 (a i) (k i) (y i)) summand_witt_lift.1 ∧
      ∀ z, S.valuation_estimate_of_local_coordinates.Top (P₀ R) z → S.point_pair_value x z = S.D x →
      S.ht (fun i => ring_complexity_filtration_1 (a i) (k i) (y i)) ≤ S.point_pair_value summand_witt_lift z := by
  obtain ⟨summand_witt_lift, hm⟩ := ring_filtration_limit (a := a) h.1 hk
  obtain ⟨real_coordinates, hr⟩ := lattice_filtration_limit (a := a) h hk
  have hc : ∀ᶠ i in (R.U : Filter ℕ), filtration_pair_condition_1 (lattice_filtration (a i) (k i) (y i)) (ring_complexity_filtration_1 (a i) (k i) (y i)) :=
    Eventually.of_forall fun i => lattice_ring_filtration_pair _ _ _
  have height_bound_scaled_monomial : (fun i => lattice_filtration (a i) (k i) (y i) ⊞₂ ring_complexity_filtration_1 (a i) (k i) (y i)) = y :=
    funext fun i => filtration_components_add _ _ _
  have hx : MetricConeWithPairing.box real_coordinates summand_witt_lift = x := by
    have hs := (hr.box hm).1
    rw [height_bound_scaled_monomial] at hs
    exact submodule_limit_unique hs h
  refine ⟨summand_witt_lift, hm, fun z hz hb => ?_⟩
  have h_loc_19600 := hr.height_add_of_compatible hm hc
  rw [height_bound_scaled_monomial] at h_loc_19600
  have h_loc_1002 := hr.point_pair_value_add_left hm hc z
  rw [hx] at h_loc_1002
  have h₁ : S.point_pair_value real_coordinates z ≤ S.D real_coordinates := hz real_coordinates
  have h₂ := S.degree_le_height_of_limit_model hr
  linarith

end Ari_102.number_field_zeta_condition.NumberFieldApproximationData
