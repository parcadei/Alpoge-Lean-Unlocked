import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace continuous_measure_criterion_1

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal)

def finite_set_weight_2 (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

lemma has_deriv_at_finite_set_weight (x : ℝ) : HasDerivAt finite_set_weight_2 (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_finite_set_weight : deriv finite_set_weight_2 = Real.smoothTransition :=
  funext fun x => (has_deriv_at_finite_set_weight x).deriv

lemma smooth_finite_set_weight : ContDiff ℝ ∞ finite_set_weight_2 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (has_deriv_at_finite_set_weight x).differentiableAt, ?_⟩
  rw [deriv_finite_set_weight]
  exact Real.smoothTransition.contDiff

lemma finite_set_weight_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : finite_set_weight_2 x = 0 := by
  unfold finite_set_weight_2
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

lemma finite_set_weight_nonneg (x : ℝ) : 0 ≤ finite_set_weight_2 x := by
  rcases le_total x 0 with hx | hx
  · rw [finite_set_weight_eq_zero_of_nonpos hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

lemma sub_one_le_weight {x : ℝ} (hx : 1 ≤ x) : x - 1 ≤ finite_set_weight_2 x := by
  unfold finite_set_weight_2
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..1, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable 1 x)
    (fun s hs => (Real.smoothTransition.one_of_one_le hs.1).ge)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

lemma effective_bound_of_prime_power_window : (2 : WithTop ℕ∞) ≤ ∞ := by simp

lemma cont_diff_radical_certificate (n : ℕ) : ContDiff ℝ ∞ (fun y : Space_1 n => exists_bounded_radical_certificate y) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

lemma hyperbolic_bound_nonneg {n : ℕ} (v : Space_1 n) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end continuous_measure_criterion_1

theorem continuous_measure_criterion_1 : core_uniqueness_1 := by
  intro exists_map_of_projective_relations n B Q hB hQ h_loc_7348
  obtain ⟨h_loc_490, ρ, h_le_6177, h_le_5360, h_loc_19504⟩ := hB
  obtain ⟨-, -, hchain, h_loc_16538⟩ := exists_map_of_projective_relations.mem_weight_subgroup_of_block_diagonal
  have h2 := continuous_measure_criterion_1.effective_bound_of_prime_power_window
  have hN := continuous_measure_criterion_1.cont_diff_radical_certificate n
  have hrs := h_le_6177.add hN.contDiffOn
  have hrc : ContinuousOn (fun y => ρ y + Hyperbolic_1.exists_bounded_radical_certificate y) B := hrs.continuousOn
  obtain ⟨c, hc⟩ := hQ.bddAbove_image (hrc.mono h_loc_7348)
  have h_loc_16318 : ∀ y ∈ Q, ρ y + Hyperbolic_1.exists_bounded_radical_certificate y ≤ c := fun y hy => hc (Set.mem_image_of_mem _ hy)
  set G : Set (Hyperbolic_1.Space_1 n) := B ∩ (fun y => ρ y + Hyperbolic_1.exists_bounded_radical_certificate y) ⁻¹' Set.Iio (c + 2)
    with h_loc_7129
  have hK := h_loc_19504 (c + 2)
  have h_le_6544 : {y ∈ B | ρ y ≤ c + 2} ⊆ B := fun y hy => hy.1
  have h_loc_18231 : IsClosed ({y ∈ B | ρ y ≤ c + 2} ∩
      (fun y => ρ y + Hyperbolic_1.exists_bounded_radical_certificate y) ⁻¹' Set.Iic (c + 2)) :=
    (hrc.mono h_le_6544).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have hK' := hK.of_isClosed_subset h_loc_18231 Set.inter_subset_left
  have hGK : G ⊆ {y ∈ B | ρ y ≤ c + 2} ∩ (fun y => ρ y + Hyperbolic_1.exists_bounded_radical_certificate y) ⁻¹' Set.Iic (c + 2) := by
    intro y hy
    have h0 := continuous_measure_criterion_1.hyperbolic_bound_nonneg y
    have h1 : ρ y + Hyperbolic_1.exists_bounded_radical_certificate y < c + 2 := hy.2
    exact ⟨⟨hy.1, by linarith⟩, Set.mem_Iic.2 h1.le⟩
  have h_mem_1715 := closure_minimal hGK h_loc_18231
  have h_loc_1296 : ∀ y ∈ B, ∀ v,
      Hyperbolic_1.mem_weight_subgroup_of_block_diagonal (fun z => continuous_measure_criterion_1.finite_set_weight_2 (ρ z + Hyperbolic_1.exists_bounded_radical_certificate z - c)) y v =
      Real.smoothTransition (ρ y + Hyperbolic_1.exists_bounded_radical_certificate y - c) *
        (Hyperbolic_1.mem_weight_subgroup_of_block_diagonal ρ y v + Hyperbolic_1.exists_bounded_radical_certificate v) +
      deriv Real.smoothTransition (ρ y + Hyperbolic_1.exists_bounded_radical_certificate y - c) *
        ‖Hyperbolic_1.exists_real_invertible_intertwiner (fun z => ((ρ z + Hyperbolic_1.exists_bounded_radical_certificate z - c : ℝ) : ℂ)) y v‖ ^ 2 := by
    intro y hy v
    have h_mem_134 : ContDiffAt ℝ 2 ρ y := (h_le_6177.contDiffAt (h_loc_490.mem_nhds hy)).of_le h2
    have h_loc_11452 : ContDiffAt ℝ 2 (fun z : Hyperbolic_1.Space_1 n => Hyperbolic_1.exists_bounded_radical_certificate z) y :=
      hN.contDiffAt.of_le h2
    have h_loc_23522 : ContDiffAt ℝ 2 (fun z => ρ z + Hyperbolic_1.exists_bounded_radical_certificate z) y := h_mem_134.add h_loc_11452
    have e1 := exists_map_of_projective_relations.second.second_derivative_rule n (fun z => ρ z + Hyperbolic_1.exists_bounded_radical_certificate z) (fun _ => c) c y v h_loc_23522
      contDiffAt_const
    have e2 := exists_map_of_projective_relations.second.second_derivative_rule n ρ Hyperbolic_1.exists_bounded_radical_certificate c y v h_mem_134 h_loc_11452
    have spe_100 : Hyperbolic_1.mem_weight_subgroup_of_block_diagonal (fun z => ρ z + Hyperbolic_1.exists_bounded_radical_certificate z - c) y v =
        Hyperbolic_1.mem_weight_subgroup_of_block_diagonal ρ y v + Hyperbolic_1.exists_bounded_radical_certificate v := by
      have := e1.2.1
      rw [e1.2.2.2.1, e2.1, (h_loc_16538 n y v).1] at this
      calc Hyperbolic_1.mem_weight_subgroup_of_block_diagonal (fun z => ρ z + Hyperbolic_1.exists_bounded_radical_certificate z - c) y v = _ := this
        _ = _ := by ring
    have hfy : ContDiffAt ℝ 2 (fun z => ρ z + Hyperbolic_1.exists_bounded_radical_certificate z - c) y := h_loc_23522.sub contDiffAt_const
    have finite_prime_condition_of_max_valuation_diff := hchain (Hyperbolic_1.Space_1 n) continuous_measure_criterion_1.finite_set_weight_2 (fun z => ρ z + Hyperbolic_1.exists_bounded_radical_certificate z - c) y v
      hfy (continuous_measure_criterion_1.smooth_finite_set_weight.contDiffAt.of_le h2)
    rw [continuous_measure_criterion_1.deriv_finite_set_weight, spe_100] at finite_prime_condition_of_max_valuation_diff
    exact finite_prime_condition_of_max_valuation_diff
  refine ⟨G, fun y => continuous_measure_criterion_1.finite_set_weight_2 (ρ y + Hyperbolic_1.exists_bounded_radical_certificate y - c),
    hrc.isOpen_inter_preimage h_loc_490 isOpen_Iio, ?_, hK'.of_isClosed_subset isClosed_closure h_mem_1715,
    fun y hy => (h_mem_1715 hy).1.1, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨h_loc_7348 hy, show ρ y + Hyperbolic_1.exists_bounded_radical_certificate y < c + 2 by linarith [h_loc_16318 y hy]⟩
  · exact continuous_measure_criterion_1.smooth_finite_set_weight.comp_contDiffOn (hrs.sub contDiffOn_const)
  · intro y hy
    exact continuous_measure_criterion_1.finite_set_weight_eq_zero_of_nonpos (by linarith [h_loc_16318 y hy])
  · intro y hy
    refine ⟨continuous_measure_criterion_1.finite_set_weight_nonneg _, fun v => ?_⟩
    rw [h_loc_1296 y hy v]
    have h1 := Real.smoothTransition.nonneg (ρ y + Hyperbolic_1.exists_bounded_radical_certificate y - c)
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + Hyperbolic_1.exists_bounded_radical_certificate y - c)
    have h3 := h_le_5360 y hy v
    have h4 := continuous_measure_criterion_1.hyperbolic_bound_nonneg v
    exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg hd (sq_nonneg _))
  · intro y hy
    have hy2 : 2 ≤ ρ y + Hyperbolic_1.exists_bounded_radical_certificate y - c := by
      have h : ¬ (ρ y + Hyperbolic_1.exists_bounded_radical_certificate y < c + 2) := fun h => hy.2 ⟨hy.1, h⟩
      linarith [not_lt.1 h]
    have hr1 := continuous_measure_criterion_1.sub_one_le_weight (by linarith : (1 : ℝ) ≤ ρ y + Hyperbolic_1.exists_bounded_radical_certificate y - c)
    refine ⟨by linarith, fun v => ?_⟩
    rw [h_loc_1296 y hy.1 v, Real.smoothTransition.one_of_one_le (by linarith)]
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + Hyperbolic_1.exists_bounded_radical_certificate y - c)
    have h3 := h_le_5360 y hy.1 v
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _)))
    linarith

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
