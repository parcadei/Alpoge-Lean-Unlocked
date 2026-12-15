import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open Metric Set Filter Topology

namespace w_arith.Hyperbolic_1

private lemma cont_diff_polynomial_eval_2 {M : ℕ} (p : MvPolynomial (Fin M) ℂ) :
    ContDiff ℂ 1 fun v : Space_1 M => MvPolynomial.eval v p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℂ 1 fun _ : Space_1 M => c)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private lemma eval_smul_of_homogeneous_ternary {M e : ℕ} {p : MvPolynomial (Fin M) ℂ} (hp : p.IsHomogeneous e)
    (c : ℂ) (v : Space_1 M) : MvPolynomial.eval (c • v) p = c ^ e * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = e := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [exists_weighted_homogeneous_monic_relation]
  ring

private lemma norm_sq_le_coordinate_bound {N : ℕ} (v : Space_1 N) : ‖v‖ ^ 2 ≤ exists_bounded_radical_certificate v := by
  have h0 : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (exists_bounded_radical_certificate v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.le_sqrt (norm_nonneg _) h0]
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (exists_bounded_radical_certificate v) ^ 2 := by gcongr
    _ = exists_bounded_radical_certificate v := Real.sq_sqrt h0

private lemma quadratic_sum_le_card_mul_norm_sq {N : ℕ} (v : Space_1 N) : exists_bounded_radical_certificate v ≤ N * ‖v‖ ^ 2 := by
  unfold exists_bounded_radical_certificate
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma star_dot_self {N : ℕ} (v : Space_1 N) : star v ⬝ᵥ v = (exists_bounded_radical_certificate v : ℂ) := by
  unfold exists_bounded_radical_certificate dotProduct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.conj_mul']

private lemma gauge_pos_of_ne_zero {N : ℕ} {v : Space_1 N} (wed_100 : v ≠ 0) : 0 < exists_bounded_radical_certificate v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp wed_100
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma fiber_integral_sum_smul {N : ℕ} (y V : Space_1 N) (c : ℂ) : measurable_fiber_integral_sum y (c • V) = ‖c‖ ^ 2 * measurable_fiber_integral_sum y V := by
  have h1 : exists_bounded_radical_certificate (c • V) = ‖c‖ ^ 2 * exists_bounded_radical_certificate V := by
    unfold exists_bounded_radical_certificate
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_pow]
  unfold measurable_fiber_integral_sum
  rw [h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma fiber_integral_at_origin (hG : PrimeFamilyEstimates) {N : ℕ} {X F : ℂ → Space_1 N} {q : ℂ → ℂ}
    (hX : X =ᶠ[𝓝 0] fun z => q z • F z) (hq : DifferentiableAt ℂ q 0) (tan_101 : q 0 ≠ 0)
    (hF : DifferentiableAt ℂ F 0) (hF0 : F 0 ≠ 0) :
    measurable_fiber_integral_sum (X 0) (deriv X 0) = measurable_fiber_integral_sum (F 0) (deriv F 0) := by
  have h0 : X 0 = q 0 • F 0 := hX.eq_of_nhds
  have hd : deriv X 0 = q 0 • deriv F 0 + deriv q 0 • F 0 := by
    rw [hX.deriv_eq]
    exact (hq.hasDerivAt.smul hF.hasDerivAt).deriv
  rw [h0, hd]
  exact (((hG N 0).2 (F 0) hF0).2 (deriv F 0)).2.2.2 (q 0) (deriv q 0) tan_101

private lemma homogeneous_map_derivative_bound (hG : PrimeFamilyEstimates) {M N e : ℕ} (b : Fin N → MvPolynomial (Fin M) ℂ)
    (hb : ∀ i, (b i).IsHomogeneous e) {G : ℂ → Space_1 M} (h_loc_19712 : DifferentiableAt ℂ G 0) (hne_106 : G 0 ≠ 0)
    (hbG : (fun l => MvPolynomial.eval (G 0) (b l)) ≠ 0) :
    measurable_fiber_integral_sum (fun l => MvPolynomial.eval (G 0) (b l)) (deriv (fun z l => MvPolynomial.eval (G z) (b l)) 0) ≤
      N * ‖fderiv ℂ (fun v : Space_1 M => fun l => MvPolynomial.eval v (b l)) (G 0)‖ ^ 2 * exists_bounded_radical_certificate (G 0) /
        exists_bounded_radical_certificate (fun l => MvPolynomial.eval (G 0) (b l)) * measurable_fiber_integral_sum (G 0) (deriv G 0) := by
  set pair_indexed_matrix : Space_1 M → Space_1 N := fun v l => MvPolynomial.eval v (b l) with h_arg_5208
  set v := G 0 with wed_100
  set L := fderiv ℂ pair_indexed_matrix v with hL
  have weight_le : ContDiff ℂ 1 pair_indexed_matrix := contDiff_pi.2 fun l => cont_diff_polynomial_eval_2 (b l)
  have h_diff_59 : Differentiable ℂ pair_indexed_matrix := weight_le.differentiable (by norm_num)
  set κ : ℂ := -(star v ⬝ᵥ deriv G 0) / (exists_bounded_radical_certificate v : ℂ) with hκ
  set c : ℂ → ℂ := fun z => 1 + κ * z with hc
  set W : Space_1 M := deriv G 0 + κ • v with hW
  have hcd : HasDerivAt c κ 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul κ).const_add 1
    convert h using 1
    · rfl
    · simp
  have h_loc_2815 : HasDerivAt (fun z => c z • G z) W 0 := by
    have h := hcd.smul h_loc_19712.hasDerivAt
    have e : c 0 • deriv G 0 + κ • G 0 = W := by simp [hc, hW, wed_100]
    rw [e] at h
    exact h
  have h_loc_6618 : HasDerivAt (fun z => pair_indexed_matrix (c z • G z)) (L W) 0 := by
    have h1 := (h_diff_59 v).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) h_loc_2815 (by simp [hc, wed_100])
    exact h1
  have h_loc_11915 : (fun z => pair_indexed_matrix (c z • G z)) = fun z => c z ^ e • pair_indexed_matrix (G z) := by
    funext z l
    simp [h_arg_5208, eval_smul_of_homogeneous_ternary (hb l)]
  have h_diff_80 : DifferentiableAt ℂ (fun z => pair_indexed_matrix (G z)) 0 := (h_diff_59 _).comp (0 : ℂ) h_loc_19712
  have hF0 : pair_indexed_matrix (G 0) ≠ 0 := hbG
  have h_loc_14307 : measurable_fiber_integral_sum (pair_indexed_matrix (G 0)) (deriv (fun z => pair_indexed_matrix (G z)) 0) = measurable_fiber_integral_sum (pair_indexed_matrix (G 0)) (L W) := by
    have := fiber_integral_at_origin hG (X := fun z => pair_indexed_matrix (c z • G z)) (F := fun z => pair_indexed_matrix (G z))
      (q := fun z => c z ^ e) (Filter.EventuallyEq.of_eq h_loc_11915) (hcd.differentiableAt.pow e) (by simp [hc]) h_diff_80 hF0
    rw [← this, h_loc_6618.deriv]
    simp [hc]
  have height_cons_one_le_sum : 0 < exists_bounded_radical_certificate v := gauge_pos_of_ne_zero hne_106
  have h_lt_510 : 0 < exists_bounded_radical_certificate (pair_indexed_matrix (G 0)) := gauge_pos_of_ne_zero hF0
  have h_loc_2977 : star v ⬝ᵥ W = 0 := by
    rw [hW, dotProduct_add, dotProduct_smul, star_dot_self, hκ, smul_eq_mul]
    have : (exists_bounded_radical_certificate v : ℂ) ≠ 0 := by exact_mod_cast height_cons_one_le_sum.ne'
    field_simp
    ring
  have h_mem_1994 : measurable_fiber_integral_sum v W = exists_bounded_radical_certificate W / exists_bounded_radical_certificate v := by
    unfold measurable_fiber_integral_sum
    rw [h_loc_2977, norm_zero]
    field_simp
    ring
  have hinv : measurable_fiber_integral_sum v W = measurable_fiber_integral_sum v (deriv G 0) := by
    have := (((hG M 0).2 v hne_106).2 (deriv G 0)).2.2.2 1 κ one_ne_zero
    simpa [hW] using this
  have hbound : measurable_fiber_integral_sum (pair_indexed_matrix (G 0)) (L W) ≤ exists_bounded_radical_certificate (L W) / exists_bounded_radical_certificate (pair_indexed_matrix (G 0)) :=
    (((hG N 0).2 (pair_indexed_matrix (G 0)) hF0).2 (L W)).2.2.1
  have residue_constant_3 : exists_bounded_radical_certificate (L W) ≤ N * ‖L‖ ^ 2 * exists_bounded_radical_certificate W := by
    calc exists_bounded_radical_certificate (L W) ≤ N * ‖L W‖ ^ 2 := quadratic_sum_le_card_mul_norm_sq _
      _ ≤ N * (‖L‖ ^ 2 * ‖W‖ ^ 2) := by
          gcongr
          rw [← mul_pow]
          gcongr
          exact L.le_opNorm W
      _ ≤ N * (‖L‖ ^ 2 * exists_bounded_radical_certificate W) := by gcongr; exact norm_sq_le_coordinate_bound W
      _ = N * ‖L‖ ^ 2 * exists_bounded_radical_certificate W := by ring
  have h_loc_21665 : exists_bounded_radical_certificate W = exists_bounded_radical_certificate v * measurable_fiber_integral_sum v (deriv G 0) := by
    rw [← hinv, h_mem_1994]; field_simp
  show measurable_fiber_integral_sum (pair_indexed_matrix (G 0)) (deriv (fun z => pair_indexed_matrix (G z)) 0) ≤ N * ‖L‖ ^ 2 * exists_bounded_radical_certificate v / exists_bounded_radical_certificate (pair_indexed_matrix (G 0)) * measurable_fiber_integral_sum v (deriv G 0)
  rw [h_loc_14307]
  calc measurable_fiber_integral_sum (pair_indexed_matrix (G 0)) (L W) ≤ exists_bounded_radical_certificate (L W) / exists_bounded_radical_certificate (pair_indexed_matrix (G 0)) := hbound
    _ ≤ N * ‖L‖ ^ 2 * exists_bounded_radical_certificate W / exists_bounded_radical_certificate (pair_indexed_matrix (G 0)) := by gcongr
    _ = N * ‖L‖ ^ 2 * exists_bounded_radical_certificate v / exists_bounded_radical_certificate (pair_indexed_matrix (G 0)) * measurable_fiber_integral_sum v (deriv G 0) := by rw [h_loc_21665]; ring

private lemma exists_holomorphic_factorization {M : ℕ} {S : Set (Space_1 M)} (hS : bounded_height_set S) {Y : ℂ → Space_1 M}
    (hY : DifferentiableOn ℂ Y (ball 0 1)) (h_mem_152 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ insert 0 S) (h_mem_1528 : Y 0 ≠ 0) :
    ∃ (G : ℂ → Space_1 M) (p : ℂ → ℂ), DifferentiableOn ℂ G (ball 0 (1 / 2)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) ∧ G 0 = Y 0 ∧ DifferentiableAt ℂ p 0 ∧ p 0 = 1 ∧
        Y =ᶠ[𝓝 0] fun z => p z • G z := by
  set U : Set ℂ := closedBall 0 (1 / 2) with hU
  have h_loc_2730 : U ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have h_loc_20638 : AnalyticOnNhd ℂ Y (ball 0 1) := hY.analyticOnNhd isOpen_ball
  have h_loc_6961 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_cont_56 : ContinuousAt Y 0 := (h_loc_20638 0 h_loc_6961).continuousAt
  have h_le_1496 : MeromorphicOn Y (ball 0 1) := h_loc_20638.meromorphicOn
  have h_ne_151 : meromorphicOrderAt Y 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h_le_1496 0 h_loc_6961)]
    exact nhdsWithin_le_nhds (h_cont_56.eventually_ne h_mem_1528)
  have h_loc_11950 : ∀ u : U, meromorphicOrderAt Y u ≠ ⊤ := fun u =>
    h_le_1496.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 1).isPreconnected h_loc_6961 (h_loc_2730 u.2) h_ne_151
  obtain ⟨g, hga, hgne, h_loc_14390⟩ := (h_le_1496.mono_set h_loc_2730).extract_zeros_poles h_loc_11950
    ((MeromorphicOn.divisor Y U).finiteSupport (isCompact_closedBall 0 (1 / 2)))
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ MeromorphicOn.divisor Y U u
  have hnz : Y ⁻¹' {0}ᶜ ∈ codiscreteWithin U :=
    codiscreteWithin_mono h_loc_2730 (h_loc_20638.preimage_zero_mem_codiscreteWithin h_mem_1528 h_loc_6961
      ⟨⟨0, h_loc_6961⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩)
  set T : Set ℂ := {z | Y z = (P • g) z} ∩ Y ⁻¹' {0}ᶜ
  have hT : T ∈ codiscreteWithin U := Filter.inter_mem h_loc_14390 hnz
  have h_loc_6865 : ∀ z ∈ ball (0 : ℂ) (1 / 2), ∀ᶠ w in 𝓝[≠] z, w ∈ T ∧ w ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have h_loc_11508 : z ∈ U := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hT) z h_loc_11508
    have h2 : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    have h3 : ball (0 : ℂ) 1 ∈ 𝓝[≠] z := nhdsWithin_le_nhds (isOpen_ball.mem_nhds (h_loc_2730 h_loc_11508))
    filter_upwards [h1, h2, h3] with w hw1 exists_norm_reduction h_le_4175
    refine ⟨?_, h_le_4175⟩
    rcases hw1 with hw1 | hw1
    · exact hw1
    · exact absurd exists_norm_reduction hw1
  have h_le_396 : ∀ z ∈ ball (0 : ℂ) (1 / 2), g z ∈ S := by
    intro z hz
    have h_loc_11508 : z ∈ U := ball_subset_closedBall hz
    have exi_115 : ∀ᶠ w in 𝓝[≠] z, g w ∈ insert 0 S := by
      filter_upwards [h_loc_6865 z hz] with w ⟨⟨hw1, exists_norm_reduction⟩, h_le_4175⟩
      have h_le_5722 : Y w ≠ 0 := exists_norm_reduction
      have h_loc_3062 : Y w = P w • g w := hw1
      have h_loc_2631 : P w ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at h_loc_3062
        exact h_le_5722 h_loc_3062
      have h_mem_152 : Y w ∈ S := ((h_mem_152 w h_le_4175).resolve_left h_le_5722)
      have : g w = (P w)⁻¹ • Y w := by rw [h_loc_3062, smul_smul, inv_mul_cancel₀ h_loc_2631, one_smul]
      rw [this]
      exact Or.inr (hS.2.2 _ h_mem_152 _ (inv_ne_zero h_loc_2631))
    have hmem : g z ∈ insert 0 S :=
      hS.2.1.mem_of_tendsto ((hga z h_loc_11508).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) exi_115
    exact hmem.resolve_left (hgne ⟨z, h_loc_11508⟩)
  have h_loc_9203 : (0 : ℂ) ∈ U := mem_closedBall_self (by norm_num)
  have h_loc_885 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hgne ⟨0, h_loc_9203⟩)
  have h_cont_114 : ContinuousAt g 0 := (hga 0 h_loc_9203).continuousAt
  have h_diff_56 : DifferentiableAt ℂ g 0 := (hga 0 h_loc_9203).differentiableAt
  have h_diff_51 : DifferentiableAt ℂ Y 0 := (h_loc_20638 0 h_loc_6961).differentiableAt
  set p₀ : ℂ → ℂ := fun z => Y z i / g z i
  have hgi : ∀ᶠ w in 𝓝 (0 : ℂ), g w i ≠ 0 :=
    ((continuous_apply i).continuousAt.comp h_cont_114).eventually_ne hi
  have h_diff_17 : DifferentiableAt ℂ p₀ 0 :=
    (differentiableAt_pi.1 h_diff_51 i).div (differentiableAt_pi.1 h_diff_56 i) hi
  have h_loc_24907 : Y =ᶠ[𝓝[≠] 0] fun z => p₀ z • g z := by
    filter_upwards [h_loc_6865 0 h_loc_885, nhdsWithin_le_nhds hgi] with w ⟨⟨hw1, _⟩, _⟩ hwi
    have h_loc_3062 : Y w = P w • g w := hw1
    have h_loc_18213 : Y w i = P w * g w i := by rw [h_loc_3062]; rfl
    have : p₀ w = P w := by simp only [p₀]; rw [h_loc_18213, mul_div_cancel_right₀ _ hwi]
    rw [this, h_loc_3062]
  have hN : Y =ᶠ[𝓝 0] fun z => p₀ z • g z :=
    (h_cont_56.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (h_diff_17.continuousAt.smul h_cont_114)).1 h_loc_24907
  have h_loc_5956 : Y 0 = p₀ 0 • g 0 := hN.eq_of_nhds
  have hc : p₀ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h_loc_5956
    exact h_mem_1528 h_loc_5956
  refine ⟨fun z => p₀ 0 • g z, fun z => p₀ z / p₀ 0, ?_, ?_, h_loc_5956.symm, h_diff_17.div_const _, div_self hc, ?_⟩
  · show DifferentiableOn ℂ (p₀ 0 • g) _
    exact ((hga.differentiableOn).mono ball_subset_closedBall).const_smul _
  · intro z hz
    exact hS.2.2 _ (h_le_396 z hz) _ hc
  · filter_upwards [hN] with w hw
    rw [hw, smul_smul, div_mul_cancel₀ _ hc]

private lemma derivative_bound_of_punctured_image {M : ℕ} {S : Set (Space_1 M)} {D : ℝ}
    (hD : ∀ X : ℂ → Space_1 M, DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) →
      measurable_fiber_integral_sum (X 0) (deriv X 0) ≤ D)
    {G : ℂ → Space_1 M} (hG : DifferentiableOn ℂ G (ball 0 (1 / 2))) (h_le_6322 : ∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) :
    measurable_fiber_integral_sum (G 0) (deriv G 0) ≤ 4 * D := by
  have hmaps : ∀ w ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * w ∈ ball (0 : ℂ) (1 / 2) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul]
    norm_num
    linarith
  have int_109 : DifferentiableOn ℂ (fun w => G ((1 / 2 : ℂ) * w)) (ball 0 1) :=
    hG.comp (differentiableOn_id.const_mul _) hmaps
  have hne_106 : DifferentiableAt ℂ G 0 := hG.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have h := hD _ int_109 fun w hw => h_le_6322 _ (hmaps w hw)
  have hd : deriv (fun w => G ((1 / 2 : ℂ) * w)) 0 = (1 / 2 : ℂ) • deriv G 0 := by
    rw [deriv_comp_mul_left]
    simp
  simp only [mul_zero, hd, fiber_integral_sum_smul] at h
  norm_num at h
  linarith

theorem projective_chain_condition_holds : projective_chain_condition := by
  intro hG hB N n M e C S a b h hS h_arg_7805 he hb hab y hy hhy
  obtain ⟨bounded_power_series_subring, h_mem_2232⟩ := hB M S hS h_arg_7805
  set A : Space_1 N → Space_1 M := fun x i => MvPolynomial.eval x (a i)
  set pair_indexed_matrix : Space_1 M → Space_1 N := fun v l => MvPolynomial.eval v (b l)
  have valuation_test_element : ContDiff ℂ 1 A := contDiff_pi.2 fun i => cont_diff_polynomial_eval_2 (a i)
  have h_le_2249 : ContDiff ℂ 1 pair_indexed_matrix := contDiff_pi.2 fun l => cont_diff_polynomial_eval_2 (b l)
  have h_le_545 : ContDiff ℂ 1 fun x : Space_1 N => MvPolynomial.eval x h := cont_diff_polynomial_eval_2 h
  have hBA : ∀ x ∈ C.homogeneous_system_of_integral_extension, pair_indexed_matrix (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [pair_indexed_matrix, A] using (hab x hx).2 l
  have h_le_3142 : pair_indexed_matrix 0 = 0 := funext fun l => by
    have := eval_smul_of_homogeneous_ternary (hb l) 0 0
    simpa [pair_indexed_matrix, zero_pow he.ne'] using this
  have h_loc_891 : ∀ {k : ℕ}, Continuous fun v : Space_1 k => exists_bounded_radical_certificate v := fun {k} => by
    unfold exists_bounded_radical_certificate; fun_prop
  set K : Space_1 M → ℝ := fun v => N * ‖fderiv ℂ pair_indexed_matrix v‖ ^ 2 * exists_bounded_radical_certificate v / exists_bounded_radical_certificate (pair_indexed_matrix v)
  have h_ne_zero_46 : pair_indexed_matrix (A y) ≠ 0 := by rw [hBA y hy]; exact smul_ne_zero hhy hy.1
  have hKc : ContinuousAt K (A y) := by
    have h1 : Continuous (fderiv ℂ pair_indexed_matrix) := h_le_2249.continuous_fderiv one_ne_zero
    refine ContinuousAt.div ?_ (h_loc_891.comp h_le_2249.continuous).continuousAt (gauge_pos_of_ne_zero h_ne_zero_46).ne'
    exact ((continuousAt_const.mul ((continuous_norm.comp h1).pow 2).continuousAt).mul h_loc_891.continuousAt)
  have exi_115 : ∀ᶠ x in 𝓝 y, K (A x) ≤ K (A y) + 1 ∧ MvPolynomial.eval x h ≠ 0 := by
    have h1 : ∀ᶠ v in 𝓝 (A y), K v < K (A y) + 1 := hKc.eventually (gt_mem_nhds (lt_add_one _))
    exact (valuation_test_element.continuous.continuousAt.eventually h1 |>.mono fun x hx => hx.le).and
      (h_le_545.continuous.continuousAt.eventually_ne hhy)
  have h_loc_18290 : ∀ {k : ℕ} (v : Space_1 k), 0 ≤ exists_bounded_radical_certificate v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hK0 : 0 ≤ K (A y) + 1 := by
    have : 0 ≤ K (A y) := div_nonneg (mul_nonneg (by positivity) (h_loc_18290 _)) (h_loc_18290 _)
    linarith
  refine ⟨(K (A y) + 1) * (4 * bounded_power_series_subring), ?_⟩
  filter_upwards [exi_115] with x ⟨hxK, hxh⟩
  intro X hX h_loc_24386
  have h_mem_775 : x ∈ C.homogeneous_system_of_integral_extension := h_loc_24386 ▸ hX.2 0 (mem_ball_self one_pos)
  have h_le_8416 : DifferentiableOn ℂ (fun z => A (X z)) (ball 0 1) :=
    (valuation_test_element.differentiable one_ne_zero).comp_differentiableOn hX.1
  have h_mem_152 : ∀ z ∈ ball (0 : ℂ) 1, A (X z) ∈ insert 0 S := fun z hz => (hab (X z) (hX.2 z hz)).1
  have h_mem_1528 : A (X 0) ≠ 0 := by
    intro h0
    have h1 : pair_indexed_matrix (A x) = 0 := by rw [← h_loc_24386, h0, h_le_3142]
    rw [hBA x h_mem_775] at h1
    exact smul_ne_zero hxh h_mem_775.1 h1
  obtain ⟨G, p, h_loc_19712, h_le_6322, hne_106, hpd, hp0, prime_measure_eq_2⟩ := exists_holomorphic_factorization hS h_le_8416 h_mem_152 h_mem_1528
  have h_diff_2 : DifferentiableAt ℂ G 0 := h_loc_19712.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have h_diff_27 : DifferentiableAt ℂ X 0 := hX.1.differentiableAt (ball_mem_nhds 0 one_pos)
  have h_mem_251 : G 0 = A x := by rw [hne_106, h_loc_24386]
  have h_ne_zero_109 : G 0 ≠ 0 := hne_106 ▸ h_mem_1528
  have hF0 : pair_indexed_matrix (G 0) = MvPolynomial.eval x h • x := by rw [h_mem_251, hBA x h_mem_775]
  have h_ne_zero_843 : pair_indexed_matrix (G 0) ≠ 0 := hF0 ▸ smul_ne_zero hxh h_mem_775.1
  have h_diff_80 : DifferentiableAt ℂ (fun z => pair_indexed_matrix (G z)) 0 := (h_le_2249.differentiable one_ne_zero (G 0)).comp 0 h_diff_2
  have h_diff_77 : DifferentiableAt ℂ (fun z => MvPolynomial.eval (X z) h) 0 :=
    (h_le_545.differentiable one_ne_zero (X 0)).comp 0 h_diff_27
  have h_ne_zero_452 : MvPolynomial.eval (X 0) h ≠ 0 := h_loc_24386 ▸ hxh
  have h_loc_3709 : DifferentiableAt ℂ (fun z => p z ^ e / MvPolynomial.eval (X z) h) 0 := (hpd.pow e).div h_diff_77 h_ne_zero_452
  have tan_101 : p 0 ^ e / MvPolynomial.eval (X 0) h ≠ 0 := by simp [hp0, h_ne_zero_452]
  have h_loc_24861 : X =ᶠ[𝓝 0] fun z => (p z ^ e / MvPolynomial.eval (X z) h) • pair_indexed_matrix (G z) := by
    filter_upwards [prime_measure_eq_2, h_diff_77.continuousAt.eventually_ne h_ne_zero_452, ball_mem_nhds (0 : ℂ) one_pos] with z hz h_loc_9044 hzb
    have h1 : pair_indexed_matrix (A (X z)) = MvPolynomial.eval (X z) h • X z := hBA (X z) (hX.2 z hzb)
    have h2 : pair_indexed_matrix (A (X z)) = p z ^ e • pair_indexed_matrix (G z) := by
      rw [hz]; funext l; simp [pair_indexed_matrix, eval_smul_of_homogeneous_ternary (hb l)]
    rw [h2] at h1
    rw [div_eq_mul_inv, mul_comm, mul_smul, h1, smul_smul, inv_mul_cancel₀ h_loc_9044, one_smul]
  have rational_function_derivation_identity := fiber_integral_at_origin hG h_loc_24861 h_loc_3709 tan_101 h_diff_80 h_ne_zero_843
  have rat_func_derivation_identity := homogeneous_map_derivative_bound hG b hb h_diff_2 h_ne_zero_109 h_ne_zero_843
  have step3 := derivative_bound_of_punctured_image h_mem_2232 h_loc_19712 h_le_6322
  have h_le_12 : 0 ≤ measurable_fiber_integral_sum (G 0) (deriv G 0) := (((hG M 0).2 (G 0) h_ne_zero_109).2 (deriv G 0)).2.1
  calc measurable_fiber_integral_sum x (deriv X 0) = measurable_fiber_integral_sum (pair_indexed_matrix (G 0)) (deriv (fun z => pair_indexed_matrix (G z)) 0) := h_loc_24386 ▸ rational_function_derivation_identity
    _ ≤ K (G 0) * measurable_fiber_integral_sum (G 0) (deriv G 0) := rat_func_derivation_identity
    _ ≤ (K (A y) + 1) * measurable_fiber_integral_sum (G 0) (deriv G 0) := mul_le_mul_of_nonneg_right (h_mem_251 ▸ hxK) h_le_12
    _ ≤ (K (A y) + 1) * (4 * bounded_power_series_subring) := mul_le_mul_of_nonneg_left step3 hK0

end w_arith.Hyperbolic_1
