import P.ModelLiftingPrinciples_M51216

noncomputable section

open Set Filter Topology Metric

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
private lemma log_norm_order_error_bounded {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (eva_108 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) : ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      |Real.log (‖f s‖ ^ 2) - (analyticOrderNatAt f 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro h
    obtain ⟨s, hs0, hs⟩ := ((analyticOrderAt_eq_top.1 h).filter_mono nhdsWithin_le_nhds |>.and eva_108).exists
    exact hs hs0
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderNatAt_eq_iff htop).1 rfl
  have hcont : ContinuousAt (fun s => Real.log (‖g s‖ ^ 2)) 0 :=
    (hg.continuousAt.norm.pow 2).log (pow_ne_zero 2 (norm_ne_zero_iff.2 hg0))
  have h1 := Metric.tendsto_nhds.1 hcont.tendsto 1 one_pos
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g s ≠ 0 := hg.continuousAt.eventually_ne hg0
  refine ⟨|Real.log (‖g 0‖ ^ 2)| + 1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (h1.and (h2.and hfg)), self_mem_nhdsWithin] with s ⟨hs1, det_eq_weight_two_minor, h_le_7763⟩ hs0
  have h_ne_zero_1215 : s ≠ 0 := hs0
  have hnorm : ‖f s‖ ^ 2 = (‖s‖ ^ 2) ^ analyticOrderNatAt f 0 * ‖g s‖ ^ 2 := by
    rw [h_le_7763, sub_zero, smul_eq_mul, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
  rw [hnorm, Real.log_mul (pow_ne_zero _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h_ne_zero_1215)))
    (pow_ne_zero 2 (norm_ne_zero_iff.2 det_eq_weight_two_minor)), Real.log_pow, add_sub_cancel_left]
  rw [Real.dist_eq] at hs1
  have := abs_sub_abs_le_abs_sub (Real.log (‖g s‖ ^ 2)) (Real.log (‖g 0‖ ^ 2))
  linarith

theorem analytic_continuation_bound_2 : uniform_test_condition := by
  intro exists_bihomogeneous_coordinates meromorphic_condition n X _ U T θ a ζ hU hT hθ hζ
  obtain ⟨h_loc_2973, -, h_arg_7623, h_loc_21181, h_loc_15815⟩ := hT
  obtain ⟨hVs, -, ⟨h, -, h_mem_2487, -⟩, orbit_height, -⟩ := h_loc_2973
  obtain ⟨h_lt_688, -, h_arg_9091⟩ := hζ
  have h_loc_17558 : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _ |>.comp h_lt_688
  have h_loc_18873 : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s := h_lt_688.eventually_analyticAt.mono fun s hs => hs.continuousAt
  have h_loc_1016 : T.V.matrix_orbit_condition (T.ι ∘ ζ) := by
    refine ⟨?_, fun i => ?_⟩
    · filter_upwards [h_arg_9091, nhdsWithin_le_nhds h_loc_18873] with s hs aev_102
      exact ⟨(h_loc_21181.continuousAt (h_arg_7623.mem_nhds hs)).comp aev_102, (h_loc_15815 _ hs).1⟩
    · refine (h_loc_17558 i).meromorphicAt.congr ?_
      filter_upwards [h_arg_9091] with s hs
      simp [(h_loc_15815 _ hs).2]
  have h_subset_104 : T.V.Ω ⊆ U.Ω := fun x hx => by rw [h_mem_2487] at hx; exact hx.1
  have h_loc_21502 := (meromorphic_condition n X T.V hVs).1 _ h_loc_1016
  refine ⟨⟨h_loc_1016.1.mono fun s hs => ⟨hs.1, h_subset_104 hs.2⟩, fun i => ?_⟩, ?_⟩
  · have h_loc_6669 : U.is_differentiable_function fun x => U.p x i := by
      simpa using (exists_bihomogeneous_coordinates.germ_control_of_bounded_norm n X U hU.1).1 (MvPolynomial.X i)
    exact h_loc_21502.1 _ (orbit_height _ h_loc_6669)
  · obtain ⟨C, hC⟩ := hθ
    have height_bound_prod : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∏ i, ζ s i ^ a i ≠ 0 :=
      h_arg_9091.mono fun s hs h0 => (hC _ hs).1 (by simp [h0])
    have hB : ∀ i, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (a i : ℝ) *
        |Real.log (‖ζ s i‖ ^ 2) - (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with h0 | hpos
      · exact ⟨0, Eventually.of_forall fun s => by simp [h0]⟩
      · obtain ⟨B, hB⟩ := log_norm_order_error_bounded (h_loc_17558 i)
          (height_bound_prod.mono fun s hs h0 => hs (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0, hpos.ne'])))
        exact ⟨a i * B, hB.mono fun s hs => mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)⟩
    choose B hB using hB
    refine ⟨C + ∑ i, B i, ?_⟩
    filter_upwards [h_arg_9091, height_bound_prod, eventually_all.2 hB] with s hs hp hb
    have hθs := (hC _ hs).2
    have exh_100 : Real.log (‖(∏ i, ζ s i ^ a i)⁻¹‖ ^ 2) = -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2) := by
      rw [norm_inv, inv_pow, Real.log_inv, norm_prod, ← Finset.prod_pow, Real.log_prod]
      · exact congrArg _ (Finset.sum_congr rfl fun i _ => by
          rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Real.log_pow])
      · exact fun i _ => pow_ne_zero 2 (norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.1 hp i (Finset.mem_univ i)))
    simp only [exh_100] at hθs
    have key : θ ((T.ι ∘ ζ) s) - (-∑ i, (a i : ℝ) * (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ)) *
        Real.log (‖s‖ ^ 2) = (θ (T.ι (ζ s)) - -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2)) -
          ∑ i, (a i : ℝ) * (Real.log (‖ζ s i‖ ^ 2) -
            (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)) := by
      simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, mul_assoc]
      ring
    push_cast
    rw [key]
    refine (abs_sub _ _).trans (add_le_add hθs ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    rw [abs_mul, Nat.abs_cast]
    exact hb i

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
