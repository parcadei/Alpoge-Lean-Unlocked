import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.DifferentiableContinuityOn
open w_arith.Hyperbolic_1
variable {n : ℕ} (Z : SeparatingFormFamily n) {Ω : Set (Space_1 (n + 1))} {root : Space_1 (n + 1) → ℂ}

private theorem continuous_tail : Continuous fun q : Space_1 (n + 1) => Fin.tail q :=
  continuous_pi fun i => continuous_apply i.succ

theorem evaluation_chart_apply (hS : BoxMeasureSpace) (h_mem_2487 : IsOpen Ω) (scaled_root_bound : DifferentiableOn ℂ root Ω)
    (h_mem_1423 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.homogeneous_system_of_integral_extension) {U : Set (Space_1 n)} {t : Space_1 n → ℂ} (ht : Z.evaluation_chart_condition U t)
    {q : Space_1 (n + 1)} (hq : q ∈ Ω) (h_mem_2319 : Fin.tail q ∈ U) (hqt : root q = t (Fin.tail q)) :
    ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') := by
  have hp : (Fin.tail q, root q) ∈ Z.homogeneous_system_of_integral_extension := h_mem_1423 q hq
  have h2 := (hS n 0 0 Z Fin.elim0).2.1 _ hp U t ht h_mem_2319 hqt.symm
  have hcont : ContinuousAt (fun q' : Space_1 (n + 1) => (Fin.tail q', root q')) q :=
    continuous_tail.continuousAt.prodMk (scaled_root_bound.continuousOn.continuousAt (h_mem_2487.mem_nhds hq))
  have hT : Tendsto (fun q' : Space_1 (n + 1) => (Fin.tail q', root q')) (𝓝 q) (𝓝[Z.homogeneous_system_of_integral_extension] (Fin.tail q, root q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, Filter.eventually_of_mem (h_mem_2487.mem_nhds hq) fun q' hq' => h_mem_1423 q' hq'⟩
  filter_upwards [hT.eventually h2] with q' h using h.symm

theorem exists_evaluation_chart (hS : BoxMeasureSpace) {p : Space_1 n × ℂ} (hp : p ∈ Z.homogeneous_system_of_integral_extension) :
    ∃ U t, Z.evaluation_chart_condition U t ∧ p.1 ∈ U ∧ t p.1 = p.2 := by
  obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
  obtain ⟨-, -, t, ht, htp, -⟩ := ha p hp
  refine ⟨_, t, ht, mem_ball_self ?_, htp⟩
  have hd : 0 < ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ := norm_pos_iff.mpr hp.2
  have hn : 0 ≤ exists_bounded_radical_certificate p.1 := Finset.sum_nonneg fun i _ => by positivity
  unfold SeparatingFormFamily.field_tower_derivation_property_of_uniformity
  exact pow_pos (div_pos hd (pow_pos (by linarith) _)) _

private theorem exists_local_evaluation_chart_1 (hS : BoxMeasureSpace) (h_mem_2487 : IsOpen Ω) (scaled_root_bound : DifferentiableOn ℂ root Ω)
    (h_mem_1423 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.homogeneous_system_of_integral_extension) (w : Space_1 n × ℂ → ℝ) {q : Space_1 (n + 1)} (hq : q ∈ Ω) :
    ∃ U t, Z.evaluation_chart_condition U t ∧ Fin.tail q ∈ U ∧
      ∀ᶠ q' in 𝓝 q, w (Fin.tail q', root q') = w (Fin.tail q', t (Fin.tail q')) := by
  obtain ⟨U, t, ht, hU, even_theta_relations_of_arithmetic_data⟩ := exists_evaluation_chart Z hS (h_mem_1423 q hq)
  refine ⟨U, t, ht, hU, ?_⟩
  filter_upwards [evaluation_chart_apply Z hS h_mem_2487 scaled_root_bound h_mem_1423 ht hq hU even_theta_relations_of_arithmetic_data.symm] with q' h
  rw [h]

private def exists_branched_fibers_and_pullback (q v : Space_1 (n + 1)) : Space_1 1 → Space_1 (n + 1) :=
  fun s => q + (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) s

private theorem line_param_apply (q v : Space_1 (n + 1)) (s : Space_1 1) : exists_branched_fibers_and_pullback q v s = q + s 0 • v := rfl

theorem admissible_weight_fiber (hS : BoxMeasureSpace) (hL : matrix_analyticity_hypothesis) (hP : analytic_derivative_condition_16) (h_mem_2487 : IsOpen Ω)
    (scaled_root_bound : DifferentiableOn ℂ root Ω) (h_mem_1423 : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.homogeneous_system_of_integral_extension) {w : Space_1 n × ℂ → ℝ}
    (hw : Z.differential_weight_condition w) : admissible_weight_1 Ω fun q => w (Fin.tail q, root q) := by
  set W : Space_1 (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with h_loc_14994
  have h_loc_17619 : analytic_weight_condition_2 Ω W := by
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨U, t, ht, hU, heq⟩ := exists_local_evaluation_chart_1 Z hS h_mem_2487 scaled_root_bound h_mem_1423 w hq
      have hf : UpperSemicontinuousAt (fun ξ => w (ξ, t ξ)) (Fin.tail q) :=
        fun y hy => by
          have h0 := (hw U t ht).1.1 _ hU y hy
          rwa [nhdsWithin_eq_nhds.mpr (ht.1.mem_nhds hU)] at h0
      have hc : UpperSemicontinuousAt ((fun ξ => w (ξ, t ξ)) ∘ fun q : Space_1 (n + 1) => Fin.tail q) q :=
        hf.comp continuous_tail.continuousAt
      refine UpperSemicontinuousAt.upperSemicontinuousWithinAt _ ?_
      intro y hy
      have hy' : (fun ξ => w (ξ, t ξ)) (Fin.tail q) < y := by
        have h0 := heq.self_of_nhds
        change w (Fin.tail q, root q) < y at hy
        rw [h0] at hy; exact hy
      filter_upwards [hc y hy', heq] with q' h1 h2
      simp only [Function.comp_apply] at h1
      change w (Fin.tail q', root q') < y
      rw [h2]; exact h1
    · obtain ⟨U, t, ht, hU, heq⟩ := exists_local_evaluation_chart_1 Z hS h_mem_2487 scaled_root_bound h_mem_1423 w hq
      obtain ⟨b, hb⟩ := (hw U t ht).1.2 _ hU
      refine ⟨b, ?_⟩
      filter_upwards [continuous_tail.continuousAt.eventually hb, heq] with q' h1 h2
      rw [h_loc_14994]; dsimp only; rw [h2]; exact h1
  refine (hP (n + 1) Ω W h_mem_2487 h_loc_17619).mp ?_
  intro q hq ψ hψ hmax v
  obtain ⟨U, t, ht, hU, heq⟩ := exists_local_evaluation_chart_1 Z hS h_mem_2487 scaled_root_bound h_mem_1423 w hq
  set f : Space_1 n → ℝ := fun ξ => w (ξ, t ξ) with h_arg_5757
  have h_loc_25013 : admissible_weight_1 U f := (hP n U f ht.1 (hw U t ht).1).mp (hw U t ht).2
  set ℓ : Space_1 1 → Space_1 n := fun s => Fin.tail q + s 0 • Fin.tail v with hℓ
  have h_cont_3 : Continuous ℓ := continuous_const.add ((continuous_apply 0).smul continuous_const)
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ball (0 : Space_1 1) ε ⊆ ℓ ⁻¹' U :=
    Metric.isOpen_iff.mp (ht.1.preimage h_cont_3) 0 (by simpa [hℓ] using hU)
  set Ω₁ : Set (Space_1 1) := ball 0 ε
  set u : Space_1 1 → ℝ := f ∘ ℓ with h_arg_9824
  have h_loc_2427 : ∀ s, Fin.tail (exists_branched_fibers_and_pullback q v s) = ℓ s := fun s => rfl
  have h_loc_2756 : ∀ (y₁ v₁ : Space_1 1) (ζ : ℂ), ℓ (y₁ + ζ • v₁) = ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) := by
    intro y₁ v₁ ζ; ext i; simp only [hℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have huw : analytic_weight_condition_2 Ω₁ u := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have h1 : UpperSemicontinuousWithinAt f U (ℓ s) := h_loc_25013.1.1 _ (hεU hs)
      intro y hy
      have := (h1 y hy)
      exact (h_cont_3.continuousWithinAt.tendsto_nhdsWithin (fun s' hs' => hεU hs')).eventually this
    · obtain ⟨b, hb⟩ := h_loc_25013.1.2 _ (hεU hs)
      exact ⟨b, h_cont_3.continuousAt.eventually hb⟩
  have h_loc_24299 : admissible_weight_1 Ω₁ u := by
    refine ⟨huw, fun y₁ v₁ hdisc => ?_⟩
    have combine_arithmetic_bounds : ∀ ζ ∈ closedBall (0 : ℂ) 1, ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) ∈ U := by
      intro ζ hζ; rw [← h_loc_2756]; exact hεU (hdisc ζ hζ)
    have := h_loc_25013.2 (ℓ y₁) (v₁ 0 • Fin.tail v) combine_arithmetic_bounds
    simpa only [h_arg_9824, Function.comp_apply, h_loc_2756] using this
  have h_loc_23613 : admissible_weight_3 Ω₁ u := (hP 1 Ω₁ u isOpen_ball huw).mpr h_loc_24299
  have hLc : Continuous (exists_branched_fibers_and_pullback q v) := by
    unfold exists_branched_fibers_and_pullback; fun_prop
  have h_lt_325 : exists_branched_fibers_and_pullback q v 0 = q := by simp [line_param_apply]
  have h_loc_5786 : ContDiff ℝ ∞ (ψ ∘ exists_branched_fibers_and_pullback q v) := by
    refine hψ.comp ?_
    unfold exists_branched_fibers_and_pullback
    exact contDiff_const.add (ContinuousLinearMap.contDiff ((ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v).restrictScalars ℝ))
  have h_loc_8096 : IsLocalMax (u - ψ ∘ exists_branched_fibers_and_pullback q v) 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : Space_1 1), (W - ψ) (exists_branched_fibers_and_pullback q v s) ≤ (W - ψ) q := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, h_lt_325] at this
      exact this.eventually hmax
    have h2 : ∀ᶠ s in 𝓝 (0 : Space_1 1), W (exists_branched_fibers_and_pullback q v s) = u s := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, h_lt_325] at this
      filter_upwards [this.eventually heq] with s hs
      exact hs
    have tan_101 : W q = u 0 := by
      have := heq.self_of_nhds
      simp only [h_arg_9824, Function.comp_apply, hℓ, Pi.zero_apply, zero_smul, add_zero]
      exact this
    filter_upwards [h1, h2] with s hs1 det_eq_weight_two_minor
    simp only [Pi.sub_apply, Function.comp_apply] at hs1 ⊢
    rw [← det_eq_weight_two_minor, ← tan_101, h_lt_325]; exact hs1
  have key := h_loc_23613 0 (mem_ball_self hε) (ψ ∘ exists_branched_fibers_and_pullback q v) h_loc_5786 h_loc_8096 (Pi.single 0 1)
  have hchain := hL.2.1 (Space_1 1) (Space_1 (n + 1)) ψ (exists_branched_fibers_and_pullback q v) 0 (Pi.single 0 1)
    ((hψ.contDiffAt).of_le (by simp)) (by
      unfold exists_branched_fibers_and_pullback
      exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _))
  have hd : fderiv ℂ (exists_branched_fibers_and_pullback q v) 0 (Pi.single 0 1) = v := by
    have : HasFDerivAt (exists_branched_fibers_and_pullback q v) (ContinuousLinearMap.smulRight
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) 0 := by
      unfold exists_branched_fibers_and_pullback
      exact (ContinuousLinearMap.hasFDerivAt _).const_add q
    rw [this.fderiv]; simp
  rw [hchain, h_lt_325, hd] at key
  exact key

end w_arith.Hyperbolic_1.DifferentiableContinuityOn
