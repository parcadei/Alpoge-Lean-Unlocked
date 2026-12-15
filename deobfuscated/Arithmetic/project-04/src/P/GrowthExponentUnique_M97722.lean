import P.ModelLiftingPrinciples_M51216

noncomputable section

open Set Filter Topology Metric

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private theorem growth_exponent_unique_1 {Y : Type} {σ σ' : ℂ → Y} {φ : Y → ℝ} {a b : ℝ}
    (he : σ =ᶠ[𝓝[≠] (0 : ℂ)] σ') (ha : complex_pullback_growth_condition σ φ a) (hb : complex_pullback_growth_condition σ' φ b) : a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra hab
  have hsq : Tendsto (fun s : ℂ => ‖s‖ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℂ => ‖s‖ ^ 2) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ 2)) :=
        (continuous_norm.pow 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hs)
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have exh_100 := (Real.tendsto_log_nhdsNE_zero.comp hsq).eventually
    (eventually_le_atBot (-(|c| + |c'| + 1) / |a - b|))
  obtain ⟨s, hs1, det_eq_weight_two_minor, h_le_7763, h_le_1065⟩ := (hc.and (hc'.and (he.and exh_100))).exists
  set L := Real.log (‖s‖ ^ 2)
  have hL : L ≤ -(|c| + |c'| + 1) / |a - b| := h_le_1065
  have hab' : |(a - b) * L| ≤ |c| + |c'| := by
    rw [h_le_7763] at hs1
    calc |(a - b) * L| = |(φ (σ' s) - b * L) - (φ (σ' s) - a * L)| := by ring_nf
      _ ≤ |φ (σ' s) - b * L| + |φ (σ' s) - a * L| := abs_sub _ _
      _ ≤ |c| + |c'| := by linarith [le_abs_self c, le_abs_self c']
  have h_lt_372 : L < 0 := hL.trans_lt (div_neg_of_neg_of_pos (by linarith [abs_nonneg c, abs_nonneg c']) hpos)
  rw [abs_mul, abs_of_neg h_lt_372] at hab'
  have : |c| + |c'| + 1 ≤ |a - b| * -L := by
    rw [le_div_iff₀ hpos] at hL
    linarith
  linarith

private theorem monotone_subadditive_transfer {X : Type} [TopologicalSpace X] (A : Tow_100 X) {σ σ' : ℂ → X}
    {P : A.G → Prop} (he : σ =ᶠ[𝓝[≠] (0 : ℂ)] σ') (h : A.MonotoneSubadditiveFunctional σ P) : A.MonotoneSubadditiveFunctional σ' P := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 he
  filter_upwards [h, Ioo_mem_nhdsGT hε] with r hr hrε γ hγ hπ g hg
  refine hr γ hγ (fun θ hθ => (hπ θ hθ).trans (hball ⟨?_, ?_⟩).symm) g hg
  · simp [norm_circleMap_zero, abs_of_pos hrε.1, hrε.2]
  · exact circleMap_ne_center hrε.1.ne'

private theorem eventually_exists_continuous_path (discriminant_and_growth_bounds : proper_flat_model_field_range_extension) {X : Type} [TopologicalSpace X] (A : Tow_100 X)
    (j : ℕ) (σ : ℂ → A.IterateUpperBound j) (hσ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) ∧
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = (A.proj j ∘ σ) (circleMap 0 r θ)) ∧
      ∃ g ∈ A.N j, γ (2 * Real.pi) = g • γ 0 := by
  have uniform_intermediate_valuation_condition_1 : IsCoveringMap (Quotient.mk'' : A.Z → A.IterateUpperBound j) :=
    isCoveringMap_iff_isCoveringMapOn_univ.2 (discriminant_and_growth_bounds X A j).2.2.2.1.covering
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hσ
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hpos : 0 < 2 * Real.pi := by positivity
  have hcont : Continuous fun t : unitInterval => σ (circleMap 0 r (2 * Real.pi * t)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have : ContinuousAt σ (circleMap 0 r (2 * Real.pi * t)) :=
      hball ⟨by simp [norm_circleMap_zero, abs_of_pos hr.1, hr.2], circleMap_ne_center hr.1.ne'⟩
    exact ContinuousAt.comp (f := fun t : unitInterval => circleMap 0 r (2 * Real.pi * t)) this
      ((continuous_circleMap 0 r).comp (continuous_const.mul continuous_subtype_val)).continuousAt
  let c : C(unitInterval, A.IterateUpperBound j) := ⟨_, hcont⟩
  obtain ⟨Γ, hΓ, -⟩ := uniform_intermediate_valuation_condition_1.exists_path_lifts c (c 0).out (Quotient.out_eq _).symm
  have h_cont_17 : ∀ t, (Quotient.mk'' (Γ t) : A.IterateUpperBound j) = σ (circleMap 0 r (2 * Real.pi * t)) :=
    fun t => congrFun hΓ t
  refine ⟨fun θ => Γ (projIcc 0 1 zero_le_one (θ / (2 * Real.pi))), ?_, ?_, ?_⟩
  · exact (Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const _))).continuousOn
  · intro θ hθ
    have h_loc_10794 : θ / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hθ.1 hpos.le, (div_le_one hpos).2 hθ.2⟩
    show A.proj j (Quotient.mk'' (Γ _)) = _
    rw [h_cont_17, projIcc_of_mem _ h_loc_10794]
    simp [mul_div_cancel₀ _ hpos.ne']
  · have e : (Quotient.mk'' (Γ 1) : A.IterateUpperBound j) = Quotient.mk'' (Γ 0) := by
      rw [h_cont_17, h_cont_17]
      simpa using congrArg σ (periodic_circleMap 0 r 0)
    obtain ⟨g, hg⟩ := Quotient.exact e
    refine ⟨g, g.2, ?_⟩
    simp only [div_self hpos.ne', zero_div, projIcc_left, projIcc_right]
    exact hg.symm

theorem continuity_for_finite_sets : uniqueness_condition := by
  intro discriminant_and_growth_bounds analytic_continuity_eq_2 meromorphic_analytic_eq metric_eq n N X _ U A T θ a hU hcov hθ dif_105
  obtain ⟨h, orbit_height, eva_108, h_exists_154⟩ := meromorphic_analytic_eq n N X U T hU hcov
  have hloc : ∀ γ (h_loc_4676 : Space_1 n), ∃ ρ > (0 : ℝ), ∃ mm : (Fin n → ℕ) → A.G,
      h_loc_4676 ∈ ball (T γ).c (2 * (T γ).r) → ∀ ζ, frobenius_lift_compatibility (T γ) ζ → ζ 0 ∈ ball h_loc_4676 ρ →
        A.MonotoneSubadditiveFunctional ((T γ).ι ∘ ζ) (IsConj (mm fun i => a γ i * analyticOrderNatAt (fun s => ζ s i) 0)) := by
    intro γ h_loc_4676
    by_cases hz : h_loc_4676 ∈ ball (T γ).c (2 * (T γ).r)
    · obtain ⟨ρ, hρ, mm, hmm⟩ := metric_eq n X U A (T γ) θ (a γ) hU (hcov.1 γ) (hθ γ) dif_105 h_loc_4676 hz
      exact ⟨ρ, hρ, mm, fun _ => hmm⟩
    · exact ⟨1, one_pos, fun _ => 1, fun h => absurd h hz⟩
  choose ρ hρ mm hmm using hloc
  have hsub : ∀ γ, ∃ t : Finset (Space_1 n), (∀ x ∈ t, x ∈ closedBall (T γ).c (T γ).r) ∧
      closedBall (T γ).c (T γ).r ⊆ ⋃ x ∈ t, ball x (ρ γ x) := fun γ =>
    (isCompact_closedBall _ _).elim_nhds_subcover _ fun x _ => ball_mem_nhds x (hρ γ x)
  choose t ht h_arg_1854 using hsub
  refine ⟨h, orbit_height, eva_108, fun m => ?_⟩
  let F : Set A.G := {g | g ≠ 1 ∧ ∃ γ, ∃ h_loc_4676 ∈ t γ, ∃ v : Fin n → Fin ⌈m⌉₊, g = mm γ h_loc_4676 fun i => v i}
  have hF : F.Finite := (Set.finite_range fun p : (γ : Fin N) × (t γ) × (Fin n → Fin ⌈m⌉₊) =>
      mm p.1 p.2.1 fun i => p.2.2 i).subset (by
    rintro g ⟨-, γ, h_loc_4676, h_loc_21639, v, rfl⟩
    exact ⟨⟨γ, ⟨h_loc_4676, h_loc_21639⟩, v⟩, rfl⟩)
  have exi_115 : ∀ᶠ j in atTop, ∀ g ∈ F, g ∉ A.N j :=
    (eventually_all_finite hF).2 fun g hg => A.residual.2 g hg.1
  filter_upwards [exi_115] with j hj
  intro σ b hσ hh hb
  by_contra hcon
  obtain ⟨analytic_polynomial_condition_of_special_linear, dedekind_bound_of_eliminant⟩ := not_or.1 hcon
  replace dedekind_bound_of_eliminant := lt_of_not_ge dedekind_bound_of_eliminant
  have hpr : IsCoveringMap (A.proj j) := (discriminant_and_growth_bounds X A j).2.2.1
  have hτ : U.matrix_orbit_condition (A.proj j ∘ σ) :=
    ⟨hσ.1.mono fun s hs => ⟨hpr.continuous.continuousAt.comp hs.1, hs.2⟩, hσ.2⟩
  obtain ⟨γ, ζ, hζ, prime_measure_eq_1, h_arg_8083⟩ := h_exists_154 (A.proj j ∘ σ) hτ hh
  obtain ⟨-, h_loc_11950⟩ := analytic_continuity_eq_2 n X U (T γ) θ (a γ) ζ hU (hcov.1 γ) (hθ γ) hζ
  have hbv := growth_exponent_unique_1 h_arg_8083 hb h_loc_11950
  obtain ⟨h_loc_4676, h_arg_6853, h_loc_21639⟩ : ∃ h_loc_4676 ∈ t γ, ζ 0 ∈ ball h_loc_4676 (ρ γ h_loc_4676) := by
    simpa using h_arg_1854 γ prime_measure_eq_1
  have combine_arithmetic_bounds : h_loc_4676 ∈ ball (T γ).c (2 * (T γ).r) :=
    closedBall_subset_ball (by linarith [(hcov.1 γ).2.1]) (ht γ h_loc_4676 h_arg_6853)
  have h1 := monotone_subadditive_transfer A h_arg_8083.symm (hmm γ h_loc_4676 combine_arithmetic_bounds ζ hζ h_loc_21639)
  have h2 := dif_105 _ b hτ hb
  have h3 := eventually_exists_continuous_path discriminant_and_growth_bounds A j σ (hσ.1.mono fun s hs => hs.1)
  obtain ⟨r, hr1, rea_104, lift, hlc, h_loc_14403, g, h_loc_11898, hg⟩ := (h1.and (h2.and h3)).exists
  have c1 := hr1 lift hlc h_loc_14403 g hg
  have hg1 : g ≠ 1 := fun e => analytic_polynomial_condition_of_special_linear ((rea_104 lift hlc h_loc_14403 g hg).1 e)
  have h_loc_5876 : ∀ i, a γ i * analyticOrderNatAt (fun s => ζ s i) 0 < ⌈m⌉₊ := by
    intro i
    have hle : ((a γ i * analyticOrderNatAt (fun s => ζ s i) 0 : ℕ) : ℝ) ≤
        ((∑ k, a γ k * analyticOrderNatAt (fun s => ζ s k) 0 : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun k => a γ k * analyticOrderNatAt (fun s => ζ s k) 0)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast (hle.trans_lt (by linarith)).trans_le (Nat.le_ceil m)
  have definable_is_homogeneous : mm γ h_loc_4676 (fun i => a γ i * analyticOrderNatAt (fun s => ζ s i) 0) ∈ F :=
    ⟨fun e => hg1 (isConj_one_right.1 (e ▸ c1)), γ, h_loc_4676, h_arg_6853, fun i => ⟨_, h_loc_5876 i⟩, rfl⟩
  refine hj _ definable_is_homogeneous ?_
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_comm.1 c1)
  rw [← hc]
  exact (A.residual.1 j).1.conj_mem g h_loc_11898 c

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
