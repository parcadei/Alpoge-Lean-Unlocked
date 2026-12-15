import P.Curves_M28213

noncomputable section

open Set Filter Topology Metric

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
open BoxMeasureSpace

private lemma exists_radius_of_eventually_punctured {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ δ > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → p s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun s hs hsδ => h (by rwa [dist_zero_right]) hs⟩

private lemma tendsto_nth_root_zero_right {N : ℕ} (hN : 0 < N) :
    Tendsto (fun r : ℝ => r ^ ((N : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hN' : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 ((N : ℝ)⁻¹) (Or.inr hN'.le)).tendsto
    rw [Real.zero_rpow hN'.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma circle_map_pow (ρ : ℝ) (N : ℕ) (θ : ℝ) :
    circleMap 0 ρ θ ^ N = circleMap 0 (ρ ^ N) (0 + N * θ) := by
  simp only [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma extended_root_approximation_bound {k d n : ℕ} (Q : ExtendedRootCoordinates k d n) (A : Tow_100 (InvariantPairApproximation k (d + 2) n))
    (Ω : Set (InvariantPairApproximation k (d + 2) n)) (v : Fin k) (hR : Q.SignExponentEncoding A Ω v) (h_loc_8485 : analytic_weighted_scaling_laws)
    (h_arg_8501 : prime_power_window_differential_condition) (h_loc_22129 : analytic_extension_property_1) (y : ℂ → InvariantPairApproximation k (d + 2) n) (N : ℕ) (e : ℤ)
    (u : ℂ → analytic_family_type k (d + 2) n) (hy : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω)
    (hM : analytic_family_type.IntegralProjectiveFamily (fun s => (y s).1) N e u) {S : ℝ → Prop} (hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = y (circleMap 0 r θ)) → ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 →
        ∃ ρ, S ρ ∧ ∃ x : ℝ → InvariantPairApproximation k (d + 2) n, x 0 ∈ Ω ∧
          (∀ θ, (x θ).1 = analytic_family_type.eval_weighted_homogeneous_scale (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))) ∧ path_group_condition A x (g ^ N) := by
  obtain ⟨hN, -, -, -, H, hH⟩ := hM
  obtain ⟨δ, hδ, h_mem_2050⟩ := exists_radius_of_eventually_punctured hH
  obtain ⟨ε, hε, h_arg_85⟩ := exists_radius_of_eventually_punctured hy
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ ∧ 0 < ρ ∧ ρ < δ := by
    filter_upwards [hS, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  filter_upwards [(tendsto_nth_root_zero_right hN).eventually hρ, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r h_lt_894 hr₀ hrε γ h_loc_1431 h_mem_16 g hg
  obtain ⟨h_arg_5523, h_le_1312, h_loc_320⟩ := h_lt_894
  set ρ := r ^ ((N : ℝ)⁻¹)
  have hr₀' : 0 < r := hr₀
  have h_le_7320 : ρ ^ N = r := Real.rpow_inv_natCast_pow hr₀'.le hN.ne'
  have hyc : ∀ θ, ContinuousAt y (circleMap 0 r θ) ∧ y (circleMap 0 r θ) ∈ Ω := fun θ =>
    h_arg_85 _ (circleMap_ne_center hr₀'.ne') (by rw [norm_circleMap_zero, abs_of_pos hr₀']; exact hrε)
  have h_cont_94 : Continuous fun θ => y (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ => (hyc θ).1.comp (continuous_circleMap 0 r).continuousAt
  have hper : Function.Periodic (fun θ => y (circleMap 0 r θ)) (2 * Real.pi) := fun θ =>
    congrArg y (periodic_circleMap 0 r θ)
  have h_loc_3526 := (h_arg_8501 _ A g).1 _ h_cont_94
  have h_loc_11898 := h_loc_3526.2 hper (h_loc_3526.1 γ h_loc_1431 h_mem_16 hg) 0 N
  have hx : (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) = fun θ => y (circleMap 0 r (0 + N * θ)) := by
    funext θ
    rw [circle_map_pow, h_le_7320]
  have h_loc_3569 : path_group_condition A (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (g ^ N) := by
    rw [hx]
    exact h_loc_11898
  have h_loc_1738 := fun θ => h_mem_2050 (circleMap 0 ρ θ) (circleMap_ne_center h_le_1312.ne')
    (by rw [norm_circleMap_zero, abs_of_pos h_le_1312]; exact h_loc_320)
  have hlo_168 : ∀ θ, (analytic_family_type.eval_weighted_homogeneous_scale (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))).Num_100 := fun θ =>
    (((h_loc_8485 k (d + 2) n).2 _ _).2.2.1 (zpow_ne_zero e (circleMap_ne_center h_le_1312.ne'))).2.1.2
      (h_loc_1738 θ).2.2.2.2
  have h2π : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
    have h := periodic_circleMap 0 ρ 0
    rwa [zero_add] at h
  have h_loc_17868 := h_loc_22129 k d n Q A Ω v hR (fun w : ℝ × ℂ => H (circleMap 0 ρ w.1, w.2))
    (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (fun θ => ⟨_, hlo_168 θ⟩) (g ^ N) ?_ ?_ ?_ ?_ ?_ h_loc_3569
  · exact ⟨ρ, h_arg_5523, _, h_loc_17868.1, fun θ => rfl, h_loc_17868.2⟩
  · refine continuous_iff_continuousAt.2 fun w => ?_
    exact ((h_loc_1738 w.1).1 w.2).1.comp (f := fun w : ℝ × ℂ => (circleMap 0 ρ w.1, w.2))
      (((continuous_circleMap 0 ρ).comp continuous_fst).prodMk continuous_snd).continuousAt
  · exact fun w => ((h_loc_1738 w.1).1 w.2).2
  · intro l
    show H (circleMap 0 ρ (2 * Real.pi), l) = H (circleMap 0 ρ 0, l)
    rw [h2π]
  · intro θ
    obtain ⟨-, hfin, h₀, h₁, -⟩ := h_loc_1738 θ
    exact ⟨hfin, h₀.symm, h₁.symm⟩
  · show y (circleMap 0 ρ 0 ^ N) ∈ Ω
    rw [circle_map_pow, h_le_7320, mul_zero, zero_add]
    exact (hyc 0).2

private lemma path_cocycle_shift {X : Type} [TopologicalSpace X] {A : Tow_100 X} {Ω : Set X} {e : ℤ}
    {P : (ℝ → X) → Prop} (h_loc_4221 : ∀ x g, x 0 ∈ Ω → P x → path_group_condition A x g →
      ∃ b, ∀ t, A.c t (g • b) = A.c t b - e) {x : ℝ → X} (hx₀ : x 0 ∈ Ω) (hx : P x)
    (hl : path_group_condition A x 1) : e = 0 := by
  obtain ⟨b, hb⟩ := h_loc_4221 x 1 hx₀ hx hl
  have h := hb A.t₀
  rw [one_smul] at h
  exact_mod_cast (by linarith : (e : ℝ) = 0)

theorem analytic_continuity_property_6 : curve_arithmetic_hypothesis := by
  intro exists_bounded_integral_vectors h_loc_8485 h_arg_6914 h_loc_22129 h_arg_11324 h_arg_9350 k d n Q A Ω v hR y N e u hy hM
  have hN : 0 < N := hM.1
  have hu : AnalyticAt ℂ u 0 := hM.2.1
  have h_loc_4221 := h_arg_11324 k d n Q A Ω v hR u e hu hM.2.2.2.1
  have h_loc_3054 := @extended_root_approximation_bound k d n Q A Ω v hR h_loc_8485 exists_bounded_integral_vectors.real_continuity h_loc_22129 y N e u hy hM
  have eval_weighted_homogeneous_smul_1 : ∀ s, analytic_family_type.eval_weighted_homogeneous_scale (s ^ (0 : ℤ)) (u s) = u s := fun s => by
    rw [zpow_zero]
    exact ((h_loc_8485 k (d + 2) n).2 (u s) 1).1
  refine ⟨?_, ?_⟩
  · filter_upwards [h_loc_3054 h_loc_4221] with r hr γ h_loc_1431 h_mem_16 g hg
    obtain ⟨ρ, hρ, x, hx₀, hx, hl⟩ := hr γ h_loc_1431 h_mem_16 g hg
    obtain ⟨b, hb⟩ := hρ x (g ^ N) hx₀ hx hl
    refine ⟨N, hN, b, fun t => ?_⟩
    rw [hb t]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
    ring
  · by_cases hn : (u 0).RelatedMatrixImages
    · obtain ⟨O, hO, h_loc_20009⟩ := h_arg_6914 k d n Q A Ω v hR (u 0) hn
      have hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ θ, u (circleMap 0 ρ θ) ∈ O := by
        obtain ⟨δ, hδ, h_mem_1405⟩ := Metric.mem_nhds_iff.1 (hu.continuousAt.preimage_mem_nhds hO)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ h_le_1312 h_loc_320 θ
        have h_lt_764 : 0 < ρ := h_le_1312
        apply h_mem_1405
        rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos h_lt_764]
        exact h_loc_320
      filter_upwards [h_loc_3054 (h_loc_4221.and hS)] with r hr γ h_loc_1431 h_mem_16 g hg
      obtain ⟨ρ, ⟨h_loc_15463, h_loc_22068⟩, x, hx₀, hx, hl⟩ := hr γ h_loc_1431 h_mem_16 g hg
      show g = 1 ↔ e = 0 ∧ (u 0).RelatedMatrixImages
      constructor
      · rintro rfl
        rw [one_pow] at hl
        exact ⟨path_cocycle_shift h_loc_15463 hx₀ hx hl, hn⟩
      · rintro ⟨rfl, -⟩
        refine A.free g N hN (h_loc_20009 x (g ^ N) hx₀ (fun θ => ?_) hl)
        rw [hx θ, eval_weighted_homogeneous_smul_1]
        exact h_loc_22068 θ
    · have hlo_168 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).Num_100 := by
        obtain ⟨-, -, -, -, H, hH⟩ := hM
        exact hH.mono fun s hs => hs.2.2.2.2
      filter_upwards [h_loc_3054 (h_loc_4221.and (h_arg_9350 k d n Q A Ω v hR u hu hM.2.2.1 hn hlo_168))]
        with r hr γ h_loc_1431 h_mem_16 g hg
      obtain ⟨ρ, ⟨h_loc_15463, h_loc_345⟩, x, hx₀, hx, hl⟩ := hr γ h_loc_1431 h_mem_16 g hg
      show g = 1 ↔ e = 0 ∧ (u 0).RelatedMatrixImages
      refine iff_of_false ?_ fun h => hn h.2
      rintro rfl
      rw [one_pow] at hl
      obtain rfl := path_cocycle_shift h_loc_15463 hx₀ hx hl
      exact h_loc_345 x 1 hx₀ (fun θ => by rw [hx θ, eval_weighted_homogeneous_smul_1]) hl rfl

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
