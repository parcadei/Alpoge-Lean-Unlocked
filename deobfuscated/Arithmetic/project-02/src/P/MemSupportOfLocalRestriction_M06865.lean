import P.ModelLiftingPrinciples_M51216

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open Hyperbolic_1 (Space_1)

variable {n : ℕ}

private lemma is_open_convex_line_preimage {O : Set (Space_1 n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (a v : Space_1 n) : IsOpen {l : ℂ | a + l • v ∈ O} ∧ Convex ℝ {l : ℂ | a + l • v ∈ O} := by
  refine ⟨hO.preimage (by fun_prop), ?_⟩
  have coefficient_linear_map_3 : IsLinearMap ℝ fun l : ℂ => l • v :=
    ⟨fun l m => add_smul l m v, fun c l => smul_assoc c l v⟩
  exact (hc.translate_preimage_right a).is_linear_preimage coefficient_linear_map_3

private lemma eventually_ne_zero_on_punctured_line {O : Set (Space_1 n)} {h : Space_1 n → ℂ} (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) {a v : Space_1 n} (ha : a ∈ O) (ha0 : h a ≠ 0)
    {l : ℂ} (hl : a + l • v ∈ O) : ∀ᶠ w in 𝓝[≠] l, h (a + w • v) ≠ 0 := by
  obtain ⟨h_loc_6854, hLc⟩ := is_open_convex_line_preimage hO hc a v
  set L := {l : ℂ | a + l • v ∈ O}
  have hd : DifferentiableOn ℂ (fun l : ℂ => h (a + l • v)) L :=
    hh.comp (by fun_prop) (fun l hl => hl)
  have han := hd.analyticOnNhd h_loc_6854
  rcases (han l hl).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hLc.isPreconnected hl h0
      (show (0 : ℂ) ∈ L by simpa [L] using ha)
    exact absurd (by simpa using this) ha0
  · exact h0

private lemma tendsto_add_punctured (l : ℂ) : Tendsto (fun s : ℂ => l + s) (𝓝[≠] 0) (𝓝[≠] l) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
  · exact ((continuous_const.add continuous_id).tendsto' 0 l (add_zero l)).mono_left
      nhdsWithin_le_nhds
  · simpa using hs

private lemma invariant_cover_open_set (hPL : analytic_derivative_bound_6) {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [Group G] [MulAction G Z] {π : Z → X} {x : Space_1 n → X} {O : Set (Space_1 n)} {h : Space_1 n → ℂ}
    (hπ : Order.IsInvariantCoveringOn G π univ) (hO : IsOpen O) (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O)
    (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (h_loc_16330 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      has_equivariant_lift G π (fun s => x (ζ + s • v)) (· = 1))
    {a : Space_1 n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) (b : Space_1 n) {z : Z} (hz : π z = x a) :
    IsPreconnected {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧
      ∃ τ : ℂ → Z, ContinuousOn τ {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧ τ 0 = z ∧
        (∀ s, π (τ s) = x (a + s • (b - a))) ∧ (b = a → τ 1 = z) := by
  obtain ⟨h_loc_6854, hLc⟩ := is_open_convex_line_preimage hO hc a (b - a)
  have key := hPL X Z G π (fun l => x (a + l • (b - a))) {l : ℂ | a + l • (b - a) ∈ O}
    {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} hπ h_loc_6854 hLc (fun l hl => hl.1)
    (fun l hl => by
      filter_upwards [eventually_ne_zero_on_punctured_line hO hc hh ha.1 ha.2 hl,
        eventually_nhdsWithin_of_eventually_nhds (h_loc_6854.mem_nhds hl)] with w hw h_loc_8144
      exact ⟨h_loc_8144, hw⟩)
    (hx.comp (by fun_prop) (fun l hl => hl))
    (fun l hl => by
      have exi_115 := (tendsto_add_punctured l).eventually
        (eventually_ne_zero_on_punctured_line hO hc hh ha.1 ha.2 (v := b - a) hl.1)
      have heq : ∀ s : ℂ, a + (l + s) • (b - a) = (a + l • (b - a)) + s • (b - a) := fun s => by
        rw [add_smul, add_assoc]
      simp only [heq] at exi_115 ⊢
      exact h_loc_16330 _ hl.1 _ exi_115)
  refine ⟨key.1, ?_⟩
  by_cases hba : b = a
  · subst hba
    exact ⟨fun _ => z, continuousOn_const, rfl, fun s => by simpa using hz, fun _ => rfl⟩
  · obtain ⟨τ, h_loc_6168, h_le_4907, h_arg_6663⟩ := key.2 0 z (by simpa using hz)
    exact ⟨τ, h_loc_6168, h_le_4907, h_arg_6663, fun h' => absurd h' hba⟩

private lemma mem_support_of_local_restriction (hPL : analytic_derivative_bound_6) (local_measure_eq : analytic_regularity_condition_1) {X Z G : Type} [TopologicalSpace X]
    [TopologicalSpace Z] [Group G] [MulAction G Z] {π : Z → X} {x : Space_1 n → X}
    {O : Set (Space_1 n)} {h : Space_1 n → ℂ} (hπ : Order.IsInvariantCoveringOn G π univ) (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (h_loc_16330 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      has_equivariant_lift G π (fun s => x (ζ + s • v)) (· = 1))
    {a : Space_1 n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) {z : Z} (hz : π z = x a) :
    ∃ τ : Space_1 n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ a = z ∧ ∀ ξ, π (τ ξ) = x ξ := by
  classical
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hSo : IsOpen S := hh.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
  choose h_loc_14616 h_loc_6168 h_le_4907 h_arg_6663 h_loc_878 using fun p : S => (invariant_cover_open_set hPL hπ hO hc hh hx h_loc_16330 ha p hz).2
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.2 hπ.covering
  have h_loc_17868 : Continuous fun q : S × ℂ => a + q.2 • ((q.1 : Space_1 n) - a) := by fun_prop
  have hcont : Continuous fun p : S => h_loc_14616 p 1 := by
    refine local_measure_eq S X Z π {q : S × ℂ | a + q.2 • ((q.1 : Space_1 n) - a) ∈ S} (fun q => h_loc_14616 q.1 q.2) hcov
      (hSo.preimage h_loc_17868) ?_ (fun p => ⟨by simpa using ha, by simp,
        (invariant_cover_open_set hPL hπ hO hc hh hx h_loc_16330 ha p hz).1, h_loc_6168 p⟩)
      (continuous_const.congr fun p => (h_le_4907 p).symm)
    exact (hx.comp h_loc_17868.continuousOn fun q hq => hq).congr fun q _ => h_arg_6663 q.1 q.2
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨fun ξ => if hξ : ξ ∈ S then h_loc_14616 ⟨ξ, hξ⟩ 1 else (hsurj ξ).choose, ?_, ?_, fun ξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hcont.congr fun p => ?_
    simp [p.2]
  · simp [ha, h_loc_878 ⟨a, ha⟩ rfl]
  · by_cases hξ : ξ ∈ S
    · simpa [hξ] using h_arg_6663 ⟨ξ, hξ⟩ 1
    · simpa [hξ] using (hsurj ξ).choose_spec

theorem differentiable_continuation_condition : core_extension_condition := by
  intro hPL local_measure_eq n X Z G _ _ _ _ π x O h hπ hO hc hh hx h_loc_16330
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨?_, fun ζ z hz => ?_⟩
  · rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · rw [hS]
      exact isPreconnected_empty
    · refine isPreconnected_of_forall a fun p hp => ⟨(fun l : ℂ => a + l • (p - a)) ''
        {l : ℂ | a + l • (p - a) ∈ S}, ?_, ⟨0, by simpa using ha, by simp⟩,
        ⟨1, by simpa using hp, by simp⟩, ?_⟩
      · rintro _ ⟨l, hl, rfl⟩
        exact hl
      · exact (invariant_cover_open_set hPL hπ hO hc hh hx h_loc_16330 ha p (hsurj a).choose_spec).1.image _
          (by fun_prop)
  by_cases hζ : ζ ∈ S
  · exact mem_support_of_local_restriction hPL local_measure_eq hπ hO hc hh hx h_loc_16330 hζ hz
  have h_loc_6163 : ∃ τ₀ : Space_1 n → Z, ContinuousOn τ₀ S ∧ ∀ ξ, π (τ₀ ξ) = x ξ := by
    rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · exact ⟨fun ξ => (hsurj ξ).choose, by rw [hS]; exact continuousOn_empty _,
        fun ξ => (hsurj ξ).choose_spec⟩
    · obtain ⟨τ, h_loc_6168, -, h_arg_6663⟩ := mem_support_of_local_restriction hPL local_measure_eq hπ hO hc hh hx h_loc_16330 ha (hsurj a).choose_spec
      exact ⟨τ, h_loc_6168, h_arg_6663⟩
  obtain ⟨τ₀, h_loc_6168, h_arg_6663⟩ := h_loc_6163
  refine ⟨Function.update τ₀ ζ z, h_loc_6168.congr fun ξ hξ => ?_, by simp, fun ξ => ?_⟩
  · rw [Function.update_of_ne (by rintro rfl; exact hζ hξ)]
  · by_cases hξ : ξ = ζ
    · subst hξ
      simpa using hz
    · rw [Function.update_of_ne hξ]
      exact h_arg_6663 ξ

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
