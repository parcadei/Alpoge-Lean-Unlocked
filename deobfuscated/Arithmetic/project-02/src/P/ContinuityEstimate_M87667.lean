import P.ModelLiftingPrinciples_M51216

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

section Lemmas
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private lemma exists_local_branches_with_estimates (h_loc_17243 : covering_branches_off_finite_set) {C : BoundaryClosedFlags X 1} {π : Z → X} (commuting_matrix_polynomial_relation : C.radial_contraction_condition)
    (hpr : IsInvariantCoveringOn G π C.Ω) {t : ℂ} (ht : t ∉ integral_family_over_fraction_field C) : ∃ O ∈ 𝓝 t, ∃ τ : Fin C.finrank_adjoin_le_card_of_galois_labels → ℂ → Z,
      (∀ i, IndependentDerivationEstimates (C.pull π) O (τ i)) ∧ ∀ t' ∈ O, ∀ g : X → ℝ, ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t'), g x = ∑ i, g (π (τ i t')) := by
  obtain ⟨-, hfin, h_mem_411, -, -⟩ := h_loc_17243 X Z G C π commuting_matrix_polynomial_relation hpr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := h_mem_411 (ball t ε) isOpen_ball (convex_ball t ε) hball
  refine ⟨ball t ε, ball_mem_nhds t hε, τ, hτ, fun t' ht' g => ?_⟩
  rw [← (hbij t' ht').image_eq, finsum_mem_image (hbij t' ht').injOn, finsum_mem_univ,
    finsum_eq_sum_of_fintype]

private lemma fiber_sum_estimate (h_loc_17243 : covering_branches_off_finite_set) {C : BoundaryClosedFlags X 1} {π : Z → X} (commuting_matrix_polynomial_relation : C.radial_contraction_condition)
    (hpr : IsInvariantCoveringOn G π C.Ω) {L : X → ℝ} (hL : ContinuousOn L C.Ω) {t : ℂ} (ht : t ∉ integral_family_over_fraction_field C) :
    ContinuousAt (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), L x) t := by
  obtain ⟨O, hO, τ, hτ, hsum⟩ := exists_local_branches_with_estimates h_loc_17243 commuting_matrix_polynomial_relation hpr ht
  have hi : ∀ i, ContinuousAt (fun t' => L (π (τ i t'))) t := fun i =>
    (hL.comp (hpr.covering.continuousOn.comp (hτ i).2.1 fun t' ht' => ((hτ i).2.2 t' ht').1)
      fun t' ht' => ((hτ i).2.2 t' ht').1).continuousAt hO
  have hcont : ContinuousAt (fun t' => ∑ i, L (π (τ i t'))) t := tendsto_finsetSum Finset.univ fun i _ => hi i
  exact hcont.congr (eventually_of_mem hO fun t' ht' => (hsum t' ht' L).symm)

end Lemmas

private lemma fiber_sum_away_from_support {X : Type} (C : BoundaryClosedFlags X 1) (L : X → ℝ) (δ c : ℝ) (a : ℂ →₀ ℝ)
    (hcont : ∀ t ∉ integral_family_over_fraction_field C, ContinuousAt (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), L x) t)
    (ha : ∀ s : Space_1 1, MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset s, L x -
      (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + exists_bounded_radical_certificate s)| ≤ c) :
    ↑a.support ⊆ integral_family_over_fraction_field C := by
  intro β hβ
  by_contra hr
  have hβ' : β ∈ a.support := hβ
  have h_loc_16313 : a β ≠ 0 := Finsupp.mem_support_iff.1 hβ'
  have h_loc_16538 : ∀ t : ℂ, exists_bounded_radical_certificate (field_range_le_of_ratios_generate t) = ‖t‖ ^ 2 := fun t => by simp [exists_bounded_radical_certificate, field_range_le_of_ratios_generate]
  set E := a.support.erase β with hE
  set f : ℂ → ℝ := fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), L x -
    ((∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2)) + δ * Real.log (1 + ‖t‖ ^ 2)) with hf
  have hfc : ContinuousAt f β := by
    refine (hcont β hr).sub (ContinuousAt.add ?_ ?_)
    · refine tendsto_finsetSum E fun β' hβ' => ContinuousAt.mul continuousAt_const ?_
      refine ContinuousAt.log (by fun_prop) ?_
      have : β' ≠ β := (Finset.mem_erase.1 hβ').1
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 this.symm))
    · refine continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by positivity))
  have hlo_102 : ∀ t, t ≠ β → t ∉ E → t ∉ integral_family_over_fraction_field C → |f t - a β * Real.log (‖t - β‖ ^ 2)| ≤ c := by
    intro t h_loc_24212 h_mem_58 trace_bound_of_entry_bounds
    have h1 : MvPolynomial.eval (field_range_le_of_ratios_generate t) C.Δ ≠ 0 := trace_bound_of_entry_bounds
    have h2 : (field_range_le_of_ratios_generate t) 0 ∉ a.support := by
      intro h
      exact h_mem_58 (Finset.mem_erase.2 ⟨h_loc_24212, h⟩)
    have := ha (field_range_le_of_ratios_generate t) h1 h2
    have hsum : (a.sum fun β r => r * Real.log (‖(field_range_le_of_ratios_generate t) 0 - β‖ ^ 2)) =
        a β * Real.log (‖t - β‖ ^ 2) + ∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2) := by
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hβ']
      rfl
    rw [hsum, h_loc_16538] at this
    convert this using 2
    simp only [hf]
    ring
  have h_lt_42 : ∀ᶠ t in 𝓝[≠] β, |f t - f β| < 1 := by
    have := hfc.eventually (Metric.ball_mem_nhds (f β) one_pos)
    refine nhdsWithin_le_nhds (this.mono fun t ht => ?_)
    simpa [Real.dist_eq] using ht
  have h_loc_17698 : ∀ᶠ t in 𝓝[≠] β, t ∉ E := by
    have h_loc_3863 : β ∉ E := Finset.notMem_erase β a.support
    exact nhdsWithin_le_nhds ((E.finite_toSet.isClosed.isOpen_compl).mem_nhds h_loc_3863)
  have h_lt_1011 : ∀ᶠ t in 𝓝[≠] β, t ∉ integral_family_over_fraction_field C := by
    have hcont' : Continuous fun t : ℂ => MvPolynomial.eval (field_range_le_of_ratios_generate t) C.Δ :=
      (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
    have : {t : ℂ | MvPolynomial.eval (field_range_le_of_ratios_generate t) C.Δ ≠ 0} ∈ 𝓝 β :=
      (isOpen_ne_fun hcont' continuous_const).mem_nhds hr
    exact nhdsWithin_le_nhds this
  have h_ne_183 : ∀ᶠ t in 𝓝[≠] β, t ≠ β := self_mem_nhdsWithin
  set M := (c + |f β| + 1) / |a β| with hM
  have hlim : Tendsto (fun t : ℂ => Real.log (‖t - β‖ ^ 2)) (𝓝[≠] β) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℂ => ‖t - β‖ ^ 2) (𝓝 β) (𝓝 (‖β - β‖ ^ 2)) := by
        exact ((continuous_id.sub continuous_const).norm.pow 2).tendsto β
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [h_ne_183] with t ht
      exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ht)) 2
  have h_lt_1172 : ∀ᶠ t in 𝓝[≠] β, Real.log (‖t - β‖ ^ 2) < -M := hlim.eventually (eventually_lt_atBot _)
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := (h_lt_42.and (h_loc_17698.and (h_lt_1011.and (h_ne_183.and h_lt_1172)))).exists
  have hk := hlo_102 t h4 h2 h3
  have hpos : 0 < |a β| := abs_pos.2 h_loc_16313
  have hbound : |a β| * |Real.log (‖t - β‖ ^ 2)| ≤ c + |f β| + 1 := by
    rw [← abs_mul]
    have e1 : |a β * Real.log (‖t - β‖ ^ 2)| ≤ |f t - a β * Real.log (‖t - β‖ ^ 2)| + |f t| := by
      have := abs_sub (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))
      simp only [sub_sub_cancel] at this
      linarith [abs_sub_comm (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))]
    have e2 : |f t| ≤ |f β| + 1 := by
      have := abs_sub_abs_le_abs_sub (f t) (f β)
      linarith
    linarith
  have hlt : M < |Real.log (‖t - β‖ ^ 2)| := by
    rw [abs_of_neg (by
      have : 0 ≤ M := div_nonneg (by linarith [abs_nonneg (f β), show 0 ≤ c from (abs_nonneg _).trans hk]) hpos.le
      linarith)]
    linarith
  have : c + |f β| + 1 < |a β| * |Real.log (‖t - β‖ ^ 2)| := by
    have := mul_lt_mul_of_pos_left hlt hpos
    rwa [hM, mul_div_cancel₀ _ hpos.ne'] at this
  linarith

private lemma exists_uniform_boundary_bound {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] [MulAction G T] {C : BoundaryClosedFlags X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hd : BoundaryBundleData G C π c s L) : ∃ K, 0 ≤ K ∧ ∀ x ∈ C.Ω, Real.log (lie_word_functional_of_graph_condition π s x) ≤ L x + K := by
  obtain ⟨-, C₀, hC₀⟩ := hd.balanced_direction_estimate
  refine ⟨max (Real.log C₀) 0, le_max_right _ _, fun x hx => ?_⟩
  have hsum : ∀ u : Finset (π ⁻¹' {x}), ∑ z ∈ u, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro u
    have is_unit_of_matrix_base_change : ∑ z ∈ u, ‖s z‖ ^ 2 = ∑ z ∈ u.map (Function.Embedding.subtype _), ‖s z‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [is_unit_of_matrix_base_change]
    refine hC₀ x hx _ fun z hz => ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hz
    exact y.2
  have hnn : 0 ≤ fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := fun z => by positivity
  have eval2_smul_of_is_homogeneous : Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := summable_of_sum_le hnn hsum
  have hle : lie_word_functional_of_graph_condition π s x ≤ C₀ * Real.exp (L x) := eval2_smul_of_is_homogeneous.tsum_le_of_sum_le hsum
  obtain ⟨z, hz, log_height_le_of_size_bound⟩ := hd.alive (C.p x) x ⟨hx, rfl⟩
  have hpos : 0 < lie_word_functional_of_graph_condition π s x :=
    lt_of_lt_of_le (by positivity) (eval2_smul_of_is_homogeneous.le_tsum ⟨z, hz⟩ fun j _ => hnn j)
  have hC : 0 < C₀ := pos_of_mul_pos_left (hpos.trans_le hle) (Real.exp_pos _).le
  calc Real.log (lie_word_functional_of_graph_condition π s x) ≤ Real.log (C₀ * Real.exp (L x)) := Real.log_le_log hpos hle
    _ = Real.log C₀ + L x := by rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ L x + max (Real.log C₀) 0 := by linarith [le_max_left (Real.log C₀) 0]

theorem continuity_estimate_1 : compatibility_condition_17 := by
  intro _ h_loc_17243 hgauge hconn htrace h_loc_20923 h_loc_16942 X Z G T _ _ _ _ _ _ C π c s L δ k β e σ r₀ m hd exists_weighted_homogeneous_monic_relation h_loc_5964
    h_loc_21134
  obtain ⟨t₀⟩ : Nonempty T := inferInstance
  obtain ⟨u, hu⟩ := hgauge X Z G T C π c s L t₀ hd
  obtain ⟨μ, a, ha⟩ := hconn X Z G T C π c s L t₀ u hd hu
  obtain ⟨-, -, hμ, hW, hA, h_loc_23120⟩ :=
    htrace X Z G T C π c (fun x => Real.log (lie_word_functional_of_graph_condition π s x)) μ a u hd.eventually_transfer_to_alg_closed_fields hd.principal ha
  obtain ⟨-, hfin, -⟩ := h_loc_17243 X Z G C π hd.eventually_transfer_to_alg_closed_fields hd.principal
  set S := hfin.toFinset with hS
  have hSc : ((↑S : Set ℂ)ᶜ) = (integral_family_over_fraction_field C)ᶜ := by simp [hS]
  have h_mem_2308 : ∀ t, t ∈ S ↔ t ∈ integral_family_over_fraction_field C := fun t => hfin.mem_toFinset
  obtain ⟨b, c₀, hb⟩ := exists_weighted_homogeneous_monic_relation
  have hsupp := fiber_sum_away_from_support C L δ c₀ b
    (fun t ht => fiber_sum_estimate h_loc_17243 hd.eventually_transfer_to_alg_closed_fields hd.principal hd.cont ht) hb
  obtain ⟨K, hK0, hK⟩ := exists_uniform_boundary_bound hd
  have h_loc_18681 : weighted_point_condition_1 S (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), Real.log (lie_word_functional_of_graph_condition π s x)) δ := by
    refine ⟨hSc ▸ hW, fun t ht => ?_, b, c₀ + C.finrank_adjoin_le_card_of_galois_labels * K, fun t ht => ?_⟩
    · rw [(h_loc_23120 t ((h_mem_2308 t).not.1 ht)).1]
      exact finsum_nonneg fun x => finsum_nonneg fun hx => hμ x hx.1
    · have trace_bound_of_entry_bounds : t ∉ integral_family_over_fraction_field C := (h_mem_2308 t).not.1 ht
      obtain ⟨O, hO, τ, hτ, hsum⟩ := exists_local_branches_with_estimates h_loc_17243 hd.eventually_transfer_to_alg_closed_fields hd.principal trace_bound_of_entry_bounds
      have h_mem_1748 := mem_of_mem_nhds hO
      have h1 := hb (field_range_le_of_ratios_generate t) trace_bound_of_entry_bounds fun h => trace_bound_of_entry_bounds (hsupp h)
      have h_loc_16538 : exists_bounded_radical_certificate (field_range_le_of_ratios_generate t) = ‖t‖ ^ 2 := by simp [exists_bounded_radical_certificate, field_range_le_of_ratios_generate]
      have hbs : (b.sum fun β r => r * Real.log (‖(field_range_le_of_ratios_generate t) 0 - β‖ ^ 2)) =
          ∑ β ∈ S, b β * Real.log (‖t - β‖ ^ 2) :=
        Finsupp.sum_of_support_subset b (fun x hx => (h_mem_2308 x).2 (hsupp hx)) _ fun _ _ => by simp
      rw [hbs, h_loc_16538] at h1
      have h2 : ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), Real.log (lie_word_functional_of_graph_condition π s x) ≤ ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), L x + C.finrank_adjoin_le_card_of_galois_labels * K := by
        rw [hsum t h_mem_1748, hsum t h_mem_1748]
        calc ∑ i, Real.log (lie_word_functional_of_graph_condition π s (π (τ i t))) ≤ ∑ i, (L (π (τ i t)) + K) :=
              Finset.sum_le_sum fun i _ => hK _ ((hτ i).2.2 t h_mem_1748).1
          _ = ∑ i, L (π (τ i t)) + C.finrank_adjoin_le_card_of_galois_labels * K := by simp [Finset.sum_add_distrib]
      linarith [(abs_le.1 h1).2]
  have h_mem_94 : ∀ i, β i ∈ S.insertNone := by
    intro i
    cases hi : β i with
    | none => exact Finset.none_mem_insertNone
    | some b' => exact Finset.some_mem_insertNone.2 ((h_mem_2308 b').2 ((h_loc_5964.2.2.1 i).2.1 b' hi))
  have key := h_loc_20923 S (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), Real.log (lie_word_functional_of_graph_condition π s x))
    (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), a x) (fun b' => ∑ i with β i = b', m i) δ C.finrank_adjoin_le_card_of_galois_labels h_loc_18681 (hSc ▸ hA)
    (fun t ht => by rw [(h_loc_23120 t ((h_mem_2308 t).not.1 ht)).1]; exact (h_loc_23120 t ((h_mem_2308 t).not.1 ht)).2) fun b' hb' =>
      h_loc_16942 X Z G T C π c _ μ a u k β e σ r₀ m b' hd.eventually_transfer_to_alg_closed_fields hd.principal ha h_loc_5964 h_loc_21134 fun c' hc' => by
        subst hc'
        exact (h_mem_2308 c').1 (Finset.some_mem_insertNone.1 hb')
  rwa [Finset.sum_fiberwise_of_maps_to fun i _ => h_mem_94 i] at key

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
