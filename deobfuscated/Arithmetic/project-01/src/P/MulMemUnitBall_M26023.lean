import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem norm_mul_lt_radius {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    ‖(r : ℂ) * t‖ < r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have : ‖t‖ < 1 := by simpa using ht
  nlinarith [norm_nonneg t]

private theorem mul_mem_unit_ball {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (norm_mul_lt_radius hr ht).trans_le hr1

private theorem differentiable_germ_rescale {κ : Type} {f : ℂ → κ → ℂ} (hf : DifferentiablePointGerm f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    DifferentiablePointGerm fun t => f ((r : ℂ) * t) := by
  intro i
  exact (hf i).comp ((differentiable_id.const_mul (r : ℂ)).differentiableOn)
    (fun t ht => mul_mem_unit_ball hr hr1 ht)

private theorem complex_family_growth_dilation {κ : Type} {n : ℕ} {f : ℂ → κ → ℂ} (hf : complex_family_growth n f) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : complex_family_growth n fun t => f ((r : ℂ) * t) := by
  intro j
  obtain ⟨P, hP, h⟩ := hf j
  exact ⟨P, hP, fun t ht => h _ (mul_mem_unit_ball hr hr1 ht)⟩

private theorem integral_model_dilation {τ : ℂ → WittCoordinateLift g} (hτ : PowerSeriesIntegralModel τ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    PowerSeriesIntegralModel fun t => τ ((r : ℂ) * t) := by
  obtain ⟨h_loc_23680, hs, t₁, ht₁, eva_108⟩ := hτ
  refine ⟨differentiable_germ_rescale (f := exists_uniform_residue_bound τ) h_loc_23680 hr hr1, fun t ht => hs _ (mul_mem_unit_ball hr hr1 ht), ?_⟩
  by_contra hc
  push Not at hc
  apply eva_108
  ext a b
  have han : AnalyticOnNhd ℂ (fun t => τ t a b) (Metric.ball 0 1) :=
    (h_loc_23680 (a, b)).analyticOnNhd Metric.isOpen_ball
  have exi_115 : (fun t => τ t a b) =ᶠ[nhds 0] fun _ => τ 0 a b := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
    have hmem : (r : ℂ)⁻¹ * t ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [mem_ball_zero_iff] at ht
      rw [inv_mul_lt_iff₀ hr, mul_one]
      exact ht
    have := hc _ hmem
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul, mul_zero] at this
    rw [this]
  exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos) exi_115 ht₁

private theorem differentiable_on_period_curve {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → WittCoordinateLift g} (hτ : DifferentiablePointGerm (exists_uniform_residue_bound τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ exi_130 g) (i : FiniteRelationWitnesses g M) :
    DifferentiableOn ℂ (fun t => number_field_evaluation_estimate M (τ t) i) (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun t => (fun a b => τ t a b : Fin g → Fin g → ℂ)) (Metric.ball 0 1) :=
    differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => hτ (a, b)
  exact (hb.integral_of_derivation_valuation_bounds i).comp h1 (fun t ht => hs t ht)

private theorem analytic_family_vanishing {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → WittCoordinateLift g} (hτ : DifferentiablePointGerm (exists_uniform_residue_bound τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ exi_130 g) {f : WittCoordinateLift g → ℂ} (hf : f ∈ F.exists_valuation_comparison_family (number_field_evaluation_estimate M)) :
    DifferentiableOn ℂ (fun t => f (τ t)) (Metric.ball 0 1) := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  have hφ := differentiable_on_period_curve hb hτ hs
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hφ i)

private theorem zero_on_ball_or_zero_of_mul {f₁ f₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1)) (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t * f₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, f₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₁, ht₁, hf₁⟩, t₂, ht₂, hf₂⟩ := hc
  have ha₁ := h₁.analyticOnNhd Metric.isOpen_ball
  have ha₂ := h₂.analyticOnNhd Metric.isOpen_ball
  have exi_115 : f₂ =ᶠ[nhds t₁] 0 := by
    filter_upwards [(ha₁ t₁ ht₁).continuousAt.eventually_ne hf₁, Metric.isOpen_ball.mem_nhds ht₁]
      with t ht ht'
    exact (mul_eq_zero.1 (h t ht')).resolve_left ht
  exact hf₂ (ha₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    ht₁ exi_115 ht₂)

private theorem countable_singleton_orbit (Γ : Subgroup (GermExpressionBound g)) (p : WittCoordinateLift g) : (mem_of_iterate_smul_relation Γ {p}).Countable := by
  have : Countable (upper_half_plane_relation g ℤ) := inferInstanceAs (Countable (power_series_order_ideal g → power_series_order_ideal g → ℤ))
  refine (Set.countable_range fun γ : GermExpressionBound g => arithmeticAction_1 γ.1 p).mono ?_
  rintro _ ⟨γ, -, _, rfl, rfl⟩
  exact ⟨γ, rfl⟩

private theorem uncountable_integral_model_image {τ : ℂ → WittCoordinateLift g} (hτ : PowerSeriesIntegralModel τ) :
    ¬ (τ '' Metric.ball 0 1).Countable := by
  obtain ⟨h_loc_23680, -, t₁, ht₁, eva_108⟩ := hτ
  obtain ⟨a, b, hab⟩ : ∃ a b, τ t₁ a b ≠ τ 0 a b := by
    by_contra h
    push Not at h
    exact eva_108 (Matrix.ext h)
  intro h_loc_18314
  set φ : ℂ → ℝ := fun t => ‖τ t a b - τ 0 a b‖ with hφ
  have hcont : ContinuousOn φ (Metric.ball 0 1) :=
    (((h_loc_23680 (a, b)).continuousOn).sub continuousOn_const).norm
  have hconn : IsPreconnected (φ '' Metric.ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ hcont
  have hc' : (φ '' Metric.ball 0 1).Countable := by
    have : φ '' Metric.ball 0 1 = (fun x : WittCoordinateLift g => ‖x a b - τ 0 a b‖) '' (τ '' Metric.ball 0 1) := by
      rw [Set.image_image]
    rw [this]
    exact h_loc_18314.image _
  have hpos : 0 < φ t₁ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have h_loc_14752 : Set.Icc 0 (φ t₁) ⊆ φ '' Metric.ball 0 1 :=
    hconn.Icc_subset ⟨0, Metric.mem_ball_self one_pos, by simp [hφ]⟩ ⟨t₁, ht₁, rfl⟩
  have h0 := MeasureTheory.measure_mono_null h_loc_14752 (hc'.measure_zero MeasureTheory.volume)
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  linarith

private theorem vanishing_closure_subset {M : ℕ} {Y Z : Set (WittCoordinateLift g)} (int_109 : F.Closed_1 (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)) Z)
    (h_loc_1991 : Y ⊆ Z) :
    {x ∈ exi_130 g | ∀ f ∈ F.exists_valuation_comparison_family (number_field_evaluation_estimate M), (∀ y ∈ Y, f y = 0) → f x = 0} ⊆ Z := by
  obtain ⟨T, hT, rfl⟩ := int_109
  intro x hx
  exact ⟨hx.1, fun f hf => hx.2 f (hT hf) fun y hy => (h_loc_1991 hy).2 f hf⟩

end SiegelGeometry

theorem SiegelGeometry.DifferentialMatrices.consequence_of_shift_and_polynomial_atlas : SiegelGeometry.nondegenerate_matrix_conditions → SiegelGeometry.polynomial_continuity_condition_17 → SiegelGeometry.small_range_lie_subspace_laws → SiegelGeometry.binary_lie_comparison_property → SiegelGeometry.uniform_valuative_condition → SiegelGeometry.multivariate_polynomial_system_condition → SiegelGeometry.F.coordinate_field → SiegelGeometry.F.projective_image_homogenization_principle → SiegelGeometry.F.zilber_pink_height_conjecture → SiegelGeometry.F.exists_symplectic_action_with_shift → SiegelGeometry.extension_polynomial_atlas_condition → SiegelGeometry.adjoint_mem_and_neg_eigenvalue → SiegelGeometry.adjoint_translation_formula := by
  intro hL2 _ polynomial_matrix_data_4 hA2 finite_index_condition_24 h_loc_17036 hK1 hK2 h_loc_5254 hN1 h_loc_3925 pol_110 g M 𝒯 h_lt_972 h_le_13 V 𝔥 N v τ w hV h_exists_154 hw hw1 hw0
    h_loc_10773 hadm h_le_3771 hτ
  have h_loc_18898 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hps : τ 0 ∈ SiegelGeometry.exi_130 g := h_exists_154.2.1 0 h_loc_18898
  obtain ⟨c, c', η, -, -, -, -, -, hbase⟩ := h_lt_972.2.2
  have hA := hA2 g M 𝒯 h_lt_972
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (hA.2.2.2.1 (τ 0) hps)
  have hcont : ContinuousAt (fun t => SiegelGeometry.number_field_evaluation_estimate M (τ t) c₀) 0 :=
    ((SiegelGeometry.differentiable_on_period_curve hbase h_exists_154.1 h_exists_154.2.1 c₀).differentiableAt
      (Metric.isOpen_ball.mem_nhds h_loc_18898)).continuousAt
  obtain ⟨ε, hε, h_ne_zero_914⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne hc₀)
  set r : ℝ := min ε 1 with h_arg_1849
  have hr : 0 < r := lt_min hε one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set τ₁ : ℂ → SiegelGeometry.WittCoordinateLift g := fun t => τ ((r : ℂ) * t) with hτ₁
  set w₁ : ℂ → SiegelGeometry.HomogeneousDerivationPolynomial g ℂ := fun t => w ((r : ℂ) * t) with hw₁
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ht => SiegelGeometry.mul_mem_unit_ball hr hr1 ht
  have h0 : τ₁ 0 = τ 0 := by simp [hτ₁]
  have h_loc_10550 : SiegelGeometry.PowerSeriesIntegralModel τ₁ := SiegelGeometry.integral_model_dilation h_exists_154 hr hr1
  have h_loc_15711 : ∀ t ∈ Metric.ball (0 : ℂ) 1, SiegelGeometry.number_field_evaluation_estimate M (τ₁ t) c₀ ≠ 0 := by
    intro t ht
    refine h_ne_zero_914 ?_
    rw [dist_zero_right]
    exact (SiegelGeometry.norm_mul_lt_radius hr ht).trans_le (min_le_left _ _)
  obtain ⟨𝔩, h_loc_12790, hws, h_le_6905⟩ := h_le_13 τ₁ c₀ h_loc_10550 h_loc_15711
  rw [h0] at h_loc_12790 hws h_le_6905
  have h_loc_9829 := pol_110 g 𝔥 𝔩 N v τ₁ w₁ h_loc_10550.1 (SiegelGeometry.differentiable_germ_rescale hw hr hr1) (SiegelGeometry.complex_family_growth_dilation hw1 hr hr1)
    (by simpa [hw₁] using hw0) h_loc_10773 (by rwa [h0]) (by rwa [h0])
    (fun t ht => by rw [h0]; exact ⟨hws t ht, (hτ _ (hmem t ht)).2⟩)
  rw [h0] at h_loc_9829
  set Y : Set (SiegelGeometry.WittCoordinateLift g) := τ₁ '' Metric.ball 0 1 with hY
  set W : Set (SiegelGeometry.WittCoordinateLift g) :=
    {x ∈ SiegelGeometry.exi_130 g | ∀ f ∈ SiegelGeometry.F.exists_valuation_comparison_family (SiegelGeometry.number_field_evaluation_estimate M), (∀ y ∈ Y, f y = 0) → f x = 0} with hW
  have orbit_height := finite_index_condition_24 g M 𝒯 h_lt_972
  have hYX : Y ⊆ SiegelGeometry.exi_130 g := by
    rintro _ ⟨t, ht, rfl⟩
    exact h_loc_10550.2.1 t ht
  have hYW : Y ⊆ W := fun y hy => ⟨hYX hy, fun f _ hf => hf y hy⟩
  have h_mem_569 : τ 0 ∈ Y := ⟨0, h_loc_18898, h0⟩
  have hpW : τ 0 ∈ W := hYW h_mem_569
  have h_loc_15165 : SiegelGeometry.F.matrix_domain_condition (SiegelGeometry.exi_130 g) (SiegelGeometry.F.exists_valuation_comparison_family (SiegelGeometry.number_field_evaluation_estimate M)) W := by
    refine (hK2 _ _ _ _ _ orbit_height).1 Y hYX ⟨_, h_mem_569⟩ ?_
    intro f hf f' hf' hff'
    have hd := SiegelGeometry.analytic_family_vanishing hbase h_loc_10550.1 h_loc_10550.2.1 hf
    have hd' := SiegelGeometry.analytic_family_vanishing hbase h_loc_10550.1 h_loc_10550.2.1 hf'
    rcases SiegelGeometry.zero_on_ball_or_zero_of_mul hd hd' (fun t ht => hff' _ ⟨t, ht, rfl⟩) with h | h
    · left
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
    · right
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
  have hWV : W ⊆ V := SiegelGeometry.vanishing_closure_subset hV (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hτ _ (hmem t ht)).1)
  obtain ⟨h_loc_7548, h_loc_1048⟩ := h_loc_5254 _ _ _ _ _ orbit_height
  have hprime := ((hK2 _ _ _ _ _ orbit_height).2 c₀).1 W h_loc_15165 ⟨_, hpW, hc₀⟩
  have h_loc_20137 := h_loc_1048 W c₀ h_loc_15165 ⟨_, hpW, hc₀⟩
  set a := SiegelGeometry.F.dim (SiegelGeometry.exi_130 g) (SiegelGeometry.F.exists_valuation_comparison_family (SiegelGeometry.number_field_evaluation_estimate M)) W with ha
  have log_height_rat_cast_le_1 : SiegelGeometry.complex_family_growth a fun t => SiegelGeometry.tangent_minor_cross_identity M c₀ (τ₁ t) := by
    intro j
    have hnot : ¬ SiegelGeometry.F.ideal_coordinate_condition_1 (SiegelGeometry.F.vanishing_of_homogeneous_saturation (SiegelGeometry.number_field_evaluation_estimate M) c₀ W) j := by
      intro hind
      have := ((hK1 _ _ hprime.1).1 (a + 1)).2 ⟨j, hind⟩
      omega
    simp only [SiegelGeometry.F.ideal_coordinate_condition_1, not_forall] at hnot
    obtain ⟨R, h_mem_1190, hR⟩ := hnot
    refine ⟨R, hR, fun t ht => ?_⟩
    have hx : SiegelGeometry.F.exists_intermediate_field_with_indep_generators (SiegelGeometry.number_field_evaluation_estimate M) c₀ (τ₁ t) ∈
        SiegelGeometry.F.exists_intermediate_field_with_indep_generators (SiegelGeometry.number_field_evaluation_estimate M) c₀ '' {x ∈ W | SiegelGeometry.number_field_evaluation_estimate M x c₀ ≠ 0} :=
      ⟨τ₁ t, ⟨hYW ⟨t, ht, rfl⟩, h_loc_15711 t ht⟩, rfl⟩
    have := (MvPolynomial.mem_vanishingIdeal_iff.1 h_mem_1190) _ hx
    simpa [MvPolynomial.aeval_rename, SiegelGeometry.F.exists_intermediate_field_with_indep_generators, SiegelGeometry.tangent_minor_cross_identity, Function.comp_def] using this
  have h_loc_24007 := h_le_6905 _ a h_loc_9829 log_height_rat_cast_le_1
  obtain ⟨h_arg_9682, hadm₂, h_mem_2138, -, h_arg_7790⟩ := (polynomial_matrix_data_4 g (τ 0)).2.2.1 𝔩 h_loc_12790
  have h_diff_7 := ((polynomial_matrix_data_4 g (τ 0)).2.1 𝔥 hadm).2.2.2.2.2 h_le_3771.le
  rw [← h_diff_7] at h_arg_7790
  have hle : SiegelGeometry.dyadic_quadratic_valuation_bound h_arg_9682 (τ 0) ≤ SiegelGeometry.sd (τ 0) + a := by omega
  obtain ⟨h_arg_4310, h_arg_2648, -⟩ := (polynomial_matrix_data_4 g (τ 0)).2.1 h_arg_9682 hadm₂
  obtain ⟨hS₂, h_arg_13913⟩ := (h_loc_17036 g M 𝒯 h_lt_972).1 h_arg_9682 (τ 0) h_arg_4310
  have h_loc_17714 : ∀ x : SiegelGeometry.WittCoordinateLift g, SiegelGeometry.arithmeticAction_1 (1 : SiegelGeometry.GermExpressionBound g).1 x = x := by
    intro x
    rw [(hL2 g).1]
    simpa [SiegelGeometry.exists_derivation_over_algebraic_extension] using ((hL2 g).2.2.1 x).1
  have h_subset_129 : W ⊆ SiegelGeometry.mem_of_iterate_smul_relation (SiegelGeometry.trace_span_of_paired_scalars g M) (SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses h_arg_9682 (τ 0)) := SiegelGeometry.vanishing_closure_subset hS₂.1 (by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨1, (SiegelGeometry.trace_span_of_paired_scalars g M).one_mem, τ₁ t, ?_, (h_loc_17714 _).symm⟩
    rw [← h_arg_2648]
    exact h_mem_2138 (hws t ht))
  have h_loc_4158 : SiegelGeometry.dyadic_derivation_condition (SiegelGeometry.trace_span_of_paired_scalars g M) (SiegelGeometry.mem_of_iterate_smul_relation (SiegelGeometry.trace_span_of_paired_scalars g M) (SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses h_arg_9682 (τ 0))) :=
    ((h_loc_3925 g M 𝒯 h_lt_972).1 _).2 ⟨h_arg_9682, τ 0, hadm₂, rfl⟩
  have hmono := (hN1 _ _ _ h_loc_7548).2.2.2.1
  obtain ⟨h_arg_1559, h_arg_179, -⟩ := (polynomial_matrix_data_4 g (τ 0)).2.2.2 hps
  obtain ⟨hO, -⟩ := (h_loc_17036 g M 𝒯 h_lt_972).1 ⊥ (τ 0) h_arg_1559
  rw [h_arg_179] at hO
  have h_subset_44 : SiegelGeometry.mem_of_iterate_smul_relation (SiegelGeometry.trace_span_of_paired_scalars g M) {τ 0} ⊆ W := by
    rintro x ⟨γ, hγ, y, rfl, rfl⟩
    rw [← hA.2.2.2.2.2.1 W h_loc_15165.1]
    exact ⟨γ, hγ, τ 0, hpW, rfl⟩
  have h_ne_79 : SiegelGeometry.mem_of_iterate_smul_relation (SiegelGeometry.trace_span_of_paired_scalars g M) {τ 0} ≠ W := by
    intro h_loc_689
    exact SiegelGeometry.uncountable_integral_model_image h_loc_10550
      (((SiegelGeometry.countable_singleton_orbit _ _).mono (h_loc_689 ▸ hYW)))
  have h_le_6682 : 1 ≤ a := by
    have := ((hN1 _ _ _ h_loc_7548).2.2.2.2 _ hO).2 W h_loc_15165 (ssubset_of_subset_of_ne h_subset_44 h_ne_79)
    omega
  refine ⟨W, h_loc_15165, hpW, hWV, h_le_6682, fun x hx => ?_⟩
  obtain ⟨h_loc_11777, -, -⟩ := (h_loc_3925 g M 𝒯 h_lt_972).2.2 x hx.1
  obtain ⟨-, h_arg_12722, -⟩ := (h_loc_3925 g M 𝒯 h_lt_972).2.2 (τ 0) hps
  have h1 := hmono _ _ (h_loc_11777.2 ⟨h_loc_4158, h_subset_129 hx⟩)
  have h2 : SiegelGeometry.F.dim (SiegelGeometry.exi_130 g) (SiegelGeometry.F.exists_valuation_comparison_family (SiegelGeometry.number_field_evaluation_estimate M)) (SiegelGeometry.witt_lift_neighborhood M (τ 0)) = SiegelGeometry.sd (τ 0) := h_arg_12722
  have h3 : SiegelGeometry.F.dim (SiegelGeometry.exi_130 g) (SiegelGeometry.F.exists_valuation_comparison_family (SiegelGeometry.number_field_evaluation_estimate M)) (SiegelGeometry.mem_of_iterate_smul_relation (SiegelGeometry.trace_span_of_paired_scalars g M) (SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses h_arg_9682 (τ 0))) =
      SiegelGeometry.dyadic_quadratic_valuation_bound h_arg_9682 (τ 0) := h_arg_13913
  omega
