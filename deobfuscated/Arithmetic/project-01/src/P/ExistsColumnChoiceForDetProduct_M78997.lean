import P.BoundedLatticePairsOfMem_M20449
import P.IntegralFamilyOverFractionField_M56022

set_option autoImplicit false

open Filter Topology Set

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace singleton_height_bound_iff
variable {n a : ℕ} {Z : CompactChartedSpace n} {Γ : Z.M → ℂ}

theorem nz (hP : polynomial_continuity_condition_5) (h : chart_polynomial_condition_1 a Z Γ) {c : AnalyticLocalSection n Z.M} (hc : differentiable_chart_transitions c) {x : Z.M} (hx : x ∈ c.source) :
    (exists_section_derivative_matrix (toP c (c x))).det ≠ 0 := fun h0 =>
  ((hP n a Z Γ h).1 c x hc hx).2.1 (by rw [local_section_value_2, h0, zero_pow h.1.ne', zero_mul])

theorem exists_column_choice_for_det_product (hP : polynomial_continuity_condition_5) (h : chart_polynomial_condition_1 a Z Γ) {c : AnalyticLocalSection n Z.M} (hc : differentiable_chart_transitions c) {x : Z.M} (hx : x ∈ c.source) {ζ : ℂ}
    (hζ : ζ ^ a = Γ x) : ∃ (V : Set Z.M) (s : Z.M → ℂ), IsOpen V ∧ x ∈ V ∧ s x = ζ ∧ (∀ x', s x' ^ a = Γ x') ∧
      (∀ x' ∈ V, ContinuousAt (fun x'' => (exists_section_derivative_matrix (toP (chartAt (E n) x') (chartAt (E n) x' x''))).det * s x'') x') ∧
      analytic_at_point (local_section_value_1 s c) (c x) := by
  classical
  have L := (hP n a Z Γ h).1
  obtain ⟨r, tendsto_inv_pow_at_top_zero, exists_residue_hom, exists_finite_level_representatives⟩ := (L c x hc hx).2.2.2 ((exists_section_derivative_matrix (toP c (c x))).det * ζ)
    (by rw [mul_pow, hζ, local_section_value_2, c.left_inv hx])
  have rh' : ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ r z := exists_residue_hom
  have hsrc : ∀ᶠ x' in 𝓝 x, x' ∈ c.source := c.open_source.mem_nhds hx
  have exi_115 : ∀ᶠ x' in 𝓝 x, x' ∈ c.source ∧ DifferentiableAt ℂ r (c x') ∧ r (c x') ^ a = local_section_value_2 a Γ c (c x') :=
    hsrc.and ((c.continuousAt hx).eventually (rh'.and exists_finite_level_representatives))
  obtain ⟨V, hV, hVo, hVx⟩ := eventually_nhds_iff.1 exi_115
  choose ρ hρ using fun x' => IsAlgClosed.exists_pow_nat_eq (Γ x') h.1
  obtain ⟨s, hs1, det_eq_weight_two_minor⟩ : ∃ s : Z.M → ℂ, (∀ x' ∈ V, s x' = r (c x') / (exists_section_derivative_matrix (toP c (c x'))).det) ∧
      ∀ x', x' ∉ V → s x' = ρ x' :=
    ⟨fun x' => if x' ∈ V then r (c x') / (exists_section_derivative_matrix (toP c (c x'))).det else ρ x', fun x' h' => if_pos h',
      fun x' h' => if_neg h'⟩
  have hs : ∀ x' ∈ V, (exists_section_derivative_matrix (toP c (c x'))).det * s x' = r (c x') := fun x' h' => by
    rw [hs1 x' h', mul_comm]; exact div_mul_cancel₀ _ (nz hP h hc (hV x' h').1)
  refine ⟨V, s, hVo, hVx, mul_left_cancel₀ (nz hP h hc hx) ((hs x hVx).trans tendsto_inv_pow_at_top_zero), fun x' => ?_, fun x' h' => ?_, ?_⟩
  · by_cases h' : x' ∈ V
    · refine mul_left_cancel₀ (pow_ne_zero a (nz hP h hc (hV x' h').1)) ?_
      rw [← mul_pow, hs x' h', (hV x' h').2.2, local_section_value_2, c.left_inv (hV x' h').1]
    · rw [det_eq_weight_two_minor x' h', hρ]
  · obtain ⟨c', hc', hx', e⟩ : ∃ c' : AnalyticLocalSection n Z.M, differentiable_chart_transitions c' ∧ x' ∈ c'.source ∧ chartAt (E n) x' = c' :=
      ⟨_, Z.integral_of_derivation_valuation_bounds x', mem_chart_source _ x', rfl⟩
    rw [e]
    have h0 : ∀ᶠ z in 𝓝 (c' x'), DifferentiableAt ℂ (fun y => (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c' c y)).det) z :=
      ((L c' x' hc' hx').2.2.1 c hc (hV x' h').1).2
    have h1 : ContinuousAt (fun x'' => r (c x'')) x' :=
      ContinuousAt.comp (g := r) (hV x' h').2.1.continuousAt (c.continuousAt (hV x' h').1)
    have h2 : ContinuousAt (fun x'' => (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c' c (c' x''))).det) x' :=
      ContinuousAt.comp (g := fun y => (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c' c y)).det) h0.self_of_nhds.continuousAt (c'.continuousAt hx')
    have h3 : ContinuousAt (fun x'' => r (c x'') * (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c' c (c' x''))).det) x' := h1.mul h2
    refine h3.congr ?_
    filter_upwards [hVo.mem_nhds h', c'.open_source.mem_nhds hx'] with x'' h4 h5
    rw [((L c' x'' hc' h5).2.2.1 c hc (hV x'' h4).1).1, ← hs x'' h4]; ring
  · have h1 : ∀ᶠ z in 𝓝 (c x), local_section_value_1 s c z = r z := by
      have h0 : V ∈ 𝓝 (c.symm (c x)) := by rw [c.left_inv hx]; exact hVo.mem_nhds hVx
      have h2 : ∀ᶠ z in 𝓝 (c x), c.symm z ∈ V := (c.continuousAt_symm (c.map_source hx)).preimage_mem_nhds h0
      filter_upwards [h2, c.open_target.mem_nhds (c.map_source hx)] with z h3 h4
      have h5 := hs _ h3
      rw [c.right_inv h4] at h5
      exact h5
    show ∀ᶠ z in 𝓝 (c x), DifferentiableAt ℂ (local_section_value_1 s c) z
    filter_upwards [rh', h1.eventually_nhds] with z h2 h3
    exact h2.congr_of_eventuallyEq h3

theorem equivariant_addition_criterion {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (E n) Y] (π : Y → Z.M)
    (Ω : Y → ℂ) (e : Y → OpenPartialHomeomorph Y Z.M) (e1 : ∀ y, ⇑(e y) = π) (e2 : ∀ y, y ∈ (e y).source)
    (spe_100 : ∀ y x, π ((e y).symm x) = x)
    (finite_prime_condition_of_max_valuation_diff : ∀ y, analytic_at_point (local_section_value_1 (Ω ∘ (e y).symm) (chartAt (E n) (π y))) (chartAt (E n) (π y) (π y)))
    (hch : ∀ y : Y, chartAt (E n) y = (e y).trans (chartAt (E n) (π y))) (h : chart_polynomial_condition_1 a Z Γ)
    (ten_101 : ∀ y, Ω y ^ a = Γ (π y)) (hbij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ) :
    ∃ (Y : CompactChartedSpace n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), Isc_100 a Z Γ Y π Ω := by
  have hap : ∀ y (c : AnalyticLocalSection n Z.M) y', (e y).trans c y' = c (π y') := fun y c y' => by
    show c (e y y') = c (π y')
    rw [e1]
  have hsrc : ∀ y (c : AnalyticLocalSection n Z.M) y', y' ∈ ((e y).trans c).source ↔ y' ∈ (e y).source ∧ π y' ∈ c.source :=
    fun y c y' => by rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
  have hsy : ∀ y (c : AnalyticLocalSection n Z.M) z, π (((e y).trans c).symm z) = c.symm z := fun y c z => spe_100 y (c.symm z)
  have hcomp : ∀ y y' (c c' : AnalyticLocalSection n Z.M), ⇑((e y').trans c') ∘ ⇑((e y).trans c).symm = ⇑c' ∘ ⇑c.symm :=
    fun y y' c c' => funext fun z => by rw [Function.comp_apply, hap, hsy, Function.comp_apply]
  have h_loc_23621 : ∀ y (c : AnalyticLocalSection n Z.M) z, toP ((e y).trans c : AnalyticLocalSection n Y) z = toP c z := fun y c z => by
    unfold toP trdeg_of_independent_coordinate_polynomials
    rw [hch, hcomp, hsy]
  have h_loc_23680 : ∀ y (c : AnalyticLocalSection n Z.M), differentiable_chart_transitions c → differentiable_chart_transitions ((e y).trans c : AnalyticLocalSection n Y) := fun y c hc frame_residual y' hy' => by
    rw [hch] at hy' ⊢
    rw [hcomp, hcomp, hap, hap]
    exact hc (π frame_residual) (π y') ⟨((hsrc _ _ _).1 hy'.1).2, ((hsrc _ _ _).1 hy'.2).2⟩
  have integral_of_derivation_valuation_bounds : ∀ y : Y, differentiable_chart_transitions (chartAt (E n) y) := fun y => by rw [hch]; exact h_loc_23680 y _ (Z.integral_of_derivation_valuation_bounds (π y))
  have wedge_derivative_formula : ∀ y : Y, ∃ (c : AnalyticLocalSection n Y) (θ : E n → Fin n → ℂ), differentiable_chart_transitions c ∧ y ∈ c.source ∧
      local_matrix_coordinate_condition (local_section_transform_3 (fun y => Z.g (π y)) c) θ (c y) := fun y => by
    obtain ⟨c, θ, h1, h2, h3⟩ := Z.wedge_derivative_formula (π y)
    refine ⟨(e y).trans c, θ, h_loc_23680 y c h1, (hsrc _ _ _).2 ⟨e2 y, h2⟩, ?_⟩
    have h4 : local_section_transform_3 (fun y => Z.g (π y)) ((e y).trans c : AnalyticLocalSection n Y) = local_section_transform_3 Z.g c := funext fun z => by
      unfold local_section_transform_3
      rw [h_loc_23621]
      exact congrArg (fun x => pull (toP c z) (Z.g x)) (hsy y c z)
    rw [h4, hap]; exact h3
  have top : NonvanishingThetaIndex (n := n) Ω := fun y => by
    refine ⟨(e y).trans (chartAt (E n) (π y)), h_loc_23680 y _ (Z.integral_of_derivation_valuation_bounds (π y)), (hsrc _ _ _).2 ⟨e2 y, mem_chart_source _ _⟩, ?_⟩
    have h4 : local_section_value_1 Ω ((e y).trans (chartAt (E n) (π y)) : AnalyticLocalSection n Y) =
        local_section_value_1 (Ω ∘ (e y).symm) (chartAt (E n) (π y)) := funext fun z => by
      unfold local_section_value_1
      rw [h_loc_23621]
      rfl
    rw [h4, hap]; exact finite_prime_condition_of_max_valuation_diff y
  have up : ∀ y y' : Y, y' ∈ (chartAt (E n) y).source →
      π y' ∈ (chartAt (E n) (π y)).source ∧ chartAt (E n) y y' = chartAt (E n) (π y) (π y') := fun y y' hy' => by
    rw [hch] at hy' ⊢
    exact ⟨((hsrc _ _ _).1 hy').2, hap _ _ _⟩
  exact ⟨{ M := Y, integral_of_derivation_valuation_bounds := integral_of_derivation_valuation_bounds, g := fun y => Z.g (π y), pos := fun y => Z.pos _, wedge_derivative_formula := wedge_derivative_formula }, π, Ω,
    ⟨h, up, fun _ => rfl, top, ten_101, hbij⟩⟩

end singleton_height_bound_iff

theorem growth_bound_of_differential : DifferentialHypotheses → polynomial_continuity_condition_5 → binary_growth_bound_condition := by
  intro _ hP n a Z Γ h
  obtain ⟨Y, t, π, Ω, h2, hc, ten_101, hbij, he⟩ := singleton_height_bound_iff.integral_family_over_fraction_field h.1 Γ (fun x => (h.2 x).1)
    (fun x x' => (exists_section_derivative_matrix (toP (chartAt (E n) x) (chartAt (E n) x x'))).det)
    (fun x => Eventually.mono (chart_source_mem_nhds (E n) x) fun x' hx' => singleton_height_bound_iff.nz hP h (Z.integral_of_derivation_valuation_bounds x) hx')
    (fun x s => analytic_at_point (local_section_value_1 s (chartAt (E n) x)) (chartAt (E n) x x))
    (fun x ζ hζ => singleton_height_bound_iff.exists_column_choice_for_det_product hP h (Z.integral_of_derivation_valuation_bounds x) (mem_chart_source _ x) hζ)
  choose e e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff using he
  letI ch : ChartedSpace (E n) Y :=
    { atlas := range fun y => (e y).trans (chartAt (E n) (π y))
      chartAt := fun y => (e y).trans (chartAt (E n) (π y))
      mem_chart_source := fun y => by
        rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
        exact ⟨e2 y, mem_chart_source _ _⟩
      chart_mem_atlas := fun y => mem_range_self y }
  exact singleton_height_bound_iff.equivariant_addition_criterion π Ω e e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff (fun _ => rfl) h ten_101 hbij

end ProjectiveVarieties_1.centralizes_rational_vector
