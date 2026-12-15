import P.ModelLiftingPrinciples_M51216

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open _root_.w_arith.PolynomialLinearAlgebra_1.Order

private theorem invariant_covering_on_of_univ {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω : Set X} (h : IsInvariantCoveringOn G π univ) : IsInvariantCoveringOn G π Ω where
  covering := fun x _ => h.covering x (mem_univ x)
  cont := h.cont
  inv := h.inv
  surj := fun x _ => h.surj x (mem_univ x)
  trans := fun z z' _ hz' => h.trans z z' (mem_univ _) hz'

private theorem meromorphic_unit_at_cusp_of_regular {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {φ : X → ℝ}
    (h : U.regular_real_function φ) : U.IsMeromorphicUnitAtCusp φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem eval_delta_affine_line {X : Type} {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (L : Space_1 (n + 1) × Space_1 (n + 1))
    (s : ℂ) : MvPolynomial.eval (field_range_le_of_ratios_generate s) (U.exists_branched_fibers_and_pullback L).Δ = MvPolynomial.eval (L.1 + s • L.2) U.Δ := by
  simp only [BoundaryClosedFlags.exists_branched_fibers_and_pullback, MvPolynomial.aeval_eq_bind₁]
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 1
  show _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _
  congr 1
  funext i
  simp [field_range_le_of_ratios_generate, mul_comm]

private theorem mem_zero_locus_affine_line {X : Type} {n : ℕ} {U : BoundaryClosedFlags X (n + 1)}
    {L : Space_1 (n + 1) × Space_1 (n + 1)} {s : ℂ} {x : X} (hx : x ∈ (U.exists_branched_fibers_and_pullback L).exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate s)) :
    x ∈ U.exists_nearby_value_with_bounded_finset (L.1 + s • L.2) := by
  obtain ⟨⟨h_mem_1366, hxL⟩, hxs⟩ := hx
  have hs : U.p x (Fin.last n) = s := congrFun hxs 0
  refine ⟨h_mem_1366, ?_⟩
  show U.p x = L.1 + s • L.2
  rw [← hs]
  exact hxL

private theorem invariant_cover_radial_lift {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
    (frame : chart_lifts_locally_equal_up_to_action) {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (π : Z → X) (L : Space_1 (n + 1) × Space_1 (n + 1))
    (hU : U.radial_contraction_condition) (hπ : IsInvariantCoveringOn G π U.Ω) {f : Z → ℂ} (hf : (U.pull π).DifferentiablePointGerm f) :
    ((U.exists_branched_fibers_and_pullback L).pull π).DifferentiablePointGerm f := by
  have hfr := frame (n + 1) X Z G U π hU hπ
  intro O' σ hσ ξ hξ
  obtain ⟨h_loc_12522, h_cont_80, h_loc_19032⟩ := hσ
  obtain ⟨⟨h_mem_2487, h_loc_17868⟩, hp⟩ := h_loc_19032 ξ hξ
  obtain ⟨O, τ, hτ, hO, h_loc_11307⟩ := hfr.2.2.1 (σ ξ) h_mem_2487
  have hloc := (hfr.2.1 O τ hτ).2.2 _ hO
  rw [h_loc_11307] at hloc
  have h_ne_zero_246 : U.p (π (σ ξ)) (Fin.last n) = ξ 0 := congrFun hp 0
  have hA : L.1 + ξ 0 • L.2 = U.p (π (σ ξ)) := by rw [← h_ne_zero_246]; exact h_loc_17868.symm
  have valuation_test_element : Differentiable ℂ fun ζ : Space_1 1 => L.1 + ζ 0 • L.2 := by fun_prop
  have ht : Tendsto σ (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (σ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h_cont_80.continuousAt (h_loc_12522.mem_nhds hξ),
      Filter.mem_of_superset (h_loc_12522.mem_nhds hξ) fun ζ hζ => (h_loc_19032 ζ hζ).1.1⟩
  have heq : (f ∘ σ) =ᶠ[𝓝 ξ] (f ∘ τ) ∘ fun ζ : Space_1 1 => L.1 + ζ 0 • L.2 := by
    filter_upwards [ht.eventually hloc, h_loc_12522.mem_nhds hξ] with ζ h1 h2
    obtain ⟨⟨-, h_arg_9305⟩, h_arg_9166⟩ := h_loc_19032 ζ h2
    have prime_measure_eq_1 : U.p (π (σ ζ)) (Fin.last n) = ζ 0 := congrFun h_arg_9166 0
    have h_loc_17578 : L.1 + ζ 0 • L.2 = U.p (π (σ ζ)) := by rw [← prime_measure_eq_1]; exact h_arg_9305.symm
    simp only [Function.comp_apply, h_loc_17578]
    exact congrArg f h1.symm
  have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ fun ζ : Space_1 1 => L.1 + ζ 0 • L.2) ξ :=
    ((hf O τ hτ).differentiableAt (hτ.1.mem_nhds (hA ▸ hO))).comp ξ (valuation_test_element ξ)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private theorem translated_frame_quotient_lift {X : Type} [TopologicalSpace X] (A : Tow_100 X) (i : ℕ) (σ : ℂ → A.IterateUpperBound i) (m : ℝ)
    (h : A.MonotoneSubadditiveFunctional (A.proj i ∘ σ) (A.meromorphic_growth_condition_2 m)) :
    has_equivariant_lift (A.N i) (Quotient.mk'' : A.Z → A.IterateUpperBound i) σ (TranslatedFrame A.c m) := by
  filter_upwards [h] with r hr γ hγ h_loc_14052 g hg
  obtain ⟨l, hl, b, hb⟩ := hr γ hγ (fun θ hθ => by
    show A.proj i (Quotient.mk'' (γ θ)) = A.proj i (σ (circleMap 0 r θ))
    rw [h_loc_14052 θ hθ]) (g : A.G) hg
  refine ⟨l, hl, b, fun t => ?_⟩
  show A.c t (((g ^ l : A.N i) : A.G) • b) = _
  rw [Subgroup.coe_pow]
  exact hb t

theorem differentiability_continuity_property_1 : boundedness_condition_4 := by
  intro exists_bihomogeneous_coordinates frame tangent_finrank_eq_trdeg_of_adjoin_eq_top levels differential_family_estimate_2 has_100 exists_etale_factorization_1 n X _ U A ψ hU hψ h_loc_21134 i k V L c hV hmaps orbit_height hL hc h_exists_106
  have : Nonempty A.T := ⟨A.t₀⟩
  have h_loc_9611 := levels X A i
  have hcont : Continuous (A.proj i) := h_loc_9611.2.2.1.continuous
  have hP : IsInvariantCoveringOn (A.N i) (Quotient.mk'' : A.Z → A.IterateUpperBound i) univ := h_loc_9611.2.2.2.1
  have hπ : IsInvariantCoveringOn (A.N i) (Quotient.mk'' : A.Z → A.IterateUpperBound i) V.Ω := invariant_covering_on_of_univ hP
  have h_loc_13166 : V.IsMeromorphicUnitAtCusp (ψ ∘ A.proj i) :=
    ((differential_family_estimate_2 n X U hU).2 (k + 1) (A.IterateUpperBound i) V (A.proj i) hV.1 hcont.continuousOn hmaps orbit_height).2.2.2 ψ hψ
  obtain ⟨f, hf, z₀, hz₀, hfz₀⟩ := exists_etale_factorization_1 X A i (k + 1) V L c hV hL hc h_exists_106
  obtain ⟨O, hOo, h_ne_79, hO⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top (k + 1) (A.IterateUpperBound i) A.Z (A.N i) V Quotient.mk'' f hV hπ hf.1 ⟨z₀, hz₀, hfz₀⟩
  have h_loc_17868 := exists_bihomogeneous_coordinates.line k
  refine ((h_loc_17868.2.2.1 O hOo h_ne_79).and_eventually (h_loc_17868.2.2.2.2.2 (A.IterateUpperBound i) V hV.1)).mono ?_
  rintro l ⟨⟨s, hs⟩, commuting_matrix_polynomial_relation, -, -, h_arg_13079, -, h_loc_3113, -, -⟩
  have hsum : boundary_flag_estimate (V.exists_branched_fibers_and_pullback l) Quotient.mk'' f L := by
    refine ⟨invariant_cover_radial_lift frame V Quotient.mk'' l hV.1 hπ hf.1, ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨C, fun x hx => hC x hx.1⟩
  have h_loc_1728 : ∀ σ, (V.exists_branched_fibers_and_pullback l).matrix_orbit_condition σ → U.matrix_orbit_condition (A.proj i ∘ σ) :=
    ((differential_family_estimate_2 n X U hU).2 1 (A.IterateUpperBound i) (V.exists_branched_fibers_and_pullback l) (A.proj i) commuting_matrix_polynomial_relation hcont.continuousOn
      (fun x hx => hmaps hx.1) fun j => h_arg_13079 _ (orbit_height j)).1
  refine has_100 (A.IterateUpperBound i) A.Z (A.N i) A.T (V.exists_branched_fibers_and_pullback l) Quotient.mk'' A.c f (ψ ∘ A.proj i) L commuting_matrix_polynomial_relation
    (invariant_covering_on_of_univ hP) A.norm_data (fun g s t => A.map_int_smul g s t) (h_loc_3113 _ h_loc_13166) (h_loc_3113 L (meromorphic_unit_at_cusp_of_regular hL))
    hsum ⟨s, ?_, fun x hx => (hO _ hs).2 x (mem_zero_locus_affine_line hx)⟩
    fun σ a hσ ha => translated_frame_quotient_lift A i σ (-a) (h_loc_21134 (A.proj i ∘ σ) a (h_loc_1728 σ hσ) ha)
  show MvPolynomial.eval (field_range_le_of_ratios_generate s) (V.exists_branched_fibers_and_pullback l).Δ ≠ 0
  rw [eval_delta_affine_line]
  exact (hO _ hs).1

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
