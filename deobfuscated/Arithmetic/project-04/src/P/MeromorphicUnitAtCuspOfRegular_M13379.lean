import P.ModelLiftingPrinciples_M40020

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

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

theorem polynomial_differentiation_principle : coefficient_test_condition := by
  intro exists_bihomogeneous_coordinates pull frame exists_etale_factorization_1 tangent_finrank_eq_trdeg_of_adjoin_eq_top has_100 d A n X _ U y L c hU h_loc_16461 hL hc h_exists_106
  have hinj : ∀ x, Function.Injective (y x) := fun x => (h_loc_16461.2.1 x).1
  obtain ⟨Z, _, _, π, ι, hP⟩ := (pull (d + 2) X y h_loc_16461.1 hinj).2 A
  have hπ : IsInvariantCoveringOn A.G π U.Ω := invariant_covering_on_of_univ hP.1
  obtain ⟨f, hf, z₀, hz₀, hfz₀⟩ := exists_etale_factorization_1 (n + 1) (d + 2) A X Z U y π ι L c hU h_loc_16461.1 hinj hP hL hc h_exists_106
  obtain ⟨O, hOo, h_ne_79, hO⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top (n + 1) X Z A.G U π f hU hπ hf.1 ⟨z₀, hz₀, hfz₀⟩
  have h_loc_17868 := exists_bihomogeneous_coordinates.line n
  refine ((h_loc_17868.2.2.1 O hOo h_ne_79).and_eventually (h_loc_17868.2.2.2.2.2 X U hU.1)).mono ?_
  rintro l ⟨⟨s, hs⟩, commuting_matrix_polynomial_relation, -, -, orbit_height, -, h_loc_3113, -, -⟩
  have hsum : boundary_flag_estimate (U.exists_branched_fibers_and_pullback l) π f L := by
    refine ⟨invariant_cover_radial_lift frame U π l hU.1 hπ hf.1, ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨C, fun x hx => hC x hx.1⟩
  refine has_100 d A X Z (U.exists_branched_fibers_and_pullback l) y π ι f L commuting_matrix_polynomial_relation ⟨h_loc_16461.1, h_loc_16461.2.1, fun i => orbit_height _ (h_loc_16461.2.2 i)⟩ hP
    (h_loc_3113 L (meromorphic_unit_at_cusp_of_regular hL)) hsum ⟨s, ?_, fun x hx => (hO _ hs).2 x (mem_zero_locus_affine_line hx)⟩
  show MvPolynomial.eval (field_range_le_of_ratios_generate s) (U.exists_branched_fibers_and_pullback l).Δ ≠ 0
  rw [eval_delta_affine_line]
  exact (hO _ hs).1

end w_arith.PolynomialLinearAlgebra_1.Order
