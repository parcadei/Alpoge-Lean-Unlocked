import P.Algebraic_M91589

open Set Topology Filter Metric

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1)

private lemma evaluation_chart_mono {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → Space_1 n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {O : Set (Space_1 n)} {σ : Space_1 n → X}
    (hs : BoundaryClosedFlags.evaluation_chart_condition ⟨Ω, p, Δ⟩ O σ) : BoundaryClosedFlags.evaluation_chart_condition ⟨Ω', p, Δ⟩ O σ :=
  ⟨hs.1, hs.2.1, fun ζ hζ => ⟨h (hs.2.2 ζ hζ).1, (hs.2.2 ζ hζ).2⟩⟩

private lemma differentiable_on_chart {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → Space_1 n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {f : X → ℂ} (hf : BoundaryClosedFlags.is_differentiable_function ⟨Ω', p, Δ⟩ f) :
    BoundaryClosedFlags.is_differentiable_function ⟨Ω, p, Δ⟩ f := by
  obtain ⟨integral_of_derivation_valuation_bounds, a, C, hC⟩ := hf
  exact ⟨fun O σ hs => integral_of_derivation_valuation_bounds O σ (evaluation_chart_mono h hs), a, C, fun x hx => hC x (h hx)⟩

private lemma is_open_connected_component_1 (analytic_family_specialization_1 : extend_family_off_zero_locus) {X : Type} [TopologicalSpace X] {n : ℕ}
    (p : X → Space_1 n) (Δ : MvPolynomial (Fin n) ℂ) (hU : BoundaryClosedFlags.radial_contraction_condition ⟨univ, p, Δ⟩) (x : X) :
    IsOpen (connectedComponent x) := by
  have hL := analytic_family_specialization_1 n X ⟨univ, p, Δ⟩ hU
  have hp : Continuous p := continuousOn_univ.mp hL.1
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [connectedComponent_eq hy]
  have hΔ : MvPolynomial.eval (p y) Δ ≠ 0 := hU.2.1 y (mem_univ y)
  have hopen : IsOpen {ζ : Space_1 n | MvPolynomial.eval ζ Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (p y) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hL.2.2.1 (ball (p y) r) isOpen_ball (convex_ball _ _) hball
  obtain ⟨i, -, hi⟩ := (hbij (p y) (mem_ball_self hr)).surjOn ⟨mem_univ y, rfl⟩
  have hconn : IsPreconnected (σ i '' ball (p y) r) :=
    (convex_ball _ r).isPreconnected.image _ (hσ i).2.1
  have hsub : σ i '' ball (p y) r ⊆ connectedComponent y :=
    hconn.subset_connectedComponent ⟨p y, mem_ball_self hr, hi⟩
  have h_loc_19040 := hL.2.2.2.1 (ball (p y) r) (σ i) (hσ i) (p y) (mem_ball_self hr)
  simp only [hi, nhdsWithin_univ] at h_loc_19040
  filter_upwards [h_loc_19040, hp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with z hz hzb
  exact hsub ⟨p z, hzb, hz⟩

theorem auxiliary_condition_holds_5 : auxiliary_condition_3 := by
  intro exists_bihomogeneous_coordinates valuation_extension_condition_holds_3 h_arg_3159 h_arg_6295 cartier_annihilates_derivative norm_compare_local_sections_le h_arg_208 k K ι _ _ _ _ _ n ξ D u hM hξ hD
  obtain ⟨t, Δ, Z, int_109, hu⟩ := valuation_extension_condition_holds_3 k K ι n ξ u hM hξ
  obtain ⟨-, -, hΔ, com_102, -⟩ := h_arg_3159 k K n ξ t Δ Z int_109
  obtain ⟨h_loc_16687, ⟨x⟩, orbit_height⟩ := h_arg_6295 k K n ξ t Δ Z int_109
  have has_deriv_at_radial_eval := cartier_annihilates_derivative k K n ξ t Δ Z int_109 D hD
  have noe_100 := norm_compare_local_sections_le k K n ξ t Δ Z int_109
  have h_loc_6657 := h_arg_208 k K n ξ t Δ Z int_109
  have hL := exists_bihomogeneous_coordinates.analytic_family_specialization_1 n _ _ h_loc_16687
  have hclosed := isClosed_connectedComponent (x := x)
  have hopen := is_open_connected_component_1 exists_bihomogeneous_coordinates.analytic_family_specialization_1 _ _ h_loc_16687 x
  have hsub : connectedComponentIn univ x ⊆ univ := subset_univ _
  refine ⟨localized_coordinate_algebra ξ t Δ, localized_boundary_flags ξ t Δ (connectedComponentIn univ x), ⟨?_, hL.2.2.2.2.2.2.2 x (mem_univ x), ?_,
    rfl, fun s hs => differentiable_on_chart hsub (orbit_height s hs), fun s hs j => ⟨(has_deriv_at_radial_eval s hs j).1, fun O τ hτ =>
      (has_deriv_at_radial_eval s hs j).2 O τ (evaluation_chart_mono hsub hτ)⟩, noe_100, h_loc_6657 _ ?_⟩, fun i => ?_⟩
  · exact Subalgebra.fg_def.mpr ⟨_, ((finite_range ξ).insert _).insert _, rfl⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · obtain ⟨S, hS⟩ := hu i
    have hinv : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ localized_coordinate_algebra ξ t Δ :=
      Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
    have hmem := mul_mem hinv (com_102 S).1
    rwa [hS, inv_mul_cancel_left₀ hΔ] at hmem

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
