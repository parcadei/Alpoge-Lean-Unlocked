import P.DifferentiablePointGermMul_M79214
import P.OpenSectionFamily_M03102

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasurableCharts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

theorem boundary_projection_continuous_on (hU : U.radial_contraction_condition) : ContinuousOn U.p U.Ω := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  exact fun x => hU.2.2.1.continuousAt (hU.2.1 x x.2)

private theorem transcendence_basis_comparison (hU : U.radial_contraction_condition) {x : X} (hx : x ∈ U.Ω) :
    ∃ τ : Space_1 n → X, ∀ᶠ y in 𝓝[U.Ω] x, τ (U.p y) = y := by
  obtain ⟨O, τ, hO, hτ, e⟩ := exists_open_sections_through_fiber hU.2.2.1 (hU.2.1 x hx)
  have h := hτ.eventually_section_comp_proj ⟨⟨x, hx⟩, rfl⟩ hO
  rw [e] at h
  refine ⟨fun ζ => τ ⟨⟨x, hx⟩, rfl⟩ ζ, ?_⟩
  rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  exact h.mono fun y hy => congrArg Subtype.val hy.2

theorem eventually_chart_left_inverse (hU : U.radial_contraction_condition) {O : Set (Space_1 n)} {σ : Space_1 n → X} (h : U.evaluation_chart_condition O σ)
    {ξ : Space_1 n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x := by
  obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
  obtain ⟨τ, hτ⟩ := transcendence_basis_comparison hU hx
  have h1 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
    simpa only [ContinuousWithinAt, hp] using boundary_projection_continuous_on hU _ hx
  have h2 := (eventually_mem_and_tendsto_chart h hξ).comp h1
  filter_upwards [hτ, h2.eventually hτ, h1.eventually (h.1.mem_nhds hξ)] with x e e' hO
  rw [Function.comp_apply, (h.2.2 _ hO).2] at e'
  exact e'.symm.trans e

theorem exists_ball_evaluation_charts (hU : U.radial_contraction_condition) {ξ : Space_1 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : U.exists_nearby_value_with_bounded_finset ξ → Space_1 n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.evaluation_chart_condition (ball ξ r) (σ i) ∧ σ i ξ = i) ∧
        ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.exists_nearby_value_with_bounded_finset ζ) := by
  obtain ⟨O, τ, h_mem_1303, hτ, e⟩ := exists_open_sections_through_fiber hU.2.2.1 hξ
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hτ.isOpen.inter (is_open_polynomial_nonvanishing U.Δ)) ξ ⟨h_mem_1303, hξ⟩
  let j : U.exists_nearby_value_with_bounded_finset ξ → U.Ω.domRestrict U.p ⁻¹' {ξ} := fun x => ⟨⟨x, x.2.1⟩, x.2.2⟩
  have hs : ∀ i, U.evaluation_chart_condition (ball ξ r) fun ζ => τ (j i) ζ := fun i =>
    ⟨isOpen_ball, continuous_subtype_val.comp_continuousOn ((hτ.continuousOn _).mono fun _ hζ => (hb hζ).1),
      fun ζ hζ => ⟨(τ (j i) ζ).2, hτ.section_apply_eq _ (hb hζ).1⟩⟩
  refine ⟨r, hr, fun i ζ => τ (j i) ζ, fun ζ hζ => (hb hζ).2, fun i => ⟨hs i, congrArg Subtype.val (e (j i))⟩,
    fun ζ hζ => ⟨fun i _ => (hs i).2.2 ζ hζ, fun i _ i' _ hi => ?_, fun x hx => ?_⟩⟩
  · have := (hτ.bijOn ζ (hb hζ).1).injOn (mem_univ (j i)) (mem_univ (j i')) (Subtype.ext hi)
    exact Subtype.ext (congrArg (fun y => y.1.1) this)
  · obtain ⟨i, -, hi⟩ := (hτ.bijOn ζ (hb hζ).1).surjOn (show (⟨x, hx.1⟩ : U.Ω) ∈ _ from hx.2)
    exact ⟨⟨i.1.1, i.1.2, i.2⟩, mem_univ _, congrArg Subtype.val hi⟩

theorem differentiable_germ_iff_exists_chart (hU : U.radial_contraction_condition) (f : X → ℂ) : U.DifferentiablePointGerm f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.evaluation_chart_condition O σ ∧ U.p x ∈ O ∧
    σ (U.p x) = x ∧ DifferentiableOn ℂ (f ∘ σ) O := by
  constructor
  · intro hf x hx
    obtain ⟨r, hr, σ, -, hσ, -⟩ := exists_ball_evaluation_charts hU (hU.2.1 x hx)
    obtain ⟨hs, e⟩ := hσ ⟨x, hx, rfl⟩
    exact ⟨_, _, hs, mem_ball_self hr, e, hf _ _ hs⟩
  · intro H O σ h ξ hξ
    obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
    obtain ⟨O', σ', h', h_loc_12522, e, hd⟩ := H _ hx
    rw [hp] at h_loc_12522 e
    have h1 := eventually_chart_left_inverse hU h' h_loc_12522
    rw [e] at h1
    refine ((hd.differentiableAt (h'.1.mem_nhds h_loc_12522)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(eventually_mem_and_tendsto_chart h hξ).eventually h1, h.1.mem_nhds hξ] with ζ hζ hO
    rw [(h.2.2 ζ hO).2] at hζ
    simp only [Function.comp_apply, hζ]

theorem continuous_on_of_differentiable_germ_1 (hU : U.radial_contraction_condition) {f : X → ℂ} (hf : U.DifferentiablePointGerm f) : ContinuousOn f U.Ω := by
  intro x hx
  obtain ⟨O, σ, h, hO, e, hd⟩ := (differentiable_germ_iff_exists_chart hU f).1 hf x hx
  have h1 := eventually_chart_left_inverse hU h hO
  rw [e] at h1
  have h2 := (hd.continuousOn.continuousAt (h.1.mem_nhds hO)).comp_continuousWithinAt (boundary_projection_continuous_on hU x hx)
  refine h2.congr_of_eventuallyEq (h1.mono fun y hy => ?_) ?_
  · simp only [Function.comp_apply, hy]
  · simp only [Function.comp_apply, e]

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasurableCharts
