import P.TranscendenceBasisComparison_M67718

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasurableCharts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

private theorem eventually_chart_inverse (hU : U.radial_contraction_condition) {O : Set (Space_1 n)} {σ : Space_1 n → X}
    (h : U.evaluation_chart_condition O σ) {ξ : Space_1 n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), U.p x ∈ O ∧ σ (U.p x) = x := by
  refine Eventually.and ?_ (eventually_chart_left_inverse hU h hξ)
  exact (boundary_projection_continuous_on hU _ (h.2.2 ξ hξ).1).eventually (h.1.mem_nhds ((h.2.2 ξ hξ).2.symm ▸ hξ))

private theorem exists_nonzero_chart_value_of_closure (hU : U.radial_contraction_condition) {O : Set (Space_1 n)} {σ : Space_1 n → X}
    (h : U.evaluation_chart_condition O σ) {ξ : Space_1 n} (hξ : ξ ∈ O) {f : X → ℂ} (hx : σ ξ ∈ closure {x ∈ U.Ω | f x ≠ 0}) :
    ∃ ζ ∈ O, (f ∘ σ) ζ ≠ 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨y, hy, hy'⟩ := (((eventually_chart_inverse hU h hξ).filter_mono
    (nhdsWithin_mono _ (sep_subset _ fun x => f x ≠ 0))).and self_mem_nhdsWithin).exists
  exact ⟨U.p y, hy.1, by rw [Function.comp_apply, hy.2]; exact hy'.2⟩

theorem subset_closure_nonzero_locus (bounded_complexity_polynomial_locus : analytic_derivative_bound) (hU : U.radial_contraction_condition) (hc : IsPreconnected U.Ω) {f : X → ℂ} (hf : U.DifferentiablePointGerm f)
    (eva_108 : ∃ x ∈ U.Ω, f x ≠ 0) : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} := by
  have := isPreconnected_iff_preconnectedSpace.1 hc
  obtain ⟨x₀, hx₀⟩ := eva_108
  have hopen : IsOpen (Subtype.val ⁻¹' closure {x ∈ U.Ω | f x ≠ 0} : Set U.Ω) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨r, hr, σ, -, hσ, -⟩ := exists_ball_evaluation_charts hU (hU.2.1 x x.2)
    obtain ⟨hs, e⟩ := hσ ⟨x, x.2, rfl⟩
    have hm := mem_ball_self (x := U.p x) hr
    have hd := (bounded_complexity_polynomial_locus n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ hs)
      (exists_nonzero_chart_value_of_closure hU hs hm (by rw [e]; exact hx))).1
    have exi_115 := eventually_chart_inverse hU hs hm
    rw [e, nhdsWithin_eq_map_subtype_coe x.2] at exi_115
    filter_upwards [mem_map.1 exi_115] with y hy
    have h := ((hs.2.1 _ hy.1).mono (sep_subset _ _)).mem_closure (hd hy.1)
      (t := {x ∈ U.Ω | f x ≠ 0}) fun ζ hζ => ⟨(hs.2.2 ζ hζ.1).1, hζ.2⟩
    rwa [hy.2] at h
  have h := IsClopen.eq_univ ⟨isClosed_closure.preimage continuous_subtype_val, hopen⟩
    ⟨⟨x₀, hx₀.1⟩, subset_closure hx₀⟩
  exact fun x hx => h.ge (mem_univ (⟨x, hx⟩ : U.Ω))

theorem volume_image_zero_locus_eq_zero (bounded_complexity_polynomial_locus : analytic_derivative_bound) (hU : U.radial_contraction_condition) {f : X → ℂ} (hf : U.DifferentiablePointGerm f)
    (hd : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0}) : volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0 := by
  refine measure_null_of_locally_null _ ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := exists_ball_evaluation_charts hU (hU.2.1 x hx.1)
  have := (hU.2.2.2 (U.p x)).to_subtype
  have hm := mem_ball_self (x := U.p x) hr
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds _ hr), measure_mono_null
    (t := ⋃ i, {ζ ∈ ball (U.p x) r | (f ∘ σ i) ζ = 0}) ?_ (measure_iUnion_null fun i => ?_)⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hyb⟩
    obtain ⟨i, -, hi⟩ := (hb _ hyb).surjOn (show y ∈ U.exists_nearby_value_with_bounded_finset (U.p y) from ⟨hy.1, rfl⟩)
    exact mem_iUnion.2 ⟨i, hyb, (congrArg f hi).trans hy.2⟩
  · exact (bounded_complexity_polynomial_locus n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ (hσ i).1)
      (exists_nonzero_chart_value_of_closure hU (hσ i).1 hm (hd ((hσ i).1.2.2 _ hm).1))).2.1

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeasurableCharts
