import P.ExistsUniqueEvaluationChart_M70611
import P.EventuallyChartInverse_M57826

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace MeasurableCharts

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

theorem differentiability_on_connected_component (hU : U.radial_contraction_condition) {x : X} (hx : x ∈ U.Ω) :
    BoundaryClosedFlags.radial_contraction_and_connected ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩ := by
  have hK := connectedComponentIn_subset U.Ω x
  refine ⟨local_sections_of_nonvanishing_discriminant hU.1 (fun y hy => hU.2.1 y (hK hy)) ((boundary_projection_continuous_on hU).mono hK) fun ξ hξ => ?_,
    isConnected_connectedComponentIn_iff.2 hx⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := exists_ball_evaluation_charts hU hξ
  have key : ∀ i, ∀ ζ ∈ ball ξ r, ∀ ζ' ∈ ball ξ r, σ i ζ ∈ connectedComponentIn U.Ω x →
      σ i ζ' ∈ connectedComponentIn U.Ω x := fun i ζ hζ ζ' hζ' h => by
    rw [connectedComponentIn_eq h]
    refine ((convex_ball ξ r).isPreconnected.image _ (hσ i).1.2.1).subset_connectedComponentIn
      (mem_image_of_mem _ hζ) ?_ (mem_image_of_mem _ hζ')
    rintro _ ⟨z, hz, rfl⟩
    exact ((hσ i).1.2.2 z hz).1
  have := (hU.2.2.2 ξ).to_subtype
  refine ⟨{i : U.exists_nearby_value_with_bounded_finset ξ // σ i ξ ∈ connectedComponentIn U.Ω x}, inferInstance, ball ξ r, fun i => σ i, isOpen_ball,
    mem_ball_self hr, fun i => ⟨isOpen_ball, (hσ i).1.2.1, fun ζ hζ =>
      ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩⟩,
    fun i ζ hζ => (eventually_chart_left_inverse hU (hσ i).1 hζ).filter_mono (nhdsWithin_mono _ hK),
    fun ζ hζ => ⟨fun i _ => ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩,
      fun i _ j _ h => Subtype.ext ((hb ζ hζ).injOn (mem_univ _) (mem_univ _) h), fun y hy => ?_⟩⟩
  obtain ⟨i, -, rfl⟩ := (hb ζ hζ).surjOn (show y ∈ U.exists_nearby_value_with_bounded_finset ζ from ⟨hK hy.1, hy.2⟩)
  exact ⟨⟨i, key i ζ hζ ξ (mem_ball_self hr) hy.1⟩, mem_univ _, rfl⟩

end MeasurableCharts

theorem intermediate_valuation_of_atlas : analytic_germ_condition_1 := by
  intro bounded_complexity_polynomial_locus n X _ U hU
  have hc : IsPreconnected {ξ : Space_1 n | MvPolynomial.eval ξ U.Δ ≠ 0} := by
    obtain ⟨ξ, hξ⟩ := exists_nonzero_multihomogeneous_eval hU.1
    simpa using (bounded_complexity_polynomial_locus n univ _ isOpen_univ isPreconnected_univ (differentiable_mv_polynomial_eval U.Δ).differentiableOn
      ⟨ξ, mem_univ _, hξ⟩).2.2
  have hd := fun ξ => MeasurableCharts.fiber_card_eq_degree hU hc (ξ := ξ)
  refine ⟨MeasurableCharts.boundary_projection_continuous_on hU, hd, fun O => MeasurableCharts.exists_local_fiber_enumeration hU hd,
    fun O σ h ξ => MeasurableCharts.eventually_chart_left_inverse hU h, MeasurableCharts.differentiable_germ_iff_exists_chart hU,
    fun f => MeasurableCharts.continuous_on_of_differentiable_germ_1 hU, fun h_mem_2487 f hf eva_108 => ?_,
    fun x => MeasurableCharts.differentiability_on_connected_component hU⟩
  have h := MeasurableCharts.subset_closure_nonzero_locus bounded_complexity_polynomial_locus hU h_mem_2487 hf eva_108
  exact ⟨h, MeasurableCharts.volume_image_zero_locus_eq_zero bounded_complexity_polynomial_locus hU hf h⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
