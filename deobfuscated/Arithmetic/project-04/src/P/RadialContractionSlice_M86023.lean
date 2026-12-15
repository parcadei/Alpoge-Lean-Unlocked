import P.ExistsLocalEvaluationCharts_M18942
import P.OpenSectionFamily_M03102
import P.LatticeProductComparison_M42318

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace ContinuousAnalysis

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X (n + 1)} {a : Space_1 (n + 1)}

theorem slice_discriminant_ae_ne_zero (bounded_complexity_polynomial_locus : analytic_derivative_bound) (hU : U.radial_contraction_condition) : ∀ᵐ a : Space_1 (n + 1), (U.slice a).Δ ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := exists_nonzero_multihomogeneous_eval hU.1
  have hd : Differentiable ℂ fun a : Space_1 (n + 1) => MvPolynomial.eval (lattice_product_comparison a (Fin.tail ξ)) U.Δ :=
    (differentiable_mv_polynomial_eval U.Δ).comp (differentiable_lattice_product_1 _)
  have h0 := (bounded_complexity_polynomial_locus (n + 1) univ _ isOpen_univ isPreconnected_univ hd.differentiableOn
    ⟨Pi.single 0 (ξ 0), mem_univ _, by rwa [lattice_product_single_tail]⟩).2.1
  refine measure_mono_null (fun a ha => ?_) h0
  have ha' : (U.slice a).Δ = 0 := not_not.1 ha
  refine ⟨mem_univ _, ?_⟩
  rw [← eval_slice_discriminant, ha', map_zero]

theorem radial_contraction_slice (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).radial_contraction_condition := by
  obtain ⟨hp, -, -, hloc, -⟩ := sh _ X U hU
  have hsub : (U.slice a).Ω ⊆ U.Ω := fun x hx => hx.1
  have hg : Continuous (lattice_product_comparison a) := (differentiable_lattice_product a).continuous
  refine local_sections_of_nonvanishing_discriminant ha (fun x hx => ?_) ?_ fun z hz => ?_
  · rw [eval_slice_discriminant, ((mem_slice_iff U a x).1 hx).2]
    exact hU.2.1 x hx.1
  · exact continuousOn_pi.2 fun i => (continuousOn_pi.1 hp i.succ).mono hsub
  · rw [eval_slice_discriminant] at hz
    obtain ⟨r, hr, σ, -, hσ, hb⟩ := exists_local_evaluation_charts sh hU hz
    refine ⟨Fin U.finrank_adjoin_le_card_of_galois_labels, inferInstance, lattice_product_comparison a ⁻¹' ball (lattice_product_comparison a z) r, fun i => σ i ∘ lattice_product_comparison a,
      isOpen_ball.preimage hg, mem_ball_self hr, fun i => chart_condition_precomp_embedding U a (hσ i), fun i ζ hζ => ?_,
      fun ζ hζ => ?_⟩
    · filter_upwards [nhdsWithin_mono _ hsub (hloc _ _ (hσ i) _ hζ), self_mem_nhdsWithin] with x hx hx'
      rw [Function.comp_apply, ((mem_slice_iff U a x).1 hx').2, hx]
    · rw [zero_locus_estimate_affine_cons]
      exact hb _ hζ

theorem slice_rank_invariant (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).finrank_adjoin_le_card_of_galois_labels = U.finrank_adjoin_le_card_of_galois_labels := by
  obtain ⟨z, hz⟩ := exists_nonzero_multihomogeneous_eval ha
  rw [← (sh _ X _ (radial_contraction_slice sh hU ha)).2.1 z hz, zero_locus_estimate_affine_cons]
  exact (sh _ X U hU).2.1 _ (by rwa [eval_slice_discriminant] at hz)

end ContinuousAnalysis

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
