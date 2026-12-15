import P.DifferentiableOnCompatiblePullback_M04366

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace GeneratedSubspaceIntegration

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : BoundaryClosedFlags X n} {π : X' → X}

theorem differentiable_germ_fiber_sum (hπ : U.Isc_100 π d) {f : X' → ℂ} (hf : (U.pull π).DifferentiablePointGerm f) :
    U.DifferentiablePointGerm fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z := by
  intro O σ hσ ξ hξ
  have hx := (hσ.2.2 ξ hξ).1
  obtain ⟨W, τ, hW, hτ, -⟩ := exists_open_sections_through_fiber hπ.1 hx
  have : Fintype (π ⁻¹' {σ ξ}) := (finite_of_encard_eq_coe (hπ.2 _ hx)).fintype
  have h_loc_12522 : IsOpen (O ∩ σ ⁻¹' W) := hσ.2.1.isOpen_inter_preimage hσ.1 hτ.isOpen
  have h_exists_69 : ∀ z, (U.pull π).evaluation_chart_condition (O ∩ σ ⁻¹' W) (τ z ∘ σ) := fun z =>
    ⟨h_loc_12522, (hτ.continuousOn z).comp (hσ.2.1.mono inter_subset_left) fun ζ hζ => hζ.2, fun ζ hζ => by
      have e : π (τ z (σ ζ)) = σ ζ := hτ.section_apply_eq z hζ.2
      exact ⟨show π (τ z (σ ζ)) ∈ U.Ω from e.symm ▸ (hσ.2.2 ζ hζ.1).1,
        show U.p (π (τ z (σ ζ))) = ζ from e.symm ▸ (hσ.2.2 ζ hζ.1).2⟩⟩
  have hd : DifferentiableOn ℂ (fun ζ => ∑ z, f (τ z (σ ζ))) (O ∩ σ ⁻¹' W) :=
    DifferentiableOn.fun_sum fun z _ => hf _ _ (h_exists_69 z)
  have hd' : DifferentiableOn ℂ ((fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∘ σ) (O ∩ σ ⁻¹' W) :=
    hd.congr fun ζ hζ => finsum_eq_sum_of_bij_on (hτ.bijOn _ hζ.2) f
  exact (hd'.differentiableAt (h_loc_12522.mem_nhds ⟨hξ, hW⟩)).differentiableWithinAt

omit [TopologicalSpace X] [TopologicalSpace X'] in
theorem paired_integral_pullback_eq_fiber_sum (g : X' → ℝ≥0∞) : (U.pull π).paired_integrals_eq_diagonal g = U.paired_integrals_eq_diagonal fun x => ∑' z : π ⁻¹' {x}, g z := by
  refine lintegral_congr fun ξ => ?_
  rw [show (U.pull π).exists_nearby_value_with_bounded_finset ξ = ⋃ x ∈ U.exists_nearby_value_with_bounded_finset ξ, π ⁻¹' {x} from
    (biUnion_preimage_singleton π (U.exists_nearby_value_with_bounded_finset ξ)).symm]
  exact ENNReal.tsum_biUnion' (pairwiseDisjoint_fiber π _)

theorem compatible_chart_pullback_comp (hπ : U.Isc_100 π d) {X'' : Type} [TopologicalSpace X''] {ϖ : X'' → X'} {e : ℕ}
    (hϖ : (U.pull π).Isc_100 ϖ e) : U.Isc_100 (π ∘ ϖ) (e * d) := by
  have hf : ∀ x ∈ U.Ω, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx)
  refine ⟨is_covering_map_on_comp_of_finite_fiber hπ.1 hf hϖ.1, fun x hx => ?_⟩
  rw [preimage_comp, encard_preimage_of_constant_fibers (hf x hx) (d := e) fun z hz => hϖ.2 z (show π z ∈ U.Ω from hz.symm ▸ hx),
    hπ.2 x hx, Nat.cast_mul]

end GeneratedSubspaceIntegration

theorem differentiation_measure_principle : polynomial_continuity_of_product_eval_congr := by
  intro sh n X X' _ _ U π d hU hπ
  exact ⟨GeneratedSubspaceIntegration.radial_contraction_pull hU hπ, GeneratedSubspaceIntegration.pull_rank_eq_mul sh hU hπ, fun _ => GeneratedSubspaceIntegration.differentiable_germ_pull hπ,
    fun _ => GeneratedSubspaceIntegration.differentiable_on_compatible_pullback hπ, fun _ => GeneratedSubspaceIntegration.separated_basis_data_pullback hπ,
    fun _ => GeneratedSubspaceIntegration.meromorphic_unit_pullback hπ, fun _ => GeneratedSubspaceIntegration.differentiable_germ_fiber_sum hπ, GeneratedSubspaceIntegration.paired_integral_pullback_eq_fiber_sum,
    fun _ _ hd => GeneratedSubspaceIntegration.unit_multiplier_pullback hπ hd, fun _ _ _ _ => GeneratedSubspaceIntegration.compatible_chart_pullback_comp hπ⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
