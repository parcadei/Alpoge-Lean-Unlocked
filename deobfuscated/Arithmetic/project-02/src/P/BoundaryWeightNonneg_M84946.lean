import P.DirectionalValuationData_M17190
import P.DifferentiablePointGermMul_M38448
import P.WeightedCenteredEstimate_M21924

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} {n : ℕ}

private lemma boundary_weight_nonneg (U : BoundaryClosedFlags X n) (x : X) : 0 ≤ U.α x := by
  apply Real.log_nonneg
  have : 0 ≤ exists_bounded_radical_certificate (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private lemma weighted_space_mono_add_smul [TopologicalSpace X] (U : BoundaryClosedFlags X n) (ψ : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    U.exists_spanning_families_of_power_bound ψ ⊆ U.exists_spanning_families_of_power_bound (ψ + t • U.α) := by
  rintro f ⟨integral_of_derivation_valuation_bounds, zero, h_loc_18941⟩
  refine ⟨integral_of_derivation_valuation_bounds, zero, lt_of_le_of_lt ?_ h_loc_18941⟩
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_nonneg ht (boundary_weight_nonneg U x)]

theorem differentiable_section_measure_bound : continuous_lift_condition_2 := by
  intro l cs _ _ n X X' _ _ U π e φ hU hπ hφ
  have commuting_matrix_polynomial_relation : U.radial_contraction_condition := hU.1
  have hme_109 : U.SeparatedBasisData U.α := (l.germ_control_of_bounded_norm (n + 1) X U commuting_matrix_polynomial_relation).2.2.2.2.2.2.1
  have h_loc_3113 : ∀ a b : ℝ, U.IsMeromorphicUnitAtCusp (a • (φ + b • U.α)) := fun a b =>
    Submodule.smul_mem _ a (Submodule.add_mem _ hφ (Submodule.smul_mem _ b (Submodule.subset_span hme_109)))
  have hfin := (l.module_condition (n + 1) X U commuting_matrix_polynomial_relation).2
  obtain ⟨c, hc⟩ := MatrixMeasure_6.pullback_dimension_le_degree_mul l cs.separation U π e hU hπ
  have key := NatFilter.iInf_limsup_le_of_rescale (n + 1) e
    (fun ε s => (((n + 1).factorial * dim ((U.pull π).exists_spanning_families_of_power_bound (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ))
    (fun ε s => (((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • (φ + ε • U.α)))) : ℝ)) (fun _ _ => by positivity)
    ?_ ?_
  · exact key
  · intro ε _
    have hε : U.IsMeromorphicUnitAtCusp (φ + ε • U.α) := by simpa using h_loc_3113 1 ε
    obtain ⟨C, hC⟩ := (hfin _ hε).2.2.2.2
    refine ⟨(n + 1).factorial * C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with s hs
    have := hC s hs
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • (φ + ε • U.α)))) : ℝ)
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hfac
      _ = (n + 1).factorial * C * s ^ (n + 1) := by ring
  · intro ε hε
    filter_upwards [eventually_ge_atTop (max 1 ((c : ℝ) / ε))] with s hs
    have h_lt_263 : (c : ℝ) ≤ s * ε := (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hs)
    set ψ := s • (φ + ε • U.α) with hψ
    have h1 : dim ((U.pull π).exists_spanning_families_of_power_bound (s • (φ ∘ π + ε • (U.pull π).α))) ≤ e * dim (U.exists_spanning_families_of_power_bound (ψ + (c : ℝ) • U.α)) :=
      hc ψ (h_loc_3113 s ε)
    have h_loc_24996 : ψ + (c : ℝ) • U.α + (s * ε - c) • U.α = s • (φ + (2 * ε) • U.α) := by
      funext x
      simp only [hψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : U.exists_spanning_families_of_power_bound (ψ + (c : ℝ) • U.α) ⊆ U.exists_spanning_families_of_power_bound (s • (φ + (2 * ε) • U.α)) := by
      rw [← h_loc_24996]
      exact weighted_space_mono_add_smul U _ (by linarith)
    have := (hfin _ (h_loc_3113 s (2 * ε))).1
    have h3 : dim (U.exists_spanning_families_of_power_bound (ψ + (c : ℝ) • U.α)) ≤ dim (U.exists_spanning_families_of_power_bound (s • (φ + (2 * ε) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono h2)
    have h4 : dim ((U.pull π).exists_spanning_families_of_power_bound (s • (φ ∘ π + ε • (U.pull π).α))) ≤
        e * dim (U.exists_spanning_families_of_power_bound (s • (φ + (2 * ε) • U.α))) := h1.trans (Nat.mul_le_mul_left e h3)
    have h5 : (dim ((U.pull π).exists_spanning_families_of_power_bound (s • (φ ∘ π + ε • (U.pull π).α))) : ℝ) ≤
        e * dim (U.exists_spanning_families_of_power_bound (s • (φ + (2 * ε) • U.α))) := by exact_mod_cast h4
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim ((U.pull π).exists_spanning_families_of_power_bound (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ)
        ≤ (n + 1).factorial * (e * dim (U.exists_spanning_families_of_power_bound (s • (φ + (2 * ε) • U.α)))) :=
          mul_le_mul_of_nonneg_left h5 hfac
      _ = e * (((n + 1).factorial * dim (U.exists_spanning_families_of_power_bound (s • (φ + (2 * ε) • U.α)))) : ℝ) := by ring

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
