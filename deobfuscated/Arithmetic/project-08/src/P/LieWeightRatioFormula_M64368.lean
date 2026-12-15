module

public import P.ArithmeticFunctionFamilyOfIntertwining_M61352
import P.ExistsResidueOperatorLift_M90351

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω M : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ}

private theorem lie_weight_ratio_formula {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → Sig_100 Ω) (hL : ∀ z, (L z).exi_145 = (L 0).exi_145)
    {Φ : Ω.toint_102.Hom M.toint_102} (h : Fin_101.is_measure_preserving Φ)
    (automorphy_factor_action : ∀ ξ ε, SquareCornerBounds (unit_action_hom ((lie_weight_condition_of_integral_eigenvalues L D ε)⁻¹ * (lie_weight_condition_of_integral_eigenvalues L D ξ)⁻¹ * lie_weight_condition_of_integral_eigenvalues L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, SquareCornerBounds (unit_action_hom (lie_weight_condition_of_integral_eigenvalues L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (WittUnitExpansion (fun z => (L z).map h) D c) := by
  obtain ⟨co, homogeneous_coeff_of_weighted_homogeneous, g, g', adjoint_commutator_estimate, trace_span_of_paired_scalars⟩ := exists_bounded_automorphy_factor (fun z => (L z).map h) D fun z => congrArg (induced_element_map h) (hL z)
  refine ⟨⟨lie_weight_condition_of_integral_eigenvalues _ D, lie_weight_zero _ D, co, homogeneous_coeff_of_weighted_homogeneous, g, g', adjoint_commutator_estimate, trace_span_of_paired_scalars, fun ξ ε => ?_, fun z => ?_⟩⟩
  · have := (square_corner_bounds_map_iff h).2 (automorphy_factor_action ξ ε)
    have inv : ∀ η, Units.map (loc_106 Φ).toMonoidHom (lie_weight_condition_of_integral_eigenvalues L D η)⁻¹ = (lie_weight_condition_of_integral_eigenvalues (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (map_lie_weight_condition L D h η))
    rwa [induced_map_units_smul, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, map_lie_weight_condition L D h] at this
  · have := (square_corner_bounds_map_iff h).2 (pt z)
    rwa [induced_map_units_smul, map_lie_weight_condition L D h] at this

theorem eventually_exists_witt_expansion (hp : p ≠ 2) (X : EquivariantPrimeFamily m Ω κ) {Φ : Ω.toint_102.Hom M.toint_102} (h : Fin_101.is_measure_preserving Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (WittUnitExpansion (n := m + 1) (fun z => (X.energy_gap_le_perturbed_norm_sq z).map h) D c) := by
  obtain ⟨c₁, automorphy_factor_action⟩ := X.unit_congruence_left hp
  obtain ⟨c₂, pt⟩ := X.unit_congruence_right hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [automorphy_factor_action, pt] with D automorphy_factor_action pt
  refine lie_weight_ratio_formula X.energy_gap_le_perturbed_norm_sq (fun z => (X.energy_gap_descent_eq_zeta z).trans (X.energy_gap_descent_eq_zeta 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (automorphy_factor_action (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end Ari_102.Pri_101
