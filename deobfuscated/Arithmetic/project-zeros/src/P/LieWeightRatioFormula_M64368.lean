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

private theorem lie_weight_ratio_formula {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → Sig_100 Ω)
    (hL : ∀ z, (L z).exi_145 = (L 0).exi_145)
    {Φ : Ω.toint_102.Hom M.toint_102} (h : Fin_101.is_measure_preserving Φ)
    (automorphy_factor_action : ∀ ξ ε, SquareCornerBounds (unit_action_hom ((lie_weight_condition_of_integral_eigenvalues L D ε)⁻¹ * (lie_weight_condition_of_integral_eigenvalues L D ξ)⁻¹ * lie_weight_condition_of_integral_eigenvalues L D (ξ + ε)) • (L 0).up)
      (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, SquareCornerBounds (unit_action_hom (lie_weight_condition_of_integral_eigenvalues L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (WittUnitExpansion (fun z => (L z).map h) D c) := by
  obtain ⟨co, homogeneous_coeff_of_weighted_homogeneous, g, g', adjoint_commutator_estimate, trace_span_of_paired_scalars⟩ :=
    exists_bounded_automorphy_factor (fun z => (L z).map h) D fun z => congrArg (induced_element_map h) (hL z)
  refine ⟨⟨lie_weight_condition_of_integral_eigenvalues _ D, lie_weight_zero _ _, co, homogeneous_coeff_of_weighted_homogeneous, g, g', adjoint_commutator_estimate, trace_span_of_paired_scalars, fun ξ ε => ?_, fun z => ?_⟩⟩
  · change SquareCornerBounds (_ • induced_element_map h (L 0).up) (induced_element_map h (L 0).up) _
    rw [← map_lie_weight_condition L D h, ← map_lie_weight_condition L D h, ← map_lie_weight_condition L D h, ← map_inv, ← map_inv, ← map_mul,
      ← map_mul, ← induced_map_units_smul, square_corner_bounds_map_iff]
    exact automorphy_factor_action ξ ε
  · change SquareCornerBounds (_ • induced_element_map h (L 0).up) (induced_element_map h (L z).up) _
    rw [← map_lie_weight_condition L D h, ← induced_map_units_smul, square_corner_bounds_map_iff]
    exact pt z

theorem eventually_exists_witt_expansion (hp : p ≠ 2) (X : EquivariantPrimeFamily m Ω κ) {Φ : Ω.toint_102.Hom M.toint_102} (h : Fin_101.is_measure_preserving Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (WittUnitExpansion (n := m + 1) (fun z => (X.energy_gap_le_perturbed_norm_sq z).map h) D c) := by
  obtain ⟨c₁, h₁⟩ := X.unit_congruence_left hp
  obtain ⟨c₂, h₂⟩ := X.unit_congruence_right hp
  refine ⟨max c₁ c₂, (h₁.and h₂).mono fun D hD => lie_weight_ratio_formula X.energy_gap_le_perturbed_norm_sq
    (fun z => (X.energy_gap_descent_eq_zeta z).trans (X.energy_gap_descent_eq_zeta 0).symm) h
    (fun ξ ε => (hD.1 (ξ, ε)).mono (by gcongr; apply le_max_left))
    fun z => (hD.2 z).mono (by gcongr; apply le_max_right)⟩

end Ari_102.Pri_101
