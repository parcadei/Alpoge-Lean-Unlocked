module

public import P.ExistsUniformTraceBound_M39365
public import P.WeightedIrreducibilityBounds_M30832
import P.AlgebraicIndependentOfAdjoinEqTop_M28404

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section GaloisEquivariantPlaneData
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)
theorem EquivariantPrimeFamily.hyperplane_distance_estimate (v : weighted_polynomial_submodule_of_lattice_pairs p m) :
    Mri_100.compatible_ring_filtrations (X.ζ (.span _ {lie_preservation_equations 0 + v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c := FinitelySupportedSubmodules.prime_local_span_condition (a := 0) (v := lie_preservation_equations 0 + v.erase 0) (by simp)
  rw [Mri_100.compatible_ring_filtrations, X.exists_bihomogeneous_coordinates.mod _ _ (.inl (Submodule.fg_span_singleton _))
    (.inr (FinitelySupportedSubmodules.hyp_stabilizer_finite_index 0)), c.sup_eq_top, c.inf_eq_bot, X.exists_bihomogeneous_coordinates.top, X.exists_bihomogeneous_coordinates.bot,
    box_zero_eq_top]
def EquivariantPrimeFamily.arithmetic_function_family_of_intertwining (v : weighted_polynomial_submodule_of_lattice_pairs p m) : Sig_100 Ω := ⟨_, _, X.hyperplane_distance_estimate v⟩
def EquivariantPrimeFamily.energy_gap_le_perturbed_norm_sq (z : ZMod (p ^ (m + 1))) : Sig_100 Ω := X.arithmetic_function_family_of_intertwining (z • lie_preservation_equations 1)
theorem EquivariantPrimeFamily.base_change_linear_combination (z : ZMod (p ^ (m + 1))) :
    (X.energy_gap_le_perturbed_norm_sq z).up = X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0 + z • lie_preservation_equations 1) (m + 1)) := by
  simp [EquivariantPrimeFamily.energy_gap_le_perturbed_norm_sq, EquivariantPrimeFamily.arithmetic_function_family_of_intertwining, homogeneous_gluing_base_change, Finsupp.erase_single_ne]
theorem EquivariantPrimeFamily.energy_gap_descent_eq_zeta (z : ZMod (p ^ (m + 1))) : (X.energy_gap_le_perturbed_norm_sq z).exi_145 = X.ζ (hyp 1 0) := rfl
end GaloisEquivariantPlaneData

variable {p n : ℕ}
def witt_coordinate_coefficient (ξ : WittVector p K) (I : Fin n →₀ ℕ) : K :=
  ∏ j : Fin n, (ξ.coeff j ^ p ^ (n - 1 - j)) ^ I j

structure GradedWittAction (N : Sig_100 M) (D : ℕ) (f : WittVector p K → Moc_101 M) (co : (Fin n →₀ ℕ) → Moc_101 M) :
    Prop where
  zero : co 0 = 1
  deg : ∀ I a, N.thi_100 p D a * co I = co I * N.thi_100 p D (a + I.degree)
  up : ∀ ξ a b, b < a → N.thi_100 p D a * f ξ * N.thi_100 p D b = 0
  poly : ∀ ξ a (k : ℕ), N.thi_100 p D a * f ξ * N.thi_100 p D (a + k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, witt_coordinate_coefficient ξ I • (co I * N.thi_100 p D (a + k))

structure WittUnitExpansion [Fact p.Prime] (L : ZMod (p ^ n) → Sig_100 M) (D : ℕ) (c : ℝ) where
  U : WittVector p K → (Moc_101 M)ˣ
  U_zero : U 0 = 1
  co : (Fin n →₀ ℕ) → Moc_101 M
  homogeneous_coeff_of_weighted_homogeneous : (Fin n →₀ ℕ) → Moc_101 M
  eventually_filtration_succ_eq : GradedWittAction (L 0) D (fun ξ => (U ξ).1) co
  inverse_witt_action : GradedWittAction (L 0) D (fun ξ => (U ξ)⁻¹.1) homogeneous_coeff_of_weighted_homogeneous
  adjoint_commutator_estimate : ∀ φ, (∀ z, (L z).com_120 φ) →
    (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (homogeneous_coeff_of_weighted_homogeneous I)
  trace_span_of_paired_scalars : ∀ T, (∀ z, (L z).filtration_pair_compatible_1 T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (homogeneous_coeff_of_weighted_homogeneous I) T
  automorphy_factor_action : ∀ ξ ε, SquareCornerBounds (unit_action_hom ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, SquareCornerBounds (unit_action_hom (U z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)

end Ari_102.Pri_101
