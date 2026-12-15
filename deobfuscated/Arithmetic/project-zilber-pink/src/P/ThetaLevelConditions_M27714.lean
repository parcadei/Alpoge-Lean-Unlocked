import P.GradedFractionGenerators_M58596

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)

structure ThetaLevelConditions (D : IsHypersurfacePresentation) (M : ℕ) (Λ : Subgroup (matrix_transformation_group D.n)) (k : ℕ) {κ : Type} [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) : Prop where
  exists_valuation_comparison_family : 0 < k ∧ 0 < M ∧ 3 ∣ M ∧ RationalBoxApproximation.coordinate_expansion_condition D M Λ ∧ ∀ i, (fun y => θ y i) ∈ D.affine_pullback_mem ∧ RationalBoxApproximation.AdicLiftingConditions D Λ k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, HomogeneousEliminationData (θ y) (θ y') → y' ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {y}
  scalar_eq_zero_of_tangent_relation : ∀ y, D.PowerSeriesIntegralModel y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  homogeneous_dehomogenization_bound : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ mem_of_iterate_smul_relation Λ K
def symplectic_action_integral_basis_condition : Prop := ∀ (D : IsHypersurfacePresentation) M Λ k (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ), ThetaLevelConditions D M Λ k θ →
  ∀ W, SubspaceDivisorData D M W → SiegelGeometry.F.Closed_1 D.X (exists_valuation_comparison_family θ) W
def theta_level_product_condition : Prop := derivation_bound_principle fun D D' E e => ∀ M Λ Λ' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ)
  (θ' : complex_coordinate_condition D'.n ℝ → κ' → ℂ), ThetaLevelConditions D M Λ k θ → ThetaLevelConditions D' M Λ' k' θ' → ∃ h_arg_6286, ThetaLevelConditions E M h_arg_6286 (k * k')
    (exists_generators_with_coordinate_ratios e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def exists_theta_family_with_projective_transform : Prop := universal_height_condition fun _ D ρ π => ∀ T, compatible_level_lift_condition ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (Λ : Subgroup (matrix_transformation_group D.n)) (k : ℕ) (κ : Type)
  (_ : Fintype κ) (θ : complex_coordinate_condition D.n ℝ → κ → ℂ), ThetaLevelConditions D M Λ k θ ∧ ∀ σ y y' u, T.GaloisLevelCompatibility σ y y' u → ∃ A : Matrix κ κ ℂ,
    ∀ x' ∈ D.X, ∃ x, T.conjugate_orbit_condition σ u M x x' ∧ HomogeneousEliminationData (fun i => σ (θ x i)) (A *ᵥ θ x')
end finite_scale_index.fib_100
