import P.ThetaIntegralityCondition_M68704
import P.IntegralFieldRealization_M61042
import P.ArithmeticAction_M44627
import P.ExistsCommonIntegralBasis_M58300
import P.TotalDegreeConstAndCoeffLe_M83473
import P.ExistsGaloisCompatibleLevel_M97553

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix BinaryPolynomial_1
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
open E (Equ_100)

section
variable {D : IsHypersurfacePresentation} {g : ℕ} (y : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ) (τ : WittCoordinateLift g) (i : upper_half_plane_relation g ℚ)
abbrev local_transform_compatibility : Subalgebra ℚ (upper_half_plane_relation g ℚ) := Algebra.adjoin ℚ (insert i (ρ '' U))
abbrev matrix_radius_condition : Subalgebra ℚ (upper_half_plane_relation g ℚ) := Subalgebra.centralizer ℚ (insert i (ρ '' U))
abbrev coordinate_subspace_1 (K : Type) [Field K] [CharZero K] : Submodule K (complex_coordinate_condition D.n K) :=
  Submodule.span K ((fun (x : complex_coordinate_condition D.n ℚ) j => (x j : K)) '' U)
def IndependentResidueFamily (m l : ℕ) [Fact l.Prime] : Set (upper_half_plane_relation g ℚ_[l]) := insert (skew_adjoint_of_hermitian_contraction _ i)
  ((fun x => (m : ℚ_[l]) • matrix_lattice_of_coprime_level ρ _ x) '' {x ∈ coordinate_subspace_1 U ℚ_[l] | ∀ j, x j ∈ PadicInt.subring l})
structure HermitianLieRepresentation : Prop where
  dA : ∃ b b' : power_series_order_ideal g × power_series_order_ideal g → upper_half_plane_relation g ℚ, IsTraceDualFrame (local_transform_compatibility U ρ i).toSubmodule b b'
  power_bounds_of_rank_le : ∀ a ∈ matrix_radius_condition U ρ i, (∀ c ∈ matrix_radius_condition U ρ i, (a * c).trace = 0) → a = 0
  coordinate_transform : ∀ b ∈ matrix_radius_condition U ρ i, skew_adjoint_of_hermitian_contraction ℝ b * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * skew_adjoint_of_hermitian_contraction ℝ b ∧ coefficient_bound_of_algebraic_independence b ∈ matrix_radius_condition U ρ i
  integral_and_residue_independent : ∀ (m l : ℕ) [Fact l.Prime], 0 < m → Algebra.adjoin ℚ_[l] (IndependentResidueFamily U ρ i m l) = extend_rational_matrix_algebra ℚ_[l] (local_transform_compatibility U ρ i)
structure PairedRepresentationBounds (m M : ℕ) : Prop where
  un : PeriodIsogenyData y U ρ τ i
  pos : 0 < m
  int : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ IndependentResidueFamily U ρ i m l, x ∈ padic_matrix_subring l
  reduction_of_canonical_height_hypotheses : ∀ (l : ℕ) [Fact l.Prime], l ∣ M → ∀ ⦃x⦄, x ∈ padic_matrix_set_transform (IndependentResidueFamily U ρ i m l) → x ∈ padic_matrix_subring l
structure RationalAndLocalMatrixData where
  τ : WittCoordinateLift g
  ρ' : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ
  γ : (upper_half_plane_relation g ℚ)ˣ
  V : ∀ (l : ℕ) [Fact l.Prime], (upper_half_plane_relation g ℚ_[l])ˣ
  w : ∀ (l : ℕ) [Fact l.Prime], (transform_compatible D.n ℚ_[l])ˣ
  re : Real D U ρ' y τ
  en : ∀ b ∈ matrix_radius_condition U ρ i, skew_adjoint_of_hermitian_contraction ℝ (γ.1 * b * γ⁻¹.1) * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * skew_adjoint_of_hermitian_contraction ℝ (γ.1 * b * γ⁻¹.1) ∧
    coefficient_bound_of_algebraic_independence (γ.1 * b * γ⁻¹.1) = γ.1 * coefficient_bound_of_algebraic_independence b * γ⁻¹.1
  int : ∀ (l : ℕ) [Fact l.Prime], ((V l).1 ∈ padic_matrix_subring l ∧ (V l)⁻¹.1 ∈ padic_matrix_subring l) ∧ (w l).1 ∈ padic_matrix_subring l ∧ (w l)⁻¹.1 ∈ padic_matrix_subring l
  vb : ∀ (l : ℕ) [Fact l.Prime], ∀ b ∈ matrix_radius_condition U ρ i, (V l).1 * skew_adjoint_of_hermitian_contraction _ b = skew_adjoint_of_hermitian_contraction _ (γ.1 * b * γ⁻¹.1) * (V l).1
  level_coordinate_comparison : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ coordinate_subspace_1 U ℚ_[l], ((w l).1 *ᵥ x ∈ coordinate_subspace_1 U ℚ_[l] ∧ (w l)⁻¹.1 *ᵥ x ∈ coordinate_subspace_1 U ℚ_[l]) ∧
    (V l).1 * matrix_lattice_of_coprime_level ρ _ x = matrix_lattice_of_coprime_level ρ' _ ((w l).1 *ᵥ x) * (V l).1
def matrix_rank_condition_1 (r : ℕ) : Prop := ∀ a ∈ ind_102 (local_transform_compatibility U ρ i), ∀ z ∈ spectrum ℂ (skew_adjoint_of_hermitian_contraction ℂ a), mem_and_fixed_by_compatible_automorphisms r z
variable {y U ρ i} (c₁ c₂ : RationalAndLocalMatrixData y U ρ i)
def intertwiner_subalgebra {K : Type} [Field K] [CharZero K] (φ : upper_half_plane_relation g K) : Prop := (∀ x ∈ U, φ * skew_adjoint_of_hermitian_contraction K (c₁.ρ' x) = skew_adjoint_of_hermitian_contraction K (c₂.ρ' x) * φ) ∧
  ∀ b ∈ matrix_radius_condition U ρ i, φ * skew_adjoint_of_hermitian_contraction K (c₁.γ.1 * b * c₁.γ⁻¹.1) = skew_adjoint_of_hermitian_contraction K (c₂.γ.1 * b * c₂.γ⁻¹.1) * φ
def witt_matrix_condition (T φ : upper_half_plane_relation g ℚ) : Prop := intertwiner_subalgebra c₁ c₂ φ ∧ ∀ ψ, intertwiner_subalgebra c₂ c₁ ψ → (ψ * φ).trace = (ψ * T).trace
def prime_matrix_lifting_condition_1 (l : ℕ) [Fact l.Prime] : Prop := ∃ χ : (upper_half_plane_relation g ℚ_[l])ˣ, intertwiner_subalgebra c₁ c₂ χ.1 ∧ χ.1 ∈ padic_matrix_subring l ∧ χ⁻¹.1 ∈ padic_matrix_subring l
end
def uniform_coordinate_property (P : ∀ {D : IsHypersurfacePresentation} {g : ℕ}, complex_coordinate_condition D.n ℝ → RootCorootAxioms D.n → (complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ) → WittCoordinateLift g → upper_half_plane_relation g ℚ → ℕ → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) g, ∃ c : ℕ, ∀ y U ρ τ i, @P D g y U ρ τ i c

def matrix_commutator_eq_twice_ad_action : Prop := ∀ (D : IsHypersurfacePresentation) g U ρ y (τ : WittCoordinateLift g), Real D U ρ y τ → ∀ x ∈ derivation_residue_set U,
  (matrix_lattice_of_coprime_level ρ ℝ x)ᵀ * finite_type_of_open_fiber_point τ = -(finite_type_of_open_fiber_point τ * matrix_lattice_of_coprime_level ρ ℝ (L.affine_map_intertwines D.L y *ᵥ x)) ∧
    complex_of_rooted_direction_system τ * matrix_lattice_of_coprime_level ρ ℝ x - matrix_lattice_of_coprime_level ρ ℝ x * complex_of_rooted_direction_system τ = (2 : ℝ) • matrix_lattice_of_coprime_level ρ ℝ (ad D.L ℝ y *ᵥ x)
def prime_matrix_condition_26 : Prop := uniform_coordinate_property fun y U ρ τ i _ => PeriodIsogenyData y U ρ τ i → HermitianLieRepresentation U ρ τ i
def period_lattice_shift_condition : Prop := uniform_coordinate_property fun {D g} y U ρ τ i _ => PeriodIsogenyData y U ρ τ i → ∀ ρ' (τ' : WittCoordinateLift g) i', Real D U ρ' y τ' → i' * i' = -1 →
  (∀ x ∈ U, i' * ρ' x = ρ' x * i') → ∃ α : upper_half_plane_relation g ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ, α 1 = 1 ∧ α i = i' ∧ (∀ x ∈ U, α (ρ x) = ρ' x) ∧
    ∀ a ∈ local_transform_compatibility U ρ i, ∀ b ∈ local_transform_compatibility U ρ i, α (a * b) = α a * α b
def prime_matrix_congruence : Prop := uniform_coordinate_property fun y U ρ τ i _ => PeriodIsogenyData y U ρ τ i → ∀ r, valuation_relation_condition U ρ r → matrix_rank_condition_1 U ρ i (2 * r)
def paired_representation_preserving_relations : Prop := uniform_coordinate_property fun {_ g} y U ρ τ i m => PeriodIsogenyData y U ρ τ i → ∀ M, 0 < M →
  ∃ ρ', ∃ τ' : WittCoordinateLift (4 * Fintype.card (power_series_order_ideal g)), ∃ i', PairedRepresentationBounds y U ρ' τ' i' m M ∧ ∀ r, valuation_relation_condition U ρ r → valuation_relation_condition U ρ' r
def paired_representation_even_theta_condition (S : DerivationEmbeddingInvariance) : Prop := uniform_coordinate_property fun {D _} y U ρ τ i c => PeriodIsogenyData y U ρ τ i → ∀ k, (S.C D).GeneratedFunctionAlgebra k y → ∃ k₁ : Equ_100, k ≤ k₁ ∧
  FiniteDimensional ℚ k₁ ∧ Module.finrank ℚ k₁ ≤ c * Module.finrank ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₁, σ a = a) →
    ∃ (d : RationalAndLocalMatrixData y U ρ i) (v : _), SiegelGeometry.GaloisLevelCompatibility σ τ d.τ v
def prime_power_residue_ring : Prop := uniform_coordinate_property fun {D _} y U ρ τ i c => ∀ m M N, PairedRepresentationBounds y U ρ τ i m M → D.subalgebra_compatibility U N → ∀ (c₁ c₂ : RationalAndLocalMatrixData y U ρ i) (l : ℕ)
  [Fact l.Prime], ¬l ∣ c.factorial * m * N → ∀ T, satisfies_polynomial_system_1 T → ∃ φ, witt_matrix_condition c₁ c₂ T φ ∧ skew_adjoint_of_hermitian_contraction ℚ_[l] φ ∈ padic_matrix_subring l
def square_corner_polynomial_hypothesis : Prop := uniform_coordinate_property fun {_ g} y U ρ τ i c => PeriodIsogenyData y U ρ τ i → ∃ f : RationalAndLocalMatrixData y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ →
  (∃ φ : (upper_half_plane_relation g ℚ)ˣ, intertwiner_subalgebra c₁ c₂ φ.1) ∧ ∀ φ, intertwiner_subalgebra c₁ c₂ φ → skew_adjoint_of_hermitian_contraction ℝ φ * complex_of_rooted_direction_system c₁.τ = complex_of_rooted_direction_system c₂.τ * skew_adjoint_of_hermitian_contraction ℝ φ
def analytic_derivative_condition_6 : Prop := uniform_coordinate_property fun {_ g} y U ρ τ i c => ∀ m M, PairedRepresentationBounds y U ρ τ i m M → ∀ (l : ℕ) [Fact l.Prime], l ∣ M →
  (∃ f : RationalAndLocalMatrixData y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ → (∃ φ : (upper_half_plane_relation g ℚ)ˣ, intertwiner_subalgebra c₁ c₂ φ.1) → prime_matrix_lifting_condition_1 c₁ c₂ l) ∧
    ∀ r, matrix_rank_condition_1 U ρ i r → ∀ (c₁ c₂ : RationalAndLocalMatrixData y U ρ i) T φ, prime_matrix_lifting_condition_1 c₁ c₂ l → satisfies_polynomial_system_1 T → witt_matrix_condition c₁ c₂ T φ →
      skew_adjoint_of_hermitian_contraction ℚ_[l] (((c.factorial * r : ℕ) : ℚ) • φ) ∈ padic_matrix_subring l

end finite_scale_index.ClosedProjectiveEmbedding
