import P.ExistsUniformValuationBoundOfIsAlgebra_M74371

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1
open Matrix Module
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system GaloisLevelCompatibility DifferentialHeightData)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)
open PolynomialMatrix_4 (ContainsSpecialLinear_1)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def multivariate_polynomial_condition_3 : Prop := (∀ x, x ∈ compatible_residues ↔ ∀ (N N' : ℕ+) (m : ℤ), (N : ℕ) ∣ N' → x N' = m → x N = m) ∧
  (∀ (m : ℤ) (x : compatible_residues), m ≠ 0 → m • x = 0 → x = 0) ∧ (∀ (n : ℕ+) (x : compatible_residues), x.1 n = 0 ↔ ∃ y, x = (n : ℕ) • y) ∧
  (∀ (a b : ℤ) (x : compatible_residues), a • x = b → a ∣ b) ∧ ∀ x : compatible_residues, (∀ n, IsUnit (x.1 n)) → IsUnit x
def residue_matrix_condition_6 : Prop := LieFactorIsomorphism fun {Γ ι κ} _ _ _ _ _ L L' => (∀ Δ, IsSaturated_1 (Hom L L' Δ)) ∧ bounded_trace_orthogonal_approximation L L ∧
  (bounded_trace_orthogonal_approximation L L' → bounded_trace_orthogonal_approximation L' L ∧ (∀ L₁ : DerivationEmbeddingInvariance Γ ι, bounded_trace_orthogonal_approximation L₁ L → bounded_trace_orthogonal_approximation L₁ L') ∧ ∀ χ, GeneratedDegreeBound χ L' → GeneratedDegreeBound χ L) ∧
  (∀ (L₁ : DerivationEmbeddingInvariance Γ ι) (L₁' : DerivationEmbeddingInvariance Γ κ), bounded_trace_orthogonal_approximation L₁ L → bounded_trace_orthogonal_approximation L₁' L' → bounded_trace_orthogonal_approximation (L₁.pol_100 L₁') (L.pol_100 L')) ∧
  ∀ χ E E', PositiveTraceInvolution χ L E → PositiveTraceInvolution χ L' E' → PositiveTraceInvolution χ (L.pol_100 L') (fromBlocks E 0 0 E')
def lie_compatibility_transfer : Prop := LieFactorIsomorphism fun L L' => (bounded_trace_orthogonal_approximation L L' → lie_subspace_compatible L' L' → lie_subspace_compatible L L) ∧
  (lie_subspace_compatible L L → lie_subspace_compatible L L' → lie_subspace_compatible L' L → lie_subspace_compatible L' L' → lie_subspace_compatible (L.pol_100 L') (L.pol_100 L')) ∧
  ∀ (μ : Type) [Fintype μ] [DecidableEq μ], (lie_subspace_compatible L L → lie_subspace_compatible (L.pow μ) (L.pow μ)) ∧ ∀ χ, GeneratedDegreeBound χ L → GeneratedDegreeBound χ (L.pow μ)
def residue_ring_matrix_condition : Prop := One fun L => ∀ χ E Δ, PositiveTraceInvolution χ L E → SplitLieQuotient (L.jᵀ * local_parameter ℝ E) (Hom L L Δ) ∧
  ∀ y ∈ Hom L L Δ, (∀ z ∈ Hom L L Δ, (y * z).trace = 0) → y = 0
def analytic_differentiation_principle : Prop := One fun {_ ι} _ _ _ L => ∀ χ N Δ, GeneratedDegreeBound χ L → lie_subspace_compatible L L → Proj (Hom L L ⊥) N →
  ∃ m ≤ 4 ^ (card ι * card ι), Proj (Hom L L Δ) (m * N)
def modular_matrix_condition_6 : Prop := One fun {Γ ι} _ _ _ L => ∀ n H, Stab L n H → ∃ L₁ : DerivationEmbeddingInvariance Γ ι, ∃ T ∈ Hom L₁ L ⊤, ∃ T' ∈ Hom L L₁ ⊤,
  T' * T = (n : ℕ) • 1 ∧ T * T' = (n : ℕ) • 1 ∧ ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H ↔ ∃ q, m = T *ᵥ q
def arithmetic_family_specialization_condition : Prop := One fun L => ∀ Δ X, Full_1 L Δ X → normalized_place_data L Δ X
def modular_matrix_condition : Prop := LieFactorIsomorphism fun L L' => ∀ χ X, GeneratedDegreeBound χ L → GeneratedDegreeBound χ L' → normalized_place_data (L.pol_100 L') ⊤ X → complex_polynomial_family_condition L L' X
def valuation_extension_condition_17 : Prop := One fun L => ∀ χ X, GeneratedDegreeBound χ L → normalized_place_data (L.pol_100 L) ⊤ X → coefficient_degree_condition L X
def rational_box_arithmetic_condition : Prop := One fun L => ∀ c X, L.j * L.j = -1 → normalized_place_data (L.pol_100 (L.disjoint_average_norm_dist_bounds c)) ⊥ X → Gal_100 L c X
def parabolic_automorphism_condition : Prop := One fun {Γ ι} _ _ _ L => ∀ X, (∀ L₁ : DerivationEmbeddingInvariance Γ ι, bounded_trace_orthogonal_approximation L₁ L → OrderedFamilyIso L L₁ ⊤ X) → Sub L X
def is_nonsingular_modulo : Prop := One fun {_ ι} _ _ _ L => ∀ X, Sub (L.pow ι) X → labelled_configuration_relation L X

def modular_matrix_property_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ), Q.PosDef → ∃ (γ : GL ι ℤ) (w : ι → ℝ),
  DifferentialHeightData (1 / (card ι + 1).factorial) ((local_parameter ℝ γ.1)ᵀ * Q * local_parameter ℝ γ.1) w
def modular_residue_matrix_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R N : ℕ) (c : ℝ) (Q : Matrix ι ι ℝ) (w : ι → ℝ)
  (U : AddSubgroup (Matrix ι ι ℤ)), ContainsSpecialLinear_1 R → card ι ≤ R → 0 < c → c⁻¹ ≤ R → DifferentialHeightData c Q w → SplitLieQuotient Q U → Proj U N →
    projective_point_field_condition (exists_uniform_valuation_bound_of_is_algebraic 12 R N) (U : Set (Matrix ι ι ℤ))
def valuation_reduction_principle : Prop := One fun {Γ ι} _ _ _ L => ∀ χ, GeneratedDegreeBound χ L → ∃ (γ : GL ι ℤ) (L₁ : DerivationEmbeddingInvariance Γ ι) (E : _) (w : _),
  γ.1 ∈ Hom L₁ L ⊤ ∧ γ⁻¹.1 ∈ Hom L L₁ ⊤ ∧ PositiveTraceInvolution χ L₁ E ∧ DifferentialHeightData (1 / (card ι + 1).factorial) (L₁.jᵀ * local_parameter ℝ E) w
def number_field_absolute_value_condition_17 : Prop := LieFactorIsomorphism fun {_ ι κ} _ _ _ _ _ L L' => ∀ (R N : ℕ) (c : ℝ) χ E E' w w' Δ, ContainsSpecialLinear_1 R → card ι + card κ ≤ R →
  0 < c → c⁻¹ ≤ R → PositiveTraceInvolution χ L E → PositiveTraceInvolution χ L' E' → DifferentialHeightData c (L.jᵀ * local_parameter ℝ E) w → DifferentialHeightData c (L'.jᵀ * local_parameter ℝ E') w' →
    Proj (Hom (L.pol_100 L') (L.pol_100 L') Δ) N → projective_point_field_condition (exists_uniform_valuation_bound_of_is_algebraic 12 R N) (Hom L L' Δ : Set (Matrix κ ι ℤ))
def product_locus_dimension_bound_1 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (R X : ℕ)
  (U : AddSubgroup (Matrix κ ι ℤ)), ContainsSpecialLinear_1 R → card ι + card κ ≤ R → projective_point_field_condition X (U : Set (Matrix κ ι ℤ)) →
    (∃ a ∈ U, ∃ δ, point_set_degree_condition a δ) → ∃ a ∈ U, ∃ δ ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X, ∃ a' : Matrix ι κ ℤ, 0 < δ ∧ a' * a = δ • 1 ∧
      ∀ i j, |a i j| ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X ∧ |a' j i| ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X
def square_corner_polynomial_hypothesis : Prop := LieFactorIsomorphism fun {_ ι κ} _ _ _ _ _ L L' => ∀ R X χ Δ, ContainsSpecialLinear_1 R → card ι + card κ ≤ R → GeneratedDegreeBound χ L → GeneratedDegreeBound χ L' →
  Full_1 (L.pol_100 L') Δ X → OrderedFamilyIso L L' Δ (exists_uniform_valuation_bound_of_is_algebraic 16 R X)
def eliminant_differential_continuity_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (Q : Matrix ι ι ℝ) (O : Subring (Matrix ι ι ℤ)),
  ContainsSpecialLinear_1 R → card ι ≤ R → Q.PosDef → SplitLieQuotient Q O.toAddSubgroup → projective_point_field_condition X (O : Set (Matrix ι ι ℤ)) → Order (exists_uniform_valuation_bound_of_is_algebraic 2 R X) O
def even_theta_compatibility : Prop := One fun {_ ι} _ _ _ L => ∀ R X χ Δ, ContainsSpecialLinear_1 R → card ι ≤ R → GeneratedDegreeBound χ L → Full_1 L Δ X → valuation_neighborhood_condition L Δ (exists_uniform_valuation_bound_of_is_algebraic 16 R X)
def intermediate_field_valuation_extension_property : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ), ContainsSpecialLinear_1 R → card ι ≤ R →
  {O : Subring (Matrix ι ι ℤ) | projective_point_field_condition X (O : Set (Matrix ι ι ℤ)) ∧ IsSaturated_1 O.toAddSubgroup}.encard ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X ∧
    {x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ | ApproximateRootTranslations X x}.encard ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X
def field_valuation_condition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P : Matrix (Fin g) ι ℂ) j j₁ (γ : GL ι ℤ), Dua_100 Λ P j →
  local_parameter ℝ γ.1 * j₁ = j * local_parameter ℝ γ.1 → Dua_100 Λ (P * local_parameter ℂ γ.1) j₁
def finite_fiber_closure : Prop := (∀ a b c R X Y, ContainsSpecialLinear_1 R → a < c → b < c → X ≤ exists_uniform_valuation_bound_of_is_algebraic b R Y → exists_uniform_valuation_bound_of_is_algebraic a R X ≤ exists_uniform_valuation_bound_of_is_algebraic c R Y) ∧
  (∀ a R X, ContainsSpecialLinear_1 R → X ≤ exists_uniform_valuation_bound_of_is_algebraic a R X ∧ exists_uniform_valuation_bound_of_is_algebraic a (PolynomialMatrix_4.E 1 R) X = exists_uniform_valuation_bound_of_is_algebraic (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X ∧ X ^ n ≤ exists_uniform_valuation_bound_of_is_algebraic 1 R X ∧ (PolynomialMatrix_4.E 1 R * X * (PolynomialMatrix_4.E 1 R * X)) ^ 2 ≤ exists_uniform_valuation_bound_of_is_algebraic 2 R X) ∧
  ∀ g, ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → exists_uniform_valuation_bound_of_is_algebraic 99 R d ≤ bound g d

def absolute_value_extension_condition_4 : Prop := ∀ h R (k : Equ_100) (τ : WittCoordinateLift h), Sc h R → FiniteDimensional ℚ k → Over k τ →
  ∃ (γ : SiegelGeometry.GermExpressionBound h) (𝔥 : SiegelGeometry.Lie h), SiegelGeometry.Med_100 (1 / SiegelGeometry.N.dist_le_of_rare_residue_error h) (SiegelGeometry.arithmeticAction_1 γ.1 τ) ∧ SiegelGeometry.finite_place_chordal_distance_properties.lie_lift_compatible 𝔥 (SiegelGeometry.arithmeticAction_1 γ.1 τ) ∧
    MatrixSubmoduleGeometry.projective_point_field_condition (SiegelGeometry.finite_place_chordal_distance_properties.optional_place_transition 𝔥) (exists_uniform_valuation_bound_of_is_algebraic 16 R (finrank ℚ k))
def siegel_family_number_field_valuation_condition : Prop := ∀ h R X (τ : WittCoordinateLift h) (U : Submodule ℚ (upper_half_plane_relation h ℚ)), ContainsSpecialLinear_1 R → 4 * h ≤ R → τ ∈ exi_130 h →
  (∀ z ∈ U, SiegelGeometry.PlaceSpecialization z ∧ complex_of_rooted_direction_system τ * SiegelGeometry.toR z = SiegelGeometry.toR z * complex_of_rooted_direction_system τ) → MatrixSubmoduleGeometry.projective_point_field_condition (U : Set (upper_half_plane_relation h ℚ)) (X : ℕ) →
    MatrixSubmoduleGeometry.projective_point_field_condition {z | z ∈ U ∧ (complex_of_rooted_direction_system τ * SiegelGeometry.toR z).trace = 0} (exists_uniform_valuation_bound_of_is_algebraic 5 R X)
def finite_index_condition : Prop := ∀ h R X (τ : WittCoordinateLift h) 𝔥, ContainsSpecialLinear_1 R → 4 * h ≤ R → SiegelGeometry.finite_place_chordal_distance_properties.lie_lift_compatible 𝔥 τ → MatrixSubmoduleGeometry.projective_point_field_condition (SiegelGeometry.finite_place_chordal_distance_properties.optional_place_transition 𝔥) (X : ℕ) →
  MatrixSubmoduleGeometry.projective_point_field_condition (SiegelGeometry.finite_place_chordal_distance_properties.optional_place_transition (SiegelGeometry.subobject_of_weighted_submodule τ)) (exists_uniform_valuation_bound_of_is_algebraic 9 R X)
def modular_matrix_condition_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : WittCoordinateLift h) (j : Matrix ι ι ℝ), ContainsSpecialLinear_1 R → 4 * h ≤ R →
  padic_presentation_condition j τ → τ ∈ exi_130 h → (∀ γ : SiegelGeometry.GermExpressionBound h, padic_presentation_condition j (SiegelGeometry.arithmeticAction_1 γ.1 τ)) ∧ (Core τ X → ∃ N ≤ exists_uniform_valuation_bound_of_is_algebraic 4 R X,
    Proj (Hom (.theta_relations_of_matrix j) (.theta_relations_of_matrix j) ⊥) N ∧
      Proj (Hom ((DerivationEmbeddingInvariance.theta_relations_of_matrix j).pol_100 (.theta_relations_of_matrix (-complex_of_rooted_direction_system τ))) ((DerivationEmbeddingInvariance.theta_relations_of_matrix j).pol_100 (.theta_relations_of_matrix (-complex_of_rooted_direction_system τ))) ⊥) N)
def modular_matrix_condition_7 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (j : Matrix ι ι ℝ)
  (j' : Matrix κ κ ℝ) (a : Matrix κ ι ℤ) (a' : Matrix ι κ ℤ) (δ : ℕ), 0 < δ → a' * a = δ • 1 →
    local_parameter ℝ a * j = j' * local_parameter ℝ a → ∀ y, y ∈ congruence_orbit_bound j ↔ ∃ x ∈ congruence_orbit_bound j', y = local_parameter ℚ a' * x * local_parameter ℚ a
def modular_matrix_hypothesis : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : WittCoordinateLift h) (j : Matrix ι ι ℝ), Sc h R →
  padic_presentation_condition j τ → Core τ X → ExtendedDifferentialHypotheses j (exists_uniform_valuation_bound_of_is_algebraic 24 R X)

def residue_matrix_condition : Prop := ∀ (k : Equ_100) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) ι)
  (L' : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) κ), CompatibleLevelCorrespondences k L → CompatibleLevelCorrespondences k L' → CompatibleLevelCorrespondences k (L.pol_100 L')
def residue_matrix_property : Prop := ∀ (k : Equ_100) (ι : Type) [Fintype ι] [DecidableEq ι] (L : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) ι) c, theta_endomorphism_condition c → CompatibleLevelCorrespondences k L →
  CompatibleLevelCorrespondences k (L.disjoint_average_norm_dist_bounds c)
def residue_matrix_hypothesis : Prop := ∀ (k : Equ_100) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) ι),
  (∀ L' : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) κ, bounded_trace_orthogonal_approximation L' L → CompatibleLevelCorrespondences k L → CompatibleLevelCorrespondences k L') ∧ (CompatibleLevelCorrespondences k L → CompatibleLevelCorrespondences k (L.pow κ))
def ideal_factorization_condition_1 : Prop := ∀ (k : Equ_100) (ι : Type) [Fintype ι] [DecidableEq ι] (L : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) ι), CompatibleLevelCorrespondences k L →
  ∃ τ : WittCoordinateLift (4 * card ι), Over k τ ∧ padic_presentation_condition L.j τ
def power_series_valuation_hypothesis : Prop := ∀ k₁ k₂ : Equ_100, FiniteDimensional ℚ k₁ → FiniteDimensional ℚ k₂ → ∃ k : Equ_100, k₁ ≤ k ∧ k₂ ≤ k ∧
  FiniteDimensional ℚ k ∧ finrank ℚ k ≤ (finrank ℚ k₁ * finrank ℚ k₂) ^ 2 ∧ ∃ c : ThetaLevelHypotheses k →* ThetaLevelHypotheses k, theta_endomorphism_condition c

def filtration_even_theta_condition : Prop := LieFactorIsomorphism fun {Γ ι κ} _ _ _ _ _ L L' => ∀ (g R : ℕ) (k : Equ_100) (r : ThetaLevelHypotheses k →* Γ) c χ, card ι ≤ 2 * g →
  card κ ≤ 2 * g → Sc (32 * (g + 1) ^ 2) R → FiniteDimensional ℚ k → theta_endomorphism_condition c → Num_100 k r χ L → Num_100 k r χ L' →
    lie_subspace_compatible L L' → lie_subspace_compatible L' L → EquivariantLevelComparison L L' r c (exists_uniform_valuation_bound_of_is_algebraic 60 R (finrank ℚ k))

end TorsionPoints_1
