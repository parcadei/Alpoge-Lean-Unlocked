import P.NormalizedWeightCoordinates_M71329

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.U
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix MvPolynomial
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
open differentiable_function_integral_estimate (theta_family_bound)
open SiegelGeometry.F (exists_valuation_comparison_family)

section
variable {D E : IsHypersurfacePresentation} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n) {κ : Type}
def block_diagonal_adjoint {R : Type} (p : Fin j → complex_coordinate_condition D.n R) : complex_coordinate_condition E.n R := fun k => p (e.symm k).1 (e.symm k).2
def TupleClosureAxioms : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (block_diagonal_adjoint e x) *ᵥ block_diagonal_adjoint e y = block_diagonal_adjoint e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, block_diagonal_adjoint e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = block_diagonal_adjoint e fun _ => D.y₀
def exists_combined_theta_data (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (z : complex_coordinate_condition E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
variable (D) (θ : complex_coordinate_condition D.n ℝ → κ → ℂ)
abbrev valuation_tuple_equivalent (W : Set (complex_coordinate_condition D.n ℝ)) : Prop := SiegelGeometry.F.matrix_domain_condition D.X (exists_valuation_comparison_family θ) W
abbrev mollify_support_and_fderiv (W : Set (complex_coordinate_condition D.n ℝ)) : ℕ := SiegelGeometry.F.dim D.X (exists_valuation_comparison_family θ) W
abbrev transfer_definable_iff_from_distinguished_model (W : Set (complex_coordinate_condition D.n ℝ)) : ℤ := SiegelGeometry.F.local_derivation_defect D.X (exists_valuation_comparison_family θ) D.is_subalgebra_orbit_image W
def locus_degree_bound (d : ℕ) (V : Set (complex_coordinate_condition D.n ℝ)) : Prop := ∃ Θ : MvPolynomial κ ℂ, CommonFormallyEtaleHypersurfaceChart Set.univ d Θ ∧
  (∃ y ∈ V, eval (θ y) Θ ≠ 0) ∧ ∀ W, valuation_tuple_equivalent D θ W → W ⊆ V → transfer_definable_iff_from_distinguished_model D θ W < transfer_definable_iff_from_distinguished_model D θ V → ∀ y ∈ W, eval (θ y) Θ = 0
def polynomial_vanishing_on_lower_defect_sets (f : ℕ → ℕ) : Prop := ∀ d V, valuation_tuple_equivalent D θ V → theta_family_bound θ (mollify_support_and_fderiv D θ V) d V → locus_degree_bound D θ (f d) V
end
def bounded_ideal_neighborhood : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
def exists_bounded_conjugate_cocharacter (n d : ℕ) : ℕ := n * (d + 1) ^ (n + 1)
def DifferentialWeierstrassCoordinates (P : ∀ (D E : IsHypersurfacePresentation) (j : ℕ) (_ : Fin j × Fin D.n ≃ Fin E.n) (_ : D.LevelIndexedCoordinateFamily), Prop) : Prop :=
  ∀ D E j e C, TupleClosureAxioms e → P D E j e C

def auxiliary_coefficient_polynomial : Prop := ∀ (D : IsHypersurfacePresentation) j, ∃ (E : IsHypersurfacePresentation) (e : Fin j × Fin D.n ≃ Fin E.n), TupleClosureAxioms e ∧ ∀ R, HeightGrowthBounds D R → j ≤ R → HeightGrowthBounds E (R * R)
def combined_theta_image_and_orbit_condition : Prop := DifferentialWeierstrassCoordinates fun D E _ e C => (∃ 𝒯, SiegelGeometry.F.ProjectiveImageCriterion E.X (exists_combined_theta_data e (C.θ 3)) 𝒯) ∧ SiegelGeometry.F.ideal_locus_condition (exists_combined_theta_data e (C.θ 3)) SiegelGeometry.F.Alg_100 E.X ∧
  (∀ W, fib_100.SubspaceDivisorData E 3 W ↔ SiegelGeometry.F.Closed_1 E.X (exists_valuation_comparison_family (exists_combined_theta_data e (C.θ 3))) W) ∧
  ∀ p q, block_diagonal_adjoint e q ∈ mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul 3) {block_diagonal_adjoint e p} ↔ ∀ i, q i ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {p i}
def SubobjectUltraproduct : Prop := DifferentialWeierstrassCoordinates fun D E j e _ => ∀ U y₀ (p : Fin j → complex_coordinate_condition D.n ℝ), D.lie_subspace_compatible U y₀ → (∀ i, p i ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₀) →
  E.sd (block_diagonal_adjoint e p) ≤ D.n + ∑ i, Module.finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.subobject_of_weighted_submodule (p i)) (p i))
def polynomial_identity_condition_5 : Prop := DifferentialWeierstrassCoordinates fun D E j e C => ∀ V (p : Fin j → complex_coordinate_condition D.n ℝ) (k : ℕ), valuation_tuple_equivalent D (C.θ 3) V → (∀ i, p i ∈ V) →
  (∀ U y, D.lie_subspace_compatible U y → V ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y) → k ≤ D.dyadic_quadratic_valuation_bound U y) →
  (∀ q : Fin j → complex_coordinate_condition D.n ℝ, (∀ i, q i ∈ V) → block_diagonal_adjoint e q ∈ E.witt_lift_neighborhood (block_diagonal_adjoint e p)) → j * k ≤ E.sd (block_diagonal_adjoint e p)
def product_locus_dimension_bound_1 : Prop := DifferentialWeierstrassCoordinates fun D E j e C => ∀ (W : Fin j → Set (complex_coordinate_condition D.n ℝ)) (K : Subfield ℂ), Countable K → IsAlgClosed K →
  (∀ i, valuation_tuple_equivalent D (C.θ 3) (W i)) → ∃ p : Fin j → complex_coordinate_condition D.n ℝ, (∀ i, p i ∈ W i ∧ W i ⊆ SiegelGeometry.F.exists_column_choice_for_det_product D.X (C.θ 3) K (p i)) ∧
    (∀ q : Fin j → complex_coordinate_condition D.n ℝ, (∀ i, q i ∈ W i) → block_diagonal_adjoint e q ∈ SiegelGeometry.F.exists_column_choice_for_det_product E.X (exists_combined_theta_data e (C.θ 3)) K (block_diagonal_adjoint e p)) ∧
    ∑ i, mollify_support_and_fderiv D (C.θ 3) (W i) ≤ mollify_support_and_fderiv E (exists_combined_theta_data e (C.θ 3)) (SiegelGeometry.F.exists_column_choice_for_det_product E.X (exists_combined_theta_data e (C.θ 3)) K (block_diagonal_adjoint e p))
def polynomial_identity_condition_1 : Prop := ∀ (κ : Type) [Fintype κ] v d j R, ContainsSpecialLinear_1 R → Fintype.card κ ≤ R → d ≤ R → j ≤ R →
  ∀ c : Fin (exists_bounded_conjugate_cocharacter (Fintype.card κ) d + j * v + 2) → Fin j → κ, ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ CommonFormallyEtaleHypersurfaceChart bounded_ideal_neighborhood (A 1 R) P ∧
    ∀ (B : Type) (X : Set B) (θ : B → κ → ℂ) 𝒯 V, SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯 → SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) V → SiegelGeometry.F.dim X (exists_valuation_comparison_family θ) V = v →
      theta_family_bound θ v d V → ∀ p : Fin j → B, (∀ i, p i ∈ V) → eval (fun l => ∏ i, θ (p i) (c l i)) P = 0
def arithmetic_family_specialization_condition : Prop := DifferentialWeierstrassCoordinates fun D E j e C => ∀ μ R V Z, ContainsSpecialLinear_1 R → C.r 3 ^ j ≤ R → μ + D.n < j → valuation_tuple_equivalent D (C.θ 3) V →
  SiegelGeometry.F.Closed_1 E.X (exists_valuation_comparison_family (exists_combined_theta_data e (C.θ 3))) Z → (∀ q : Fin j → complex_coordinate_condition D.n ℝ, (∀ i, q i ∈ V) → block_diagonal_adjoint e q ∈ Z) →
  (∀ W ⊆ Z, valuation_tuple_equivalent E (exists_combined_theta_data e (C.θ 3)) W → mollify_support_and_fderiv E (exists_combined_theta_data e (C.θ 3)) W ≤ μ + j * mollify_support_and_fderiv D (C.θ 3) V) →
  complex_coordinate_control E (exists_combined_theta_data e (C.θ 3)) Set.univ R Z → locus_degree_bound D (C.θ 3) (A 1 R) V
def arithmetic_family_polynomial_lifting : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) b f, ContainsSpecialLinear_1 b → C.r 3 ≤ b → theta_family_bound (C.θ 3) (mollify_support_and_fderiv D (C.θ 3) D.X) b D.X → Monotone f →
  (∀ x, A 1 x ≤ f x) → polynomial_vanishing_on_lower_defect_sets D (C.θ 3) f → ∀ δ V, is_relative_polynomial_zero_locus D.X (C.θ 3) Set.univ δ V →
    complex_coordinate_control D (C.θ 3) Set.univ (f^[3 * b + 9] (δ + b) : ℕ) V
def paired_indices_of_signed_level_realization : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) b (c : ℕ → ℕ), ContainsSpecialLinear_1 b → D.n ≤ b → C.r 3 ≤ b → (∃ k ≤ b, analytic_matrix_data.AnalyticParametrization 3 k (C.θ 3)) → Monotone c →
  (∀ δ V, is_relative_polynomial_zero_locus D.X (C.θ 3) Set.univ δ V → complex_coordinate_control D (C.θ 3) Set.univ (c δ) V) → ∀ J ∈ homogeneous_system_of_integral_extension D.L, D.y₀ ∈ prime_quotient_substitution_relations D.L J →
  ∀ Γ, sta_100 D.L J Γ b → uniform_genus_bound D.L J Γ fun δ => A 1 (c (A 1 (δ + b)) + b)
def exists_bounded_graded_analytic_family : Prop := matrix_differential_hypothesis_1 → ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), ∃ f, Monotone f ∧ (∀ x, A 1 x ≤ f x) ∧ polynomial_vanishing_on_lower_defect_sets D (C.θ 3) f
def polynomial_substitution_condition_25 : Prop := auxiliary_coefficient_polynomial → combined_theta_image_and_orbit_condition → polynomial_identity_condition_1 → arithmetic_family_specialization_condition → exists_bounded_graded_analytic_family
def zilber_pink_height_condition : Prop := exists_bounded_graded_analytic_family → arithmetic_family_polynomial_lifting → paired_indices_of_signed_level_realization → matrix_differential_hypothesis_1 → zilber_pink_height_condition_2
def polynomial_height_hypothesis_3 : Prop := ∀ F S, AffineRelationSystem F S → ∀ D R, HeightGrowthBounds D R → polynomial_vanishing_on_lower_defect_sets D ((S.C D).θ 3) fun d => mem_succ_of_bounded_iteration F (d + R)
def polynomial_substitution_criterion_1 : Prop := auxiliary_coefficient_polynomial → combined_theta_image_and_orbit_condition → polynomial_identity_condition_1 → arithmetic_family_specialization_condition → theta_relations_field_condition → polynomial_coefficient_condition_10 → polynomial_height_hypothesis_3
def polynomial_filtration_condition_2 : Prop := polynomial_height_hypothesis_3 → arithmetic_family_polynomial_lifting → paired_indices_of_signed_level_realization → ∀ F S, AffineRelationSystem F S → genus_bound_core_condition

end PolynomialMethods.U
