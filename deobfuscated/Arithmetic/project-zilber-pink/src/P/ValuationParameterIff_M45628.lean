import P.WeightedIrreducibilityBounds_M97843
import P.BoundedLatticePairs_M92253
import P.EquivariantDomainMap_M96860

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6
open finite_scale_index Matrix
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
theorem valuation_parameter_iff {σ K : Type} [Fintype σ] [Field K] {R : ℕ} {x : σ → K} : dependent_automorphy_entries K R x ↔ valuation_tuple_equivalent R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
variable (F : Sc)
def field_valuation_condition_2 : Prop := ∀ R (σ : Type) [Fintype σ] (S : Set (σ → ℂ)), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → (∀ x ∈ S, valuation_tuple_equivalent R x) →
  ∃ m ≤ F R, ∃ b : Module.Basis (Fin m) ℤ (Submodule.span ℤ S), ∀ i, valuation_tuple_equivalent (F R) (b i).1
def polynomial_relation_condition_16 : Prop := ∀ R n (U : RootCorootAxioms n), ContainsSpecialLinear_1 R → n ≤ R → (InvariantLieSubalgebra R U → fib_100.finite_index_span_condition U (F R)) ∧ (fib_100.finite_index_span_condition U R → InvariantLieSubalgebra R U)
def bounded_projection_section_decomposition : Prop := ∀ D R, HeightGrowthBounds D R → ∃ m ≤ D.n, ∃ (E : Fin m → IsHypersurfacePresentation) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, HeightGrowthBounds (E j) (F R) ∧ valuative_differential_condition (E j) ∧ IteratedIdealBounds (F R) (π j) ∧ IteratedIdealBounds (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ (∀ y ∈ D.X, ∑ j, aeval_eq_zero_iff_of_prime_relation (ι j * π j) y = y) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0
def analytic_regularity_1 : Prop := ∀ D 𝔱 R, HeightGrowthBounds D R → InvariantLieSubalgebra R 𝔱 → IntegralValuations.One D 𝔱 → ∃ ρ : IntegralValuations.ArithmeticProjectorData D 𝔱, (∀ i, valuation_tuple_equivalent (F R) (ρ.e i)) ∧ WeightedIrreducibilityBounds (F R) ρ.ω
def integral_matrix_witness_of_compatibility : Prop := ∀ D c 𝔱 U R, root_coordinate_condition_1 R D c 𝔱 → integral_matrix_polynomial_bound.root_coroot_compatibility c 𝔱 U → ∃ D₁ h_arg_2064 φ z, ValuationLinearAlgebra.IntegralMatrixWitness c 𝔱 U D₁ h_arg_2064 φ z ∧ HeightGrowthBounds D₁ (F R) ∧ InvariantLieSubalgebra (F R) h_arg_2064 ∧
  WeightedIrreducibilityBounds (F R) φ ∧ valuation_tuple_equivalent (F R) z
def integer_polynomial_root_and_separation_bounds : Prop := ∀ (D : IsHypersurfacePresentation) 𝔱 x R, EvenHeightInequalities R D.L → InvariantLieSubalgebra R 𝔱 → RankedValueSpace.root_coordinate_condition_2 D 𝔱 x → ∃ δ₀, has_prescribed_valuation_exponents.FilteredValuationUnit D 𝔱 δ₀ ∧ IteratedIdealBounds (F R) δ₀ ∧
  (∀ δ, RankedValueSpace.root_datum_compatible D 𝔱 δ → ∃ P : Polynomial ℚ, δ = Polynomial.aeval δ₀ P) ∧ ∃ P : Polynomial ℂ, D.complex_structure_intertwine x = Polynomial.aeval (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses δ₀) P
end PolynomialMethods.prime_finset_condition_6
