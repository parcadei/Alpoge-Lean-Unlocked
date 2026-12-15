import P.DerivationFinsetProd_M31363
import P.FiniteComparisonData_M80093

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4
open Matrix finite_scale_index finite_scale_index.RankedValueSpace NumberField
open finite_scale_index.multivariate_polynomial_analytic_hypothesis (Pad_200 polynomial_ideal_point_set_condition exists_monic_division_degree_bound pairing_condition_of_abs_det_le)
open finite_scale_index.MatrixReduction (ProjectiveBoxChart Num_100 EquivariantDomainMap)
def local_matrix_condition {D : IsHypersurfacePresentation} (p E : ℕ) (δ : transform_compatible D.n ℚ) : Prop :=
  (number_field_extension_condition_17 → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, polynomial_ideal_point_set_condition (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ True
def integral_root_sequence_condition {D : IsHypersurfacePresentation} (m p E : ℕ) (t : complex_coordinate_condition D.n ℤ) (γ : ℕ → transform_compatible D.n ℤ) (w : ℕ → matrix_transformation_group D.n) (𝔱 : RootCorootAxioms D.n) : Prop := 0 < m ∧
  ∀ (N : ℕ) (g : transform_compatible D.n ℚ), multivariate_polynomial_analytic_hypothesis.Ari_100 p N → D.Hom D g → g *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t → polynomial_ideal_point_set_condition N g → (∃ A, pairing_condition_of_abs_det_le (γ (N ^ 2)) * g = g * pairing_condition_of_abs_det_le A) →
    Set.encard {Λ : Set (transform_compatible D.n ℚ) | ∃ (s : transform_compatible D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ polynomial_ideal_point_set_condition d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : transform_compatible D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s ^ m * pairing_condition_of_abs_det_le (w (N ^ 2))⁻¹.1 * g * pairing_condition_of_abs_det_le A}} ≤ E
def root_coroot_sequence_condition {D : IsHypersurfacePresentation} (m p E : ℕ) (U : RootCorootAxioms D.n) (t : complex_coordinate_condition D.n ℤ) (y x : complex_coordinate_condition D.n ℝ) (γ : ℕ → transform_compatible D.n ℤ) (w : ℕ → matrix_transformation_group D.n) (𝔱 : RootCorootAxioms D.n) : Prop :=
  integral_root_sequence_condition m p E t γ w 𝔱 ∧ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y ∧ 𝔱 ≤ U ∧ (∀ M, multivariate_polynomial_analytic_hypothesis.Ari_100 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ U) ∧ True
def local_number_field_estimate (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
variable (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (R : ℕ)
section
variable (r₀ : ℕ) [Fact r₀.Prime]
def complex_height_condition (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : Pad_200 p) y γ, IntegralValuations_3.val_166 v → MatrixReduction.WeightedIrreducibilityBounds D r₀ y → ConjugatePeriodLattice r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → Num_100 (S.C D) v y →
    (S.C D).GaloisLevelCompatibility v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ exists_monic_division_degree_bound c p ∧ local_matrix_condition p (p ^ c') δ
def prime_parameter_1 (c c' m : ℕ) : Prop := 0 < c ∧
  ∀ y k η U (t : complex_coordinate_condition D.n ℤ) (B : ℕ), MatrixReduction.WeightedIrreducibilityBounds D r₀ y → (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → GeneralPosition_1 D U t y → D.subalgebra_compatibility U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : Pad_200 p) γ, IntegralValuations_3.val_166 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).GaloisLevelCompatibility v.σ y y γ → ConjugatePeriodLattice r₀ (γ r₀) 1 → EquivariantDomainMap r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, ProjectiveBoxChart (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ exists_monic_division_degree_bound c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        root_coroot_sequence_condition m p E U t y x γ w 𝔱
def LatticeSpanningWitness : Prop := (∃ c, ∃ c' ≤ R, ∃ ζ, is_dependent_over_set R ζ ∧ complex_height_condition S D r₀ c c' ζ) ∧
  (Lie.Isn_100 D.L → ∃ c, ∃ c' ≤ R, prime_parameter_1 S D r₀ c c' (local_number_field_estimate D.n))
end

end PolynomialMethods.ArithmeticPolynomial_4
