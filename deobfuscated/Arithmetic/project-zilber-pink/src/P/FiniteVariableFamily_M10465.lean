import P.BoundedCoefficientFamily_M75164

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation NumberField
abbrev Equ_100 := IntermediateField ℚ ℂ
variable (D : IsHypersurfacePresentation) {κ : Type} [Fintype κ]

def theta_family_height (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) (y : complex_coordinate_condition D.n ℝ) : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖θ y i‖ / ‖θ y‖
def aeval_preserves_congruence (α : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) : complex_coordinate_condition D.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def BoundedPolynomialData (q : ℕ) (α : transform_compatible D.n ℚ) : Prop := D.OrderedFamilyIso D α ∧ ∀ i j, (α i j).den ∣ q

def FiniteVariableFamily (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ (k : ℕ) (B₀ : DifferentialGeneratingSystem D.L D.y₀), 0 < k ∧ IntegralDifferentialBasis D.L D.y₀ D.y₀ B₀ ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X,
  ∀ g : transform_compatible (mollify_support_and_fderiv D.L D.y₀) ℂ, γ.1.map (Int.cast : ℤ → ℂ) * (D.e2 (D.co D.y₀ y) * of B₀) =
    D.e2 (D.co D.y₀ (arithmeticAction_1 γ y)) * of B₀ * g → (S.C D).θ 3 (arithmeticAction_1 γ y) = g.det ^ k • (S.C D).θ 3 y
def polynomial_condition_over_number_field : Prop := ∀ (D : IsHypersurfacePresentation) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ m : ℕ,
  ∃ (q : ℕ) (c : ℝ), 0 < q ∧ 0 < c ∧ ∀ y ∈ D.X, ∃ α, BoundedPolynomialData D q α ∧ c * theta_family_height D θ 𝒯 y ≤ theta_family_height D θ 𝒯 (aeval_preserves_congruence D α y) ^ m
def simultaneous_vanishing_test : Prop := indexed_box_principle fun D _ _ _ θ => ∀ W, SiegelGeometry.F.matrix_domain_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) W → ∃ U y, ∃ B ⊆ W, y ∈ B ∧ D.ultrafilter_bounded U y ∧
  B ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y ∧ (∀ f ∈ SiegelGeometry.F.exists_valuation_comparison_family θ, (∀ x ∈ B, f x = 0) → ∀ x ∈ W, f x = 0) ∧ ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, eval (D.co D.y₀ x) P = 0

def large_prime_divisor_of_bounded_eval : Prop := ∀ f : Polynomial ℤ, f.Monic → 0 < f.natDegree → (f.map (Int.castRingHom ℚ)).Separable → ∃ c : ℕ,
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l : ℕ) (a : ℤ), l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧
    |a| ≤ Z ^ c ∧ f.eval a ≠ 0 ∧ (l : ℤ) ∣ f.eval a
def valuation_extension_hypothesis_7 : Prop := ∀ (σ A : Type) [Fintype σ] [DecidableEq σ] [CommRing A] (T : σ → A) (d : σ → Derivation ℤ A A) (𝔞 : Ideal A)
  (P : MvPolynomial σ ℤ) (ν : σ →₀ ℕ), (∀ i j, d i (T j) = if i = j then 1 else 0) → (∀ i, ∀ a ∈ 𝔞, d i a ∈ 𝔞) →
  aeval T P ∈ 𝔞 → ν.degree = P.totalDegree → (((∏ i, (ν i).factorial : ℕ) * P.coeff ν : ℤ) : A) ∈ 𝔞
def exists_pair_with_linear_pullback : Prop := ∀ (h : ℕ → ℝ) (H a b C : ℝ) (i J : ℕ), 0 < J → 0 ≤ C → -a ≤ h 0 → h (J * i) ≤ b →
  (∀ j < J, H ≤ C * (h ((j + 1) * i) - h (j * i))) → H ≤ C * (a + b) / J

variable {D} (C : D.LevelIndexedCoordinateFamily)
def stabilizer_lift_compatibility (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (transform_compatible D.n ℚ)),
  l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ (∀ α ∈ 𝒜, BoundedPolynomialData D q α ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, α * γ.1.map Int.cast ∈ 𝒜) ∧
  (∀ γ ∈ D.norm_kronecker_eq_mul 3, (∀ α ∈ 𝒜, ∃ δ ∈ D.norm_kronecker_eq_mul 3, α * γ.1.map Int.cast = δ.1.map Int.cast * α) → ConjugatePeriodLattice l γ.1 1) ∧
  ∀ y ∈ D.X, ∀ i, ∃ (w : Fin ((S.C D).r 3) → ℕ) (e : ℕ) (P : Fin (e + 1) → MvPolynomial (Fin ((S.C D).r 3)) ℤ),
    (∀ j, w j ≤ Z ^ c) ∧ e ≤ Z ^ c ∧ (∀ j, (P j).IsHomogeneous (Z ^ c) ∧ ∀ ν, |(P j).coeff ν| ≤ 2 ^ Z ^ c) ∧
    aeval ((S.C D).θ 3 y) (P (Fin.last e)) ≠ 0 ∧ ∀ α ∈ 𝒜, ∀ x ∈ D.X, ∑ j : Fin (e + 1), aeval ((S.C D).θ 3 x) (P j) *
      (S.C D).θ 3 (aeval_preserves_congruence D α x) i ^ (j : ℕ) * (∑ a, w a * (S.C D).θ 3 (aeval_preserves_congruence D α x) a) ^ (e - j) = 0
def CoprimeTripleSequence (y : complex_coordinate_condition D.n ℝ) (O : ValuationSubring ℂ) : Prop := ∃ c₀, (∀ i, C.θ 3 y i / C.θ 3 y c₀ ∈ O) ∧ C.θ 3 y c₀ ≠ 0 ∧
  ∀ T ∈ C.𝒯 3, O.valuation (∏ i ∈ T, C.θ 3 y i / C.θ 3 y c₀) < 1
def measure_regular_on (k : Equ_100) [NumberField k] (y : complex_coordinate_condition D.n ℝ) (R : ℝ) : Prop := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧
  ((p : ℤ) ∣ discr k ∨ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ CoprimeTripleSequence C y O)) → ∑ p ∈ s, Real.log p ≤ R
def GeneralPosition_1 (k : Equ_100) (y : complex_coordinate_condition D.n ℝ) : Prop := C.GeneratedFunctionAlgebra k y ∧ ∀ k', C.GeneratedFunctionAlgebra k' y → k ≤ k'
def even_theta_relations_valuation_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y (k : Equ_100) [NumberField k] (R : ℝ), (S.C D).GeneratedFunctionAlgebra k y → measure_regular_on (S.C D) k y R →
  (S.C D).arithmetic_point_condition k y ((Module.finrank ℚ k + 2) ^ c * (R + 1))
def theta_bounded_subalgebra_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ y (k : Equ_100) [NumberField k] (N : ℕ) (η A : ℝ), GeneralPosition_1 (S.C D) k y → D.BoundedCoefficientFamily y N →
  (S.C D).arithmetic_point_condition k y η → Module.finrank ℚ k + Real.log (3 * N) + 2 ≤ A → measure_regular_on (S.C D) k y (η / A + A ^ c) ∨
    ∃ (U : RootCorootAxioms D.n) (X : ℕ), U ≠ ⊥ ∧ D.ultrafilter_bounded U y ∧ U ≤ D.subobject_of_weighted_submodule y ∧ D.subalgebra_compatibility U X ∧ (X : ℝ) ≤ A ^ c
def stabilizer_lift_compatibility_of_local_data : Prop := valuation_reduction_principle → analytic_differentiability_condition_2 → bounded_relation_of_valuation_cover → galois_level_hom_compatibility → simultaneous_vanishing_test → large_prime_divisor_of_bounded_eval → ∀ S, FiniteVariableFamily S → stabilizer_lift_compatibility S
def theta_valuation_of_finite_variable_family : Prop := valuation_reduction_principle → analytic_differentiability_condition_2 → bounded_relation_of_valuation_cover → alg_of_size_of_invariant_siegel_quot → galois_level_hom_compatibility → simultaneous_vanishing_test → polynomial_condition_over_number_field → valuation_extension_hypothesis_7 → exists_pair_with_linear_pullback → ∀ S, FiniteVariableFamily S → even_theta_relations_valuation_condition S
def theta_valuation_of_lie_and_matrix_hypotheses : Prop := valuation_reduction_principle → analytic_differentiability_condition_2 → unlikely_intersection_height_bound → bounded_relation_of_valuation_cover → local_approximation_bound → simultaneous_vanishing_test → galois_level_hom_compatibility → unlikely_intersection_height_bound_3 → valuation_extension_hypothesis_7 → ∀ S, stabilizer_lift_compatibility S → is_admissible_theta_system S → theta_bounded_subalgebra_condition S
def weighted_degree_of_theta_and_valuation_data : Prop := ∀ S, even_theta_relations_valuation_condition S → theta_bounded_subalgebra_condition S → weighted_degree_sequence_condition S
end finite_scale_index.H
