import P.ExistsValuationAdaptedCoordinates_M37040
import P.IntegralSubsetMonomials_M04125
import P.LogFieldHeightLeFieldTerm_M65108

noncomputable section
namespace w_arith.IntegralPoints_1.AllDegrees_1
open NumberField Polynomial Ari_102 IsDedekindDomain Module
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open D (aeval_section_eq_inv_smul)
open translated_modular_norm (lie_hom_of_commutator)
open AllDegreesForm_1 (logarithmic_field_height log_residue_norm arithmetic_polynomial_bound_condition_1)
open PlaneModel_1 (Alg_100 FixedPairDecomposition value_1)

def prime_support_weight {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def ProjectiveImageCriterion : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  Data_1 a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → aeval_section_eq_inv_smul G t s = 0 →
  ∃ (rational_matrix_algebra_extension_condition : (𝓞 F)[X][X]) (j : ℕ) (s' : F), ValuativeRankOneBounds a N rational_matrix_algebra_extension_condition ∧ Data_1 a N 0 (up rational_matrix_algebra_extension_condition) ∧
    Irreducible ((up rational_matrix_algebra_extension_condition).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    has_normalized_inverse_data rational_matrix_algebra_extension_condition (exists_valuation_adapted_coordinates a N 1 ^ 3 * (bivariate_height G + Real.log (l + 1) + logarithmic_field_height F)) ∧
    aeval_section_eq_inv_smul (up rational_matrix_algebra_extension_condition) (t + j) s' = 0 ∧ j ≤ finrank ℚ F ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def invariant_pair_family : Prop := ∀ (m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  logarithmic_field_height F + prime_support_weight S ≤ Y →
  ∃ x w u1 mem_subfield_of_algebraic_sequence m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + mem_subfield_of_algebraic_sequence * w ∧
    lie_hom_of_commutator x ≤ AbcStatement_1.ht t + 10 * m * Y ∧ m * lie_hom_of_commutator w ≤ AbcStatement_1.ht t + 10 * m * Y ∧ lie_hom_of_commutator u1 ≤ AbcStatement_1.ht t + 10 * m * Y ∧
    lie_hom_of_commutator mem_subfield_of_algebraic_sequence ≤ AbcStatement_1.ht t + 10 * m * Y ∧ lie_hom_of_commutator m0 ≤ 10 * m * Y ∧ AbcStatement_1.ht t - 1 ≤ log_residue_norm x

def dedekind_field_condition_48 : Prop := ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, lie_hom_of_commutator (A.coeff j) ≤ L) → (∀ j, lie_hom_of_commutator (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ lie_hom_of_commutator E ≤ 50 * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def irreducible_reduction_exception_bound : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (rational_matrix_algebra_extension_condition : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → ValuativeRankOneBounds a N rational_matrix_algebra_extension_condition → has_normalized_inverse_data rational_matrix_algebra_extension_condition Λ →
  Irreducible ((up rational_matrix_algebra_extension_condition).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ lie_hom_of_commutator E ≤ exists_valuation_adapted_coordinates a N 1 ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* padic_matrix_set_transform p),
    φ E ≠ 0 → N < p → Irreducible (rational_matrix_algebra_extension_condition.map (mapRingHom φ))

def iterated_derivative_bound : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (rational_matrix_algebra_extension_condition : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), ValuativeRankOneBounds a N rational_matrix_algebra_extension_condition → Data_1 a N l (up rational_matrix_algebra_extension_condition) →
  Irreducible ((up rational_matrix_algebra_extension_condition).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → has_normalized_inverse_data rational_matrix_algebra_extension_condition Λ → Real.log (l + 1) ≤ Λ →
  lie_hom_of_commutator m0 ≤ Λ → lie_hom_of_commutator (z 0) ≤ L → 2 * N * lie_hom_of_commutator (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (isi_100 (up rational_matrix_algebra_extension_condition) (derivative (up rational_matrix_algebra_extension_condition))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (lie_representation_of_adjoint_generation a N rational_matrix_algebra_extension_condition m0 q) = 0) →
  ∃ M : 𝓞 F, M ≠ 0 ∧ lie_hom_of_commutator M ≤ exists_valuation_adapted_coordinates a N 1 ^ 12 * (1 + Λ) + exists_valuation_adapted_coordinates a N 1 * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), IsUnit (σ M) → N < p →
      Num_100 a N l p (rational_matrix_algebra_extension_condition.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def weighted_submodule_criterion : Prop := ∀ (a N l Q : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F) (T : ℝ), 0 ≤ T →
    (∀ J, T ≤ J → arithmetic_polynomial_bound_condition_1 F (Fin 5) (Fin 2) 2 1 (polynomial_degree_bound_1 a N) Q J) → Data_1 a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → aeval_section_eq_inv_smul G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    AbcStatement_1.ht t ≤ exists_valuation_adapted_coordinates a N 1 ^ 18 * (Q + 1) * (bivariate_height G + Real.log (l + 1) + logarithmic_field_height F + prime_support_weight S) + T

def intermediate_number_field_condition_2 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Alg_100) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra Alg_100 Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, AbcStatement_1.ht (G.coeff m) ≤ H) →
    FieldTuple (MvPolynomial.map i G) x y →
    ∃ (M : PlaneModel_1.ProjectiveImageCriterion K δ ((δ + 2) ^ 22 * (H + logarithmic_field_height K))) (C : FixedPairDecomposition Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧
      a₀ ≠ 0 ∧ lie_hom_of_commutator a₀ ≤ (δ + 2) ^ 22 * (H + logarithmic_field_height K) ∧ C.t = x - κ * y ∧
      M.DifferentialCoordinateSystem i C (algebraMap Alg_100 Ω (i a₀) * y) ∧ conjugate_point_condition M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → value_1 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def siegel_of_weighted_submodule_criterion : Prop := PlaneModel_1.placewise_absolute_value_bound → PlaneModel_1.tower_height_condition → PlaneModel_1.height_le_or_exists_specialized_root → intermediate_number_field_condition_2 →
  number_field_extension_condition → power_monomial_condition → weighted_submodule_criterion → uniform_coordinate_bound → Siegel_1

end w_arith.IntegralPoints_1.AllDegrees_1
