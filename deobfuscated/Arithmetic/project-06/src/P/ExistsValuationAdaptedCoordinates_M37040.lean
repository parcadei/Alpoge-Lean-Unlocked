import P.IsIntegralOfPrimeLocalTests_M79584

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 IsDedekindDomain
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open D (not_independent_of_single_generator witt_constant_coeff_1 self_pairing_eq_one_of_not_isomorphic aeval_section_eq_inv_smul)
open translated_modular_norm (lie_hom_of_commutator)

def exists_valuation_adapted_coordinates (a N d : ℕ) : ℝ := 30 * a * N ^ 2 * d

section
variable {F : Type} [Field F] [NumberField F]
def has_normalized_inverse_data (G : (𝓞 F)[X][X]) (Λ : ℝ) : Prop := ∀ i j, lie_hom_of_commutator ((G.coeff i).coeff j) ≤ Λ
abbrev up (G : (𝓞 F)[X][X]) : F[X][X] := G.map (mapRingHom (algebraMap (𝓞 F) F))
end

def ProjectiveImageCriterion : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  Module.finrank ℚ F = d → Data_1 a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  aeval_section_eq_inv_smul G t s = 0 →
  ∃ (rational_matrix_algebra_extension_condition : (𝓞 F)[X][X]) (l' j : ℕ) (s' : F), ValuativeRankOneBounds a N rational_matrix_algebra_extension_condition ∧ Data_1 a N l' (up rational_matrix_algebra_extension_condition) ∧
    Irreducible ((up rational_matrix_algebra_extension_condition).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    has_normalized_inverse_data rational_matrix_algebra_extension_condition (exists_valuation_adapted_coordinates a N d ^ 3 * (1 + bivariate_height G)) ∧ Real.log (l' + 1) ≤ Real.log (l + 1) + exists_valuation_adapted_coordinates a N d * (1 + bivariate_height G) ∧
    aeval_section_eq_inv_smul (up rational_matrix_algebra_extension_condition) (t + j) s' = 0 ∧ j ≤ d ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def invariant_pair_family : Prop := ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), Module.finrank ℚ F = d → 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ Y →
  ∃ x w u1 mem_subfield_of_algebraic_sequence m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + mem_subfield_of_algebraic_sequence * w ∧
    lie_hom_of_commutator x ≤ AbcStatement_1.ht t + (10 * m * d) ^ 3 * Y ∧ m * lie_hom_of_commutator w ≤ AbcStatement_1.ht t + (10 * m * d) ^ 3 * Y ∧
    lie_hom_of_commutator u1 ≤ AbcStatement_1.ht t + (10 * m * d) ^ 3 * Y ∧ lie_hom_of_commutator mem_subfield_of_algebraic_sequence ≤ AbcStatement_1.ht t + (10 * m * d) ^ 3 * Y ∧
    lie_hom_of_commutator m0 ≤ (10 * m * d) ^ 3 * Y ∧ d * (AbcStatement_1.ht t - 1) ≤ derivation_finset_prod (Algebra.norm ℤ x)

def number_field_ideal_factorization : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (rational_matrix_algebra_extension_condition : (𝓞 F)[X][X]) (s t : F)
  (x w u1 mem_subfield_of_algebraic_sequence m0 : 𝓞 F) (Λ L : ℝ), 1 ≤ a → 2 ≤ N → ValuativeRankOneBounds a N rational_matrix_algebra_extension_condition → has_normalized_inverse_data rational_matrix_algebra_extension_condition Λ → aeval_section_eq_inv_smul (up rational_matrix_algebra_extension_condition) t s = 0 →
  (x : F) = t * (w : F) ^ (2 * N) → m0 = u1 * x + mem_subfield_of_algebraic_sequence * w → lie_hom_of_commutator x ≤ L → 2 * N * lie_hom_of_commutator w ≤ L → lie_hom_of_commutator m0 ≤ Λ →
  ∃ y : 𝓞 F, lie_hom_of_commutator y ≤ a * L + Λ + exists_valuation_adapted_coordinates a N 1 ∧ ∀ q, (lie_representation_of_adjoint_generation a N rational_matrix_algebra_extension_condition m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧
    (∀ μ, lie_hom_of_commutator ((lie_representation_of_adjoint_generation a N rational_matrix_algebra_extension_condition m0 q).coeff μ) ≤ Λ + exists_valuation_adapted_coordinates a N 1) ∧
    MvPolynomial.eval ![x, y, w, u1, mem_subfield_of_algebraic_sequence] (lie_representation_of_adjoint_generation a N rational_matrix_algebra_extension_condition m0 q) = 0

def degree_and_coeff_height_bound : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (rational_matrix_algebra_extension_condition H : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → ValuativeRankOneBounds a N rational_matrix_algebra_extension_condition → H.natDegree ≤ N → (∀ i, (H.coeff i).natDegree ≤ a * (N - i)) → has_normalized_inverse_data rational_matrix_algebra_extension_condition Λ → has_normalized_inverse_data H Λ →
  (isi_100 rational_matrix_algebra_extension_condition H).natDegree ≤ a * N ^ 2 ∧ ∀ j, lie_hom_of_commutator ((isi_100 rational_matrix_algebra_extension_condition H).coeff j) ≤ exists_valuation_adapted_coordinates a N 1 ^ 4 * (1 + Λ)

def specialized_root_height_bound : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (A : (𝓞 F)[X]) (t : F) (L : ℝ), A ≠ 0 →
  A.natDegree ≤ n → (∀ j, lie_hom_of_commutator (A.coeff j) ≤ L) → (A.map (algebraMap (𝓞 F) F)).eval t = 0 →
  AbcStatement_1.ht t ≤ 2 * (n + 1) * (1 + L)

def dedekind_field_condition_48 : Prop := ∀ (n N d : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  Module.finrank ℚ F = d → A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, lie_hom_of_commutator (A.coeff j) ≤ L) →
  (∀ j, lie_hom_of_commutator (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : ℤ, E ≠ 0 ∧ derivation_finset_prod E ≤ 50 * d * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def irreducible_reduction_exception_bound : Prop := ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F] (rational_matrix_algebra_extension_condition : (𝓞 F)[X][X]) (Λ : ℝ),
  Module.finrank ℚ F = d → 1 ≤ a → 2 ≤ N → ValuativeRankOneBounds a N rational_matrix_algebra_extension_condition → has_normalized_inverse_data rational_matrix_algebra_extension_condition Λ →
  Irreducible ((up rational_matrix_algebra_extension_condition).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : ℤ, E ≠ 0 ∧ derivation_finset_prod E ≤ exists_valuation_adapted_coordinates a N d ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* padic_matrix_set_transform p),
    ¬ (p : ℤ) ∣ E → N < p → Irreducible (rational_matrix_algebra_extension_condition.map (mapRingHom φ))

def iterated_derivative_bound : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (rational_matrix_algebra_extension_condition : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), Module.finrank ℚ F = d → ValuativeRankOneBounds a N rational_matrix_algebra_extension_condition → Data_1 a N l (up rational_matrix_algebra_extension_condition) →
  Irreducible ((up rational_matrix_algebra_extension_condition).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → has_normalized_inverse_data rational_matrix_algebra_extension_condition Λ → Real.log (l + 1) ≤ Λ →
  lie_hom_of_commutator m0 ≤ Λ → lie_hom_of_commutator (z 0) ≤ L → 2 * N * lie_hom_of_commutator (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (isi_100 (up rational_matrix_algebra_extension_condition) (derivative (up rational_matrix_algebra_extension_condition))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (lie_representation_of_adjoint_generation a N rational_matrix_algebra_extension_condition m0 q) = 0) →
  ∃ M : ℤ, M ≠ 0 ∧ derivation_finset_prod M ≤ exists_valuation_adapted_coordinates a N d ^ 12 * (1 + Λ) + exists_valuation_adapted_coordinates a N d * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (padic_matrix_set_transform p)), ¬ (p : ℤ) ∣ M → N < p →
      Num_100 a N l p (rational_matrix_algebra_extension_condition.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def dedekind_field_condition_87 : Prop := ∀ (a N : ℕ) (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G : R[X][X]) (m0 : R)
  (q : Fin 2), lie_representation_of_adjoint_generation a N (G.map (mapRingHom φ)) (φ m0) q = MvPolynomial.map φ (lie_representation_of_adjoint_generation a N G m0 q)

def integral_point_valuation_reduction : Prop := degree_and_coeff_height_bound → dedekind_field_condition_48 → irreducible_reduction_exception_bound → dedekind_field_condition_87 → iterated_derivative_bound

end w_arith.IntegralPoints_1
