module
public import P.FgAdjoinAndIsTranscendenceBasis_M38282
public import P.Local_M27145
public import P.PairedIntegralsFinitePlaceCondition_M06487

@[expose] public section

noncomputable section
namespace Corollaries_1.DedekindExtensions_1
open NumberField IsDedekindDomain Module Real AbcStatement_1 IntermediateField
open Corollaries_1.Curves_1 Corollaries_1.is_local_equation_pair

def planar_set_nearly_collinear_or_cospherical : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def dedekind_local_condition_16 : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def integer_ring_condition : Prop := uniform_error_bound_2 degree_scale_bound_1 → dedekind_extension_condition_6 → sharp_mordell_count_condition_1 → planar_set_nearly_collinear_or_cospherical ∧ dedekind_local_condition_16

section Defs
variable {K : Type} [Field K] [NumberField K]

def automorphism_set_condition_2 (σ : K ≃ₐ[ℚ] K) (S : Set K) : Prop := ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, (z - w) * σ (z - w) = (q : K) ^ 2

def bounded_galois_orbit (σ : K ≃ₐ[ℚ] K) (S : Set K) (B : ℕ) : Prop := ∀ a b c d : K, (a, b, c, d) ≠ (0, 0, 0, 0) →
  {z ∈ S | a * z * σ z + b * z + c * σ z + d = 0}.encard ≤ B

def product_expansion_of_local_factors (a b c z : K) : K := (a - c) * (z - b) / ((a - b) * (z - c))

def paired_integrals_eq_diagonal {N : ℕ} (e e' : Fin N → K) (Q : HeightOneSpectrum (𝓞 K) → Prop) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : PrimePowerLogWindow e v ∧ PrimePowerLogWindow e' v ∧ Q v), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ K

def exists_large_parameter_threshold {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ := family_height (translate_family e x) -
  paired_integrals_eq_diagonal e e' fun v => 1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1

def basis_comparison_height {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ :=
  paired_integrals_eq_diagonal e e' fun v => ∃ a, v.valuation K (x - e a) = WithZero.exp (-1 : ℤ)
end Defs

def dedekind_global_condition_9 : Prop := ∀ B, ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → σ ≠ 1 → automorphism_set_condition_2 σ S → bounded_galois_orbit σ S B → S.encard ≤ N

def small_range_local_constancy : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
  a ≠ b → a ≠ c → b ≠ c → Set.InjOn (product_expansion_of_local_factors a b c) {c}ᶜ ∧
    (∀ z, z ≠ c → ht z ≤ ht (product_expansion_of_local_factors a b c z) + C * (1 + ht a + ht b + ht c)) ∧
    (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
      product_expansion_of_local_factors (product_expansion_of_local_factors a b c a') (product_expansion_of_local_factors a b c b') (product_expansion_of_local_factors a b c c') (product_expansion_of_local_factors a b c z) = product_expansion_of_local_factors a' b' c' z) ∧
    (a ∈ S → b ∈ S → c ∈ S → automorphism_set_condition_2 σ S → automorphism_set_condition_2 σ (product_expansion_of_local_factors a b c '' (S \ {c}))) ∧
    ∀ B, bounded_galois_orbit σ S B → bounded_galois_orbit σ (product_expansion_of_local_factors a b c '' (S \ {c})) B

def dedekind_number_field_condition_56 : Prop := ∃ C : ℝ, ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∃ C' : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ C * a * (ht z + J) + C'

def basis_comparison_height_inequality : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (M : ℕ) (e : Fin M → K) (z : K)
  (P : MvPolynomial (Fin 2) ℤ), (∀ i, IsSquare ((z - e i) * σ (z - e i))) →
    (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) → MvPolynomial.aeval ![z, σ z] P ≠ 0 →
      basis_comparison_height e (σ ∘ e) z ≤ ht (MvPolynomial.aeval ![z, σ z] P) + ht z

def dedekind_ideal_condition_1 : Prop := ∀ (K : Type) [Field K] [NumberField K] (M : ℕ) (e e' : Fin M → K) (x : K), 6 ≤ M →
  admissible_tuple e → (∀ a, x ≠ e a) → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ht (product_expansion_of_local_factors (e a) (e b) (e c) x) ≤ exists_large_parameter_threshold e e' x + 3 * basis_comparison_height e e' x / M + log 2

def dedekind_norm_condition_33 : Prop := ∀ (M d : ℕ), ∀ η > (0 : ℝ), ∃ (R : ℕ) (C : ℝ), ∀ (K : Type) [Field K] [NumberField K]
  (e e' : Fin M → K) (T : Set K), finrank ℚ K = d → admissible_tuple e → admissible_tuple e' → R < T.encard →
    ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      exists_large_parameter_threshold e e' x ≤ η * (ht x + finite_tuple_height e + finite_tuple_height e' + log |(discr K : ℝ)|) + C

def FiberDegreeBounds : Prop := ∀ B, ∃ n N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → automorphism_set_condition_2 σ S → bounded_galois_orbit σ S B → N < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
      {z ∈ product_expansion_of_local_factors a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def laurent_series_embedding_at_point : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K)
  (a b : k), IntegralProjectiveFamily G t y → G.evalEval a b = 0 → G.derivative.evalEval a b ≠ 0 →
    ∃ (φ : K →ₐ[k] LaurentSeries k) (s : PowerSeries k), PowerSeries.constantCoeff s = b ∧ φ y = (s : LaurentSeries k) ∧
      φ t = ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)

def boundary_weight_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (A : Finset k),
  IsCurveFunctionField k K → Transcendental k t → 2 * finrank k⟮t⟯ K < A.card →
    (∀ c ∈ A, ∃ (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) ∧ O.valuation y < 1 ∧
      O.valuation (t - algebraMap k K c) < O.valuation y) → 2 ≤ prime_matrix_condition_of_siegel_geometry k K

def dedekind_prime_condition_3 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    IntegralProjectiveFamily G t y → DegreeLe_1 G n → DegreeLe_1 φ n → IsCurveFunctionField k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) → prime_matrix_condition_of_siegel_geometry k E ≤ c

def dedekind_factorization_condition_15 : Prop := ∀ n d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F] (G : Polynomial (Polynomial F))
  (T : Set (F × F)), finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → DegreeLe_1 G n →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0) → (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def dedekind_finiteness_condition : Prop := ∃ B : ℕ, ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S → T ⊆ S → B < T.encard →
  (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def dedekind_lifting_condition_2 : Prop := translated_family_height_lower_bound → dedekind_ideal_condition_1
def dedekind_lifting_bound : Prop := uniform_error_bound_2 degree_scale_bound_1 → coordinate_family_condition → dedekind_norm_condition_33
def number_field_extension_condition_123 : Prop := small_range_local_constancy → dedekind_number_field_condition_56 → basis_comparison_height_inequality → dedekind_ideal_condition_1 → dedekind_norm_condition_33 →
  w_arith.erdos_szemeredi_conjecture_1.number_ring_ideal_factorization_condition → w_arith.erdos_szemeredi_conjecture_1.dedekind_field_condition → FiberDegreeBounds
def dedekind_uniform_condition_2 : Prop := absolute_value_valuation_compatibility_5 → dedekind_extension_property → reduced_period_basis_and_differential_laws → boundary_weight_condition
def dedekind_approximation_condition_4 : Prop := dedekind_extension_property → dedekind_prime_condition_3
def dedekind_approximation_bound : Prop := laurent_series_embedding_at_point → boundary_weight_condition → dedekind_prime_condition_3 → sharp_mordell_count_condition_1 → dedekind_factorization_condition_15
def dedekind_residue_condition_1 : Prop := small_range_local_constancy → FiberDegreeBounds → dedekind_factorization_condition_15 → dedekind_global_condition_9
def dedekind_residue_bound : Prop := dedekind_extension_condition_6 → dedekind_finiteness_condition
def dedekind_prime_condition_40 : Prop := dedekind_domain_place_condition → number_field_dedekind_domain_condition_2 → dedekind_global_condition_9 → dedekind_finiteness_condition → planar_set_nearly_collinear_or_cospherical
def dedekind_prime_bound_1 : Prop := planar_set_nearly_collinear_or_cospherical → dedekind_local_condition_16

end Corollaries_1.DedekindExtensions_1
