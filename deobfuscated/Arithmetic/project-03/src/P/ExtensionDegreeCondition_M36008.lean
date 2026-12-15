module
public import P.PairedIntegralsEqDiagonal_M70680
public import P.NatFunctionGrowthCondition_M78596

@[expose] public section

noncomputable section
namespace Corollaries_1.DedekindExtensions_1
open NumberField Module Real AbcStatement_1 IntermediateField w_arith.V.EffectiveForm_1
open Corollaries_1.Curves_1 Corollaries_1.is_local_equation_pair Corollaries_1.DifferentialMatrixModel

def extension_degree_condition_1 (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def planar_general_position_card_bound (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def integral_height_condition_2 : Prop := ∀ G G' : ℕ → ℕ, theta_locus_at 1 G G' → degree_bound_condition_1 G → unary_growth_condition_1 G →
  nat_function_growth_condition_2 G → extension_degree_condition_1 (G' 0) ∧ planar_general_position_card_bound (G' 0)

def local_factor_product_height_bound : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
  ht z ≤ ht (product_expansion_of_local_factors a b c z) + 10 * (1 + ht a + ht b + ht c)

def intermediate_field_condition_36 : Prop := ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 100 * a * (1 + ht z + J)

def dimension_bound_condition_1 (G : ℕ → ℕ) : Prop := ∀ (k M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K)
  (T : Set K), M ≤ k → finrank ℚ K ≤ k → admissible_tuple e → admissible_tuple e' → G k < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
    exists_large_parameter_threshold e e' x ≤ (ht x + finite_tuple_height e + finite_tuple_height e' + log |(discr K : ℝ)|) / (k + 1) + G k

def extension_iteration_condition (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → automorphism_set_condition_2 σ S → bounded_galois_orbit σ S B → G B < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
      (∀ i, P.degreeOf i ≤ G B) ∧ {z ∈ product_expansion_of_local_factors a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ G B

def intermediate_field_degree_condition_6 : Prop := ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    IntegralProjectiveFamily G t y → DegreeLe_1 G n → DegreeLe_1 φ n → IsCurveFunctionField k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) →
        prime_matrix_condition_of_siegel_geometry k E ≤ (n + 2) ^ 9

def iterate_growth_condition_1 (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (P : Polynomial (Polynomial F))
  (T : Set (F × F)), Irreducible P → 2 ≤ P.natDegree → DegreeLe_1 P n → (∀ p ∈ T, P.evalEval p.1 p.2 = 0) →
    (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ G (n + finrank ℚ F)

def extension_growth_bound_1 (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → automorphism_set_condition_2 σ S → bounded_galois_orbit σ S B → S.encard ≤ G B

def field_extension_condition_13 : Prop := ∀ B : ℕ,
  (∀ f : Polynomial ℚ, f.natDegree = 6 → Squarefree f → (polynomial_solution_set 2 f).encard ≤ B) →
    ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), planar_set_condition_1 S → T ⊆ S → (B + 3 : ℕ) < T.encard →
      (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
        ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def intermediate_field_height_condition_12 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → degree_bound_condition_1 G → dimension_bound_condition_1 G'
def intermediate_field_bound_condition_6 : Prop := small_range_local_constancy → local_factor_product_height_bound → intermediate_field_condition_36 → basis_comparison_height_inequality → dedekind_ideal_condition_1 →
  ∀ G G' : ℕ → ℕ, Lift G G' → field_growth_function_condition G → dimension_bound_condition_1 G → extension_iteration_condition G'
def intermediate_field_condition_63 : Prop := dedekind_extension_property → intermediate_field_degree_condition_6
def intermediate_field_basis_condition_2 : Prop := laurent_series_embedding_at_point → boundary_weight_condition → intermediate_field_degree_condition_6 → ∀ G G' : ℕ → ℕ, Lift G G' →
  unary_growth_condition_1 G → iterate_growth_condition_1 G'
def intermediate_field_generator_condition_1 : Prop := small_range_local_constancy → ∀ G G' : ℕ → ℕ, Lift G G' → extension_iteration_condition G → iterate_growth_condition_1 G →
  extension_growth_bound_1 G'
def intermediate_field_embedding_condition_4 : Prop := dedekind_domain_place_condition → number_field_dedekind_domain_condition_2 → sharp_uniform_mordell_count → field_extension_condition_13 →
  ∀ G G' : ℕ → ℕ, Lift G G' → nat_function_growth_condition_2 G → extension_growth_bound_1 G → extension_degree_condition_1 (G' 0)
def intermediate_field_uniformity_condition : Prop := ∀ N, 8 ≤ N → extension_degree_condition_1 N → planar_general_position_card_bound N

end Corollaries_1.DedekindExtensions_1
