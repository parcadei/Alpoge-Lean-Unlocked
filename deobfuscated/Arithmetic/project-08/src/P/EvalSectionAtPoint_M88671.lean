module
public import P.PairedIntegralsEqDiagonal_M70680

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Module Polynomial IntermediateField
open Corollaries_1.Curves_1 Corollaries_1.DedekindExtensions_1

def power_series_simple_root_lifting : Prop :=
  ∀ (k : Type) [Field k] (g : (PowerSeries k)[X]) (b : k),
    PowerSeries.constantCoeff (g.eval (PowerSeries.C b)) = 0 →
      PowerSeries.constantCoeff (g.derivative.eval (PowerSeries.C b)) ≠ 0 →
        ∃ s : PowerSeries k, PowerSeries.constantCoeff s = b ∧ g.eval s = 0

def valuation_extension_condition_222 : Prop := power_series_simple_root_lifting → laurent_series_embedding_at_point

def laurent_embedding_extension_to_square_root : Prop :=
  ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (φ : K →ₐ[k] LaurentSeries k) (f : K) (r : E)
    (s : PowerSeries k) (q : k), K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E f →
      φ f = (s : LaurentSeries k) → PowerSeries.constantCoeff s = q ^ 2 → q ≠ 0 →
        ∃ ψ : E →ₐ[k] LaurentSeries k, ∀ x : K, ψ (algebraMap K E x) = φ x

def number_field_valuation_condition_181 : Prop := power_series_simple_root_lifting → laurent_embedding_extension_to_square_root

def valuation_lt_one_sub_constant_coeff : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (ψ : E →ₐ[k] LaurentSeries k),
    (∀ x : E, IsAlgebraic k x → ∃ c : k, algebraMap k E c = x) ∧
      ∃ O ∈ poi_100 k E, ∀ (x : E) (s : PowerSeries k), ψ x = (s : LaurentSeries k) →
        O.valuation (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1

def exists_integral_model_1 : Prop :=
  ∀ (k : Type) [Field k] (G : k[X][X]), Irreducible G → 0 < G.natDegree →
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), IntegralProjectiveFamily G t y

def bivariate_polynomial_specialization_condition {k : Type} [Field k] (G : k[X][X]) (x : k) : Prop :=
  (G.map (evalRingHom x)).natDegree = G.natDegree ∧ (G.map (evalRingHom x)).Separable

def local_number_field_valuation_condition_1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]) (n : ℕ), Irreducible G → 2 ≤ G.natDegree →
    DegreeLe_1 G n → (∀ x : k, {y : k | G.evalEval x y = 0}.encard ≤ n) ∧
      (∀ y : k, {x : k | G.evalEval x y = 0}.encard ≤ n) ∧
      {x : k | ¬ bivariate_polynomial_specialization_condition G x}.encard ≤ (3 * n ^ 2 : ℕ)

def exists_valuation_subring_at_specialization : Prop :=
  ∀ (k K E : Type) [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] (G : k[X][X]) (t y : K) (x : k) (h : k[X]), IntegralProjectiveFamily G t y →
      Irreducible G → 0 < h.natDegree → h ∣ G.map (evalRingHom x) →
        ∃ O : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ O) ∧ algebraMap K E y ∈ O ∧
          O.valuation (algebraMap K E t - algebraMap k E x) < 1 ∧
          O.valuation (aeval (algebraMap K E y) h) < 1

def dedekind_arithmetic_condition_30 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : Med_100 k K),
    (∀ l, IsIntegral (Algebra.adjoin k {𝓑.t}) (𝓑.ω l)) ∧
      ∃ Δ : k[X], Δ ≠ 0 ∧ Δ.natDegree ≤ 2 * ∑ l, 𝓑.d l ∧ ∀ s : K,
        (∀ l, (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) ∈ Algebra.adjoin k {𝓑.t}) →
          ∃ c : Fin (𝓑.m + 1) → k[X], aeval 𝓑.t Δ * s = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l

def number_field_valuation_condition_30 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (p : k[X]),
    Transcendental k t → FiniteDimensional k⟮t⟯ K →
      (∀ s : K, (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
          (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}) →
        IsIntegral (Algebra.adjoin k {t}) (aeval t p * s)) →
      ∀ (c : k) (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) →
        O.valuation y < 1 → O.valuation (t - algebraMap k K c) < O.valuation y → p.eval c = 0

def number_field_valuation_condition_147 : Prop :=
  valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → dedekind_arithmetic_condition_30 → number_field_valuation_condition_30 → boundary_weight_condition

def finite_valuation_condition_34 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K), Transcendental k t →
    FiniteDimensional k⟮t⟯ K → Function.Surjective fun s : K => s • KaehlerDifferential.D k K t

def valuation_bound_6 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (ι : Type) [Fintype ι]
    (b : ι → K) (N : ℕ), Transcendental k t → Submodule.span k⟮t⟯ (Set.range b) = ⊤ →
      (∀ i, IsIntegral (Algebra.adjoin k {t}) (b i)) →
      (∀ i, IsIntegral (Algebra.adjoin k {t⁻¹}) (b i / t ^ N)) → prime_matrix_condition_of_siegel_geometry k K ≤ Fintype.card ι * N

def number_field_valuation_condition_85 : Prop := dedekind_extension_property → finite_valuation_condition_34 → valuation_bound_6

def eval_section_at_point {k K : Type} [Field k] [Field K] [Algebra k K] (φ : k[X][X]) (t y : K) : K :=
  φ.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y

def valuation_bound_condition_6 : Prop :=
  ∀ (k K E : Type) [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] (G : k[X][X]) (t y f : K) (r : E) (n : ℕ), IntegralProjectiveFamily G t y →
      G.natDegree ≤ n → K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E f →
        Transcendental k (algebraMap K E t) ∧
          Submodule.span k⟮algebraMap K E t⟯ (Set.range fun p : Fin n × Fin 2 =>
            algebraMap K E y ^ (p.1 : ℕ) * r ^ (p.2 : ℕ)) = ⊤

def valuation_specialization_condition_14 : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (G φ : k[X][X]) (t y r : E) (n i j : ℕ),
    t ≠ 0 → G ≠ 0 → DegreeLe_1 G n → DegreeLe_1 φ n → eval_section_at_point G t y = 0 → r ^ 2 = eval_section_at_point φ t y →
      i < n → j < 2 →
        IsIntegral (Algebra.adjoin k {t})
            ((aeval t G.leadingCoeff * y) ^ i * (aeval t G.leadingCoeff ^ n * r) ^ j) ∧
          IsIntegral (Algebra.adjoin k {t⁻¹})
            ((aeval t G.leadingCoeff * y) ^ i * (aeval t G.leadingCoeff ^ n * r) ^ j /
              t ^ (2 * n ^ 2))

def square_root_extension_cubic_bound : Prop :=
  ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (G φ : k[X][X]) (t y : K) (r : E), IntegralProjectiveFamily G t y →
      DegreeLe_1 G n → DegreeLe_1 φ n → K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E (eval_section_at_point φ t y) →
        prime_matrix_condition_of_siegel_geometry k E ≤ 4 * n ^ 3

def number_field_valuation_condition_94 : Prop := valuation_bound_condition_6 → valuation_specialization_condition_14 → valuation_bound_6 → square_root_extension_cubic_bound

def point_configuration_condition {k : Type} [Field k] {b : ℕ} (G : k[X][X]) (p : Fin b → k × k) : Prop :=
  (∀ i, G.evalEval (p i).1 (p i).2 = 0 ∧ bivariate_polynomial_specialization_condition G (p i).1) ∧
    ∀ i j, i ≠ j → G.evalEval (p i).1 (p j).2 ≠ 0

def bivariate_degree_of_expansion : Prop :=
  ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (G : k[X][X]) (t y : K) (r : E)
    (p : Fin (4 * n + 1) → k × k), IntegralProjectiveFamily G t y → Irreducible G → 2 ≤ G.natDegree →
      G.natDegree ≤ n → point_configuration_condition G p → IsCurveFunctionField k E → K⟮r⟯ = ⊤ →
        r ^ 2 = algebraMap K E
          (∏ i, (t - algebraMap k K (p i).1) * (y - algebraMap k K (p i).2)) → 2 ≤ prime_matrix_condition_of_siegel_geometry k E

def uniform_place_bound : Prop := valuation_bound_condition_6 → exists_valuation_subring_at_specialization → boundary_weight_condition → bivariate_degree_of_expansion

def uniform_valuation_bound_1 (c d U : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IsCurveFunctionField F K → 2 ≤ prime_matrix_condition_of_siegel_geometry F K → prime_matrix_condition_of_siegel_geometry F K ≤ c → (poi_100 F K).encard ≤ U

def valuation_bound_with_parameters (n d U : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : F[X][X]) (p : Fin (4 * n + 1) → F × F),
    finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → DegreeLe_1 G n → point_configuration_condition G p →
      {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U

def projective_valuation_condition_1 : Prop :=
  exists_integral_model_1 → laurent_series_embedding_at_point → laurent_embedding_extension_to_square_root → valuation_lt_one_sub_constant_coeff → valuation_bound_condition_6 → bivariate_degree_of_expansion →
    square_root_extension_cubic_bound → ∀ n d U : ℕ, uniform_valuation_bound_1 (4 * (4 * n + 1) ^ 3) d U →
      valuation_bound_with_parameters n d U

def iterate_growth_condition_1 (n d N : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : F[X][X]) (T : Set (F × F)), finrank ℚ F = d →
    Irreducible G → 2 ≤ G.natDegree → DegreeLe_1 G n → (∀ p ∈ T, G.evalEval p.1 p.2 = 0) →
      (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def valuation_size_bound_2 (n U : ℕ) : ℕ := 3 * n ^ 3 + (4 * n + 1) * (2 * n ^ 2) + U

def intermediate_field_basis_condition_2 : Prop :=
  local_number_field_valuation_condition_1 → ∀ n d U : ℕ, valuation_bound_with_parameters n d U → iterate_growth_condition_1 n d (valuation_size_bound_2 n U)

end Corollaries_1.ArithmeticHeights_1
