module
public import P.AnalyticMatrixBoundTransfer_M01925
public import P.PeriodNeighborhood_M54826
public import P.WeierstrassUniformizationPoint_M60445

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField MeasureTheory

def finite_rank_measure_condition_1 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ →
        ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
          (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ), Siegel_1 τ' →
          (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε →
          ∀ (n : ℕ) (r : Fin n → evaluation_field hM ρ) (c : Fin n → ℂ), c ≠ 0 →
            (∀ᵐ z, ∑ j, c j * twisted_period_evaluation s τ' σ ε ρ ((r j : evaluation_field hM ρ) : F) z = 0) →
              ∃ e : Fin n → evaluation_field hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
                ∑ j, e j * r j = 0

def uniform_model_condition (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → period_relation_ideal_base_change L i τ M →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ k : evaluation_field hM ρ, IsAlgebraic L k →
          k ∈ Set.range (algebraMap L (evaluation_field hM ρ))

def arithmetic_measure_condition_1 : Prop :=
  matrix_function_bound_1 → analytic_number_field_condition_2 →
    ∀ (g M : ℕ) (hM : 0 < M), finite_rank_measure_condition_1 g M hM → uniform_model_condition g M hM →
      uniform_degree_condition_1 g M hM

def genus_measure_bound (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        period_relation_ideal ℂ (RingHom.id ℂ) τ M ≤
          Ideal.map (MvPolynomial.map i) (period_relation_ideal L i τ M)

def arithmetic_measure_condition_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → genus_measure_bound g M

def model_measure_condition : Prop :=
  ∀ (g N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < N → 0 < k → Siegel_1 τ →
    Module.finrank ℂ (Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (Der_100 g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (theta_coordinates N τ z) G}) ≤ (k * N ^ 2) ^ g

def number_field_measure_condition : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ), Siegel_1 τ →
      (twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ M σ ε).IsPrime

def number_field_measure_of_matrix_bound : Prop :=
  matrix_function_bound_1 → number_field_measure_condition

def uniform_model_arithmetic_height_condition : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ), 1 ≤ g → 2 ≤ M → 2 ∣ M → Siegel_1 τ → (∀ c, ε c ≠ 0) →
      (∃ v : Fin (g + 1) →
          MvPolynomial (Der_100 g M) ℂ ⧸ twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ M σ ε,
        AlgebraicIndependent ℂ v) ∧
      ∀ v : Fin (g + 2) →
          MvPolynomial (Der_100 g M) ℂ ⧸ twisted_theta_relation_ideal ℂ (RingHom.id ℂ) τ M σ ε,
        ¬ AlgebraicIndependent ℂ v

def arithmetic_height_of_smooth_extension : Prop :=
  matrix_function_bound_1 → differential_continuity_condition_9 → smooth_extension_condition → model_measure_condition →
    uniform_model_arithmetic_height_condition

def map_is_prime_of_embedding_change : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι]
    (P : Ideal (MvPolynomial ι L)) (i s : L →+* ℂ),
      (Ideal.map (MvPolynomial.map i) P).IsPrime → (Ideal.map (MvPolynomial.map s) P).IsPrime

def prime_eq_of_equal_transcendence_degree : Prop :=
  ∀ (ι : Type) [Fintype ι] (P Q : Ideal (MvPolynomial ι ℂ)) (n : ℕ), P.IsPrime → Q.IsPrime →
    P ≤ Q → (∃ v : Fin n → MvPolynomial ι ℂ ⧸ Q, AlgebraicIndependent ℂ v) →
    (∀ v : Fin (n + 1) → MvPolynomial ι ℂ ⧸ P, ¬ AlgebraicIndependent ℂ v) → P = Q

def uniform_model_number_field_measure_condition : Prop :=
  number_field_measure_condition → ∀ (g M : ℕ) (hM : 0 < M), uniform_model_condition g M hM

def finite_rank_measure_of_even_level : Prop :=
  matrix_function_bound_1 → analytic_number_field_condition_2 → number_field_measure_condition → uniform_model_arithmetic_height_condition →
    map_is_prime_of_embedding_change → prime_eq_of_equal_transcendence_degree → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      finite_rank_measure_condition_1 g M hM

def finite_rank_measure_genus_zero : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), finite_rank_measure_condition_1 0 M hM

def uniform_model_number_field_measure_hypothesis : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → finite_rank_measure_condition_1 g M hM) →
    arithmetic_measure_condition_2 → algebraic_linear_relation_condition

end w_arith.AbelianHeights_1
