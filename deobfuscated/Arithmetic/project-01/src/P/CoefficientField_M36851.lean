module
public import P.ComplexLevelCoefficient_M43957
public import P.PeriodFrameValue_M35908
public import P.SiegelTransformActionLaws_M48005
public import P.UniformModelCondition_M38986

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

def coefficient_field (M : ℕ) : Subfield ℂ :=
  Subfield.closure {complex_level_coefficient M 1}

def theta_polynomial_hom (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) :
    MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ →ₐ[ℂ]
      MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ :=
  aeval (Sum.elim (fun c => MvPolynomial.C (ε c) * X (Sum.inl (σ c)))
    (fun c => MvPolynomial.C (ε c) * X (Sum.inr (σ c))))

def conjugate_theta_coordinates (φ : ℂ ≃+* ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Der_100 g M ⊕ Der_100 g M → ℂ :=
  Sum.elim (fun c => φ (theta_value_at_level M τ (σ.symm c)) / ε (σ.symm c))
    (fun c => φ (the_102 M τ z (σ.symm c)) / ε (σ.symm c))

def genus_level_condition_1 (g M : ℕ) : Prop :=
  0 < M → ∀ P ∈ rank_relation_ideal g M,
    P ∈ Submodule.span ℂ {Q : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ |
      Q ∈ rank_relation_ideal g M ∧ ∀ m, Q.coeff m ∈ coefficient_field M}

def positive_level_condition_3 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complex_level_coefficient M 1) = complex_level_coefficient M k →
    ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
    ∀ P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ,
      (∀ m, P.coeff m ∈ coefficient_field M) →
      (P ∈ rank_relation_ideal g M ↔
        theta_polynomial_hom σ (rank_condition_coefficient M k) (P.map (φ : ℂ →+* ℂ)) ∈ rank_relation_ideal g M)

def rank_coeff_mem_coefficient_field : Prop :=
  ∀ (g M : ℕ), 0 < M →
    (∀ (ψ : ℂ →+* ℂ) (x : ℂ), x ∈ coefficient_field M → ψ x ∈ coefficient_field M) ∧
      ∀ (k : ℕ) (c : Der_100 g M), rank_condition_coefficient M k c ∈ coefficient_field M

def level_relation_vanishing_under_aut (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complex_level_coefficient M 1) = complex_level_coefficient M k →
    ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ z : Fin g → ℂ,
      ∀ P ∈ rank_relation_ideal g M, eval (conjugate_theta_coordinates φ σ (rank_condition_coefficient M k) τ z) P = 0

def coefficient_field_polynomial_relation_condition : Prop :=
  rank_coeff_mem_coefficient_field → ∀ (g M : ℕ) (hM : 0 < M), genus_level_condition_1 g M →
    positive_level_condition_3 g M hM → level_relation_vanishing_under_aut g M hM

def admissible_rank_indices_map_shift : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), 4 ∣ M → Nat.Coprime k M →
    ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
    ∀ T : Finset (Der_100 g M), admissible_rank_indices M T → admissible_rank_indices M (T.map σ.toEmbedding)

def theta_data_equivalence_of_period_relation : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ₁ → Siegel_1 τ₂ → period_matrix_relation_2 M τ₁ τ₂ →
      ∀ z, ∃ z', theta_data_equivalent M τ₁ τ₂ z z'

def positive_level_condition_2 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complex_level_coefficient M 1) = complex_level_coefficient M k →
    ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel_1 τ' ∧
        (fun c => rank_condition_coefficient M k c * theta_value_at_level M τ' (σ c)) = κ • (φ ∘ theta_value_at_level M τ) ∧
        ∀ z : Fin g → ℂ, ∃ (r : ℂ) (z' : Fin g → ℂ),
          (fun c => φ (the_102 M τ z c)) =
            r • fun c => rank_condition_coefficient M k c * the_102 M τ' z' (σ c)

def coefficient_field_polynomial_degree_condition : Prop :=
  period_frame_polynomial_span_condition → mv_polynomial_degree_condition_4 → admissible_rank_indices_map_shift → theta_coordinates_ne_zero →
    theta_data_equivalence_of_period_relation → level_coefficient_degree_condition →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      level_relation_vanishing_under_aut g M hM → positive_level_condition_2 g M hM

def polynomial_support_condition_5 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ), 1 ≤ g → 0 < M → Siegel_1 τ →
    ∀ P : MvPolynomial (Der_100 g M) ℂ,
      (∀ z, eval (fun c => ε c * the_102 M τ z (σ c)) P = 0) →
      ∀ (t : ℂ) (z : Fin g → ℂ), eval (t • fun c => ε c * the_102 M τ z (σ c)) P = 0

def polynomial_coefficient_condition_8 : Prop :=
  ∀ (ι : Type) [Fintype ι] (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) (n : ℕ),
    (∃ v : Fin n → MvPolynomial ι ℂ ⧸ I, AlgebraicIndependent ℂ v) →
      ∃ v : Fin n → MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I,
        AlgebraicIndependent ℂ v

def chart_polynomial_condition : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), positive_level_condition 0 M hM

def coefficient_field_polynomial_factor_condition : Prop :=
  polynomial_support_condition_5 → number_field_measure_condition → uniform_model_arithmetic_height_condition → prime_eq_of_equal_transcendence_degree →
    polynomial_coefficient_condition_8 → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      positive_level_condition_2 g M hM → positive_level_condition g M hM

def positive_level_condition_on_multiples : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → positive_level_condition g M hM

end w_arith.AbelianHeights_1
