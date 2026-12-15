module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def theta_coordinate_pair_1 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Der_100 g M ⊕ Der_100 g M → ℂ :=
  Sum.elim (theta_value_at_level M τ) fun c => the_102 M τ z c

def theta_coordinate_pair (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) (z : Fin g → ℂ) :
    Der_100 g M ⊕ Der_100 g M → ℂ :=
  Sum.elim (fun c => ε c * theta_value_at_level M τ (σ c)) fun c => ε c * the_102 M τ z (σ c)

def paired_derivation_degree (g M : ℕ) : Der_100 g M ⊕ Der_100 g M → ℕ :=
  Sum.elim (fun _ => 1) fun _ => 0

def rank_condition_index (g M : ℕ) : Der_100 g M ⊕ Der_100 g M → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

def is_bihomogeneous {R : Type} [CommSemiring R]
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) R) (d e : ℕ) : Prop :=
  P.IsWeightedHomogeneous (paired_derivation_degree g M) d ∧
    P.IsWeightedHomogeneous (rank_condition_index g M) e

def derivation_rank_relation (M : ℕ) (I : Option (Fin g) → Der_100 g M) (b : Der_100 g M)
    (A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ z : Fin g → ℂ,
    eval (theta_coordinate_pair_1 M τ z) B * period_frame_value M τ z I =
      (2 * Real.pi * Complex.I) ^ g * eval (theta_coordinate_pair_1 M τ z) A * theta_value_at_level M τ b ^ 2 *
        the_102 M τ z (I none) ^ (g + 1)

def specialize_variable_block {L : Type} [Field L] (y : Der_100 g M → L)
    (P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) L) :
    MvPolynomial (Der_100 g M) L :=
  aeval (Sum.elim (fun c => MvPolynomial.C (y c)) X) P

def theta_number_field_extension_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (I : Option (Fin g) → Der_100 g M) (b : Der_100 g M),
      theta_value_at_level M τ b ≠ 0 → (∃ z, period_frame_value M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) (d e : ℕ),
        is_bihomogeneous A d e ∧ is_bihomogeneous B d e ∧ derivation_rank_relation M I b A B ∧
          ∃ z, eval (theta_coordinate_pair_1 M τ z) B ≠ 0 ∧ period_frame_value M τ z I ≠ 0

def genus_level_field_condition (g M : ℕ) : Prop :=
  0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (I : Option (Fin g) → Der_100 g M) (b : Der_100 g M)
      (A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) (d e : ℕ),
      is_bihomogeneous A d e → is_bihomogeneous B d e → derivation_rank_relation M I b A B →
      ∀ z, eval (theta_coordinate_pair_1 M τ z) B ≠ 0 → period_frame_value M τ z I ≠ 0 →
      ∃ A' B' : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ,
        (∀ m, A'.coeff m ∈ coefficient_field M) ∧ (∀ m, B'.coeff m ∈ coefficient_field M) ∧
        is_bihomogeneous A' d e ∧ is_bihomogeneous B' d e ∧ derivation_rank_relation M I b A' B' ∧
          eval (theta_coordinate_pair_1 M τ z) B' ≠ 0

def exists_bihomogeneous_derivation_rank_relation : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (I : Option (Fin g) → Der_100 g M) (b : Der_100 g M),
      theta_value_at_level M τ b ≠ 0 → (∃ z, period_frame_value M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ coefficient_field M) ∧ (∀ m, B.coeff m ∈ coefficient_field M) ∧
        is_bihomogeneous A d e ∧ is_bihomogeneous B d e ∧ derivation_rank_relation M I b A B ∧
          ∃ z, eval (theta_coordinate_pair_1 M τ z) B ≠ 0 ∧ period_frame_value M τ z I ≠ 0

def theta_intermediate_field_descent_condition : Prop :=
  theta_number_field_extension_condition → (∀ g M : ℕ, genus_level_field_condition g M) → exists_bihomogeneous_derivation_rank_relation

def intermediate_field_level_condition (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complex_level_coefficient M 1) = complex_level_coefficient M k →
    ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
    ∀ (I : Option (Fin g) → Der_100 g M) (b : Der_100 g M)
      (A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ),
      (∀ m, A.coeff m ∈ coefficient_field M) → (∀ m, B.coeff m ∈ coefficient_field M) →
      derivation_rank_relation M I b A B →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ' → ∀ z : Fin g → ℂ,
        eval (theta_coordinate_pair M τ' σ (rank_condition_coefficient M k) z) (B.map (φ : ℂ →+* ℂ)) *
            ((∏ s, rank_condition_coefficient M k (I s)) * period_frame_value M τ' z (σ ∘ I)) =
          (2 * Real.pi * Complex.I) ^ g *
            eval (theta_coordinate_pair M τ' σ (rank_condition_coefficient M k) z) (A.map (φ : ℂ →+* ℂ)) *
            (rank_condition_coefficient M k b * theta_value_at_level M τ' (σ b)) ^ 2 *
            (rank_condition_coefficient M k (I none) * the_102 M τ' z (σ (I none))) ^ (g + 1)

def theta_number_field_subextension_condition : Prop :=
  ∀ (g : ℕ) (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ),
    (∀ s, DifferentiableAt ℂ (f s) z) → f none z ≠ 0 →
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => f (some j) w / f none w) z (Pi.single k 1)).det *
        f none z ^ (g + 1) =
      (Matrix.of fun s t : Option (Fin g) =>
        t.elim (f s z) fun k => fderiv ℂ (f s) z (Pi.single k 1)).det

def theta_field_generation_condition : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ),
    Siegel_1 τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε →
    ∀ P Q : MvPolynomial (Der_100 g M) L, ρ Q ≠ 0 →
      (∀ᵐ z, twisted_theta_evaluation s τ' σ ε Q z ≠ 0) ∧
      (∀ᵐ z, twisted_period_evaluation s τ' σ ε ρ (ρ P / ρ Q) z =
        twisted_theta_evaluation s τ' σ ε P z / twisted_theta_evaluation s τ' σ ε Q z) ∧
      ∀ᵐ z, fderiv ℂ (twisted_period_evaluation s τ' σ ε ρ (ρ P / ρ Q)) z =
        fderiv ℂ (fun w => twisted_theta_evaluation s τ' σ ε P w / twisted_theta_evaluation s τ' σ ε Q w) z

def number_field_extension_hypothesis : Prop := matrix_function_bound_1 → analytic_number_field_condition_2 → theta_field_generation_condition

def theta_coordinate_nonvanishing_exists : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → Siegel_1 τ →
    ∀ c : Der_100 g M, ∃ z, the_102 M τ z c ≠ 0

def algebraic_extension_condition : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (S : Finset K),
    IntermediateField.adjoin L (S : Set K) = ⊤ → ∀ (x : Fin g → K) (f : K),
      IsTranscendenceBasis L x → f ≠ 0 →
        ∃ m : AffineFunctionFieldModel L K g, (∀ j, (m.coord j : K) = x j) ∧ (m.coeff : K) = f

def intermediate_field_polynomial_condition_4 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F), period_evaluation_compatible L i τ M F ρ →
      ρ (X (standard_derivation_conditions hM)) ≠ 0 →
      period_relation_ideal ℂ (RingHom.id ℂ) τ M ≤
        Ideal.map (MvPolynomial.map i) (period_relation_ideal L i τ M) →
      ∀ I : Option (Fin g) → Der_100 g M, (∃ z, period_frame_value M τ z I ≠ 0) →
        ∃ x : Fin g → evaluation_field hM ρ,
          (∀ j, (x j : F) = ρ (X (I (some j))) / ρ (X (I none))) ∧ IsTranscendenceBasis L x

def theta_number_field_extension_condition_1 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : Der_100 g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (b : Der_100 g M)
    (A B : MvPolynomial (Der_100 g M) L) (e : ℕ) (x : Fin g → evaluation_field hM ρ),
    A.IsHomogeneous e → B.IsHomogeneous e → ρ A ≠ 0 → ρ B ≠ 0 → y b ≠ 0 →
    ρ (X (standard_derivation_conditions hM)) ≠ 0 → IsTranscendenceBasis L x →
    ∃ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g,
      (∀ j, (m.coord j : evaluation_field hM ρ) = x j) ∧
      ((m.coeff : evaluation_field hM ρ) : F) = ρ B / (ρ A * algebraMap L F (y b ^ 2))

def number_field_hypothesis_1 : Prop := algebraic_extension_condition → theta_number_field_extension_condition_1

def number_field_subfield_condition_1 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : Der_100 g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (I : Option (Fin g) → Der_100 g M)
    (b : Der_100 g M) (A B : MvPolynomial (Der_100 g M ⊕ Der_100 g M) L)
    (d e : ℕ) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) (κ : ℂ),
    is_bihomogeneous A d e → is_bihomogeneous B d e → y b ≠ 0 → κ ≠ 0 →
    ρ (specialize_variable_block y A) ≠ 0 → ρ (X (I none)) ≠ 0 →
    (∀ j, ((m.coord j : evaluation_field hM ρ) : F) = ρ (X (I (some j))) / ρ (X (I none))) →
    ((m.coeff : evaluation_field hM ρ) : F) =
      ρ (specialize_variable_block y B) / (ρ (specialize_variable_block y A) * algebraMap L F (y b ^ 2)) →
    Siegel_1 τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε →
    (fun c => ε c * theta_value_at_level M τ' (σ c)) = κ • (s ∘ y) →
    (∀ z, eval (theta_coordinate_pair M τ' σ ε z) (B.map s) *
          ((∏ t, ε (I t)) * period_frame_value M τ' z (σ ∘ I)) =
        (2 * Real.pi * Complex.I) ^ g * eval (theta_coordinate_pair M τ' σ ε z) (A.map s) *
          (ε b * theta_value_at_level M τ' (σ b)) ^ 2 *
          (ε (I none) * the_102 M τ' z (σ (I none))) ^ (g + 1)) →
    ∀ᵐ z, evaluation_field_comparison hM m s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def number_field_extension_condition_46 : Prop := theta_field_generation_condition → theta_number_field_subextension_condition → matrix_function_bound_1 → number_field_subfield_condition_1

def theta_intermediate_field_condition_1 : Prop :=
  ∀ (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (ζ : L), i ζ = complex_level_coefficient M 1 →
    ∀ x ∈ coefficient_field M, x ∈ i.range

def number_field_extension_condition_92 : Prop :=
  exists_bihomogeneous_derivation_rank_relation → (∀ (g M : ℕ) (hM : 0 < M), intermediate_field_level_condition g M hM) →
    theta_number_field_extension_condition_1 → number_field_subfield_condition_1 → intermediate_field_polynomial_condition_4 → arithmetic_measure_condition_2 →
    theta_coordinate_nonvanishing_exists → theta_intermediate_field_condition_1 → primitive_root_embedding_coprime_power → complex_embeddings_conjugate_by_ring_aut →
    period_frame_nonvanishing_at_multiples → mv_polynomial_degree_condition_4 → level_coefficient_degree_condition →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → siegel_coefficient_evaluation_identity g M hM

end w_arith.AbelianHeights_1
