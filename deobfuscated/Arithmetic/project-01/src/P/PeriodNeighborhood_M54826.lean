module
public import P.RelativePlaceValuesLowerBound_M04729
public import P.NumberFieldIntegralityCondition_M06731
public import P.AbelianVariety_M21423

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial IsDedekindDomain NumberField MeasureTheory

variable {g M : ℕ}

def period_neighborhood (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) : Set (Fin g → ℂ) :=
  {z | ∃ p q : Fin g → ℝ, (∀ j, p j ∈ Set.Ico 0 r ∧ q j ∈ Set.Ico 0 r) ∧
    z = (fun j => (p j : ℂ)) + Matrix.mulVec τ fun j => (q j : ℂ)}

def period_lattice_vector_3 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (fun j => (M : ℂ) * p j) + Matrix.mulVec τ fun j => (M : ℂ) * q j

def rank_permutation_multiplier_condition {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) : Prop :=
  ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧ ∀ z ∈ period_neighborhood τ' M \ Z, ∀ z' ∈ period_neighborhood τ' M \ Z,
    z ≠ z' → ∃ c, twisted_period_evaluation s τ' σ ε ρ (ρ (X c) / ρ (X (standard_derivation_conditions hM))) z ≠
      twisted_period_evaluation s τ' σ ε ρ (ρ (X c) / ρ (X (standard_derivation_conditions hM))) z'

def affine_model_bound_condition {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (y : Der_100 g M → L)
    (m₀ : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (N₁ : ℕ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K'] [Algebra L' K']
    [Algebra (evaluation_field hM ρ) K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L (evaluation_field hM ρ) K'] (b : Der_100 g M)
    (a : Fin (g + 1) → Der_100 g M → L') (β : K'),
    y b ≠ 0 → specialized_rank_value hM ρ (a 0) ≠ (0 : K') → m₀.base_change_volume_form L' K' ≠ 0 →
    exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K'
        (specialized_rank_value hM ρ (a j.succ) / specialized_rank_value hM ρ (a 0))) =
      β • (algebraMap L K' (y b ^ 2) • m₀.base_change_volume_form L' K') →
    IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun eval_complexity_bound : Fin (g + 1) × Der_100 g M => algebraMap L' K' (a eval_complexity_bound.1 eval_complexity_bound.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c) /
          specialized_rank_value hM ρ (a 0))))
      ((N₁ : K') * β)

def rank_evaluation_degree_condition {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (δ : ℕ) : Prop :=
  ∀ (L'' : Type) [Field L''] [Algebra L L''] (K'' : Type) [Field K''] [Algebra L'' K'']
    [Algebra (evaluation_field hM ρ) K''] [Algebra L K''] [IsScalarTower L L'' K'']
    [IsScalarTower L (evaluation_field hM ρ) K''] (a : Fin (g + 1) → Der_100 g M → L''),
    IntermediateField.adjoin L'' (Set.range (algebraMap (evaluation_field hM ρ) K'')) = ⊤ →
    AlgebraicIndependent L'' (fun j : Fin g =>
      specialized_rank_value hM ρ (a j.succ) / specialized_rank_value hM ρ (a 0) : Fin g → K'') →
    FiniteDimensional (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (specialized_rank_value hM ρ (a j.succ) / specialized_rank_value hM ρ (a 0) : K''))) K'' ∧
      Module.finrank (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (specialized_rank_value hM ρ (a j.succ) / specialized_rank_value hM ρ (a 0) : K''))) K'' ≤ δ

def integral_specialization_condition_1 {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (y : Der_100 g M → L)
    (N₁ : ℕ) : Prop :=
  ∃ m₀ : AffineFunctionFieldModel L (evaluation_field hM ρ) g, affine_model_bound_condition hM ρ y m₀ N₁ ∧
    ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
      (ε : Der_100 g M → ℂ) (κ : ℂ), Siegel_1 τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
      RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε ∧
      (fun c => ε c * theta_value_at_level M τ' (σ c)) = κ • (s ∘ y) ∧
      ∀ᵐ z, evaluation_field_comparison hM m₀ s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def uniform_level_condition (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        period_relation_ideal_base_change L i τ M →
        ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (_ : Algebra L L₁) (i₁ : L₁ →+* ℂ),
          i₁.comp (algebraMap L L₁) = i ∧ Module.finrank L L₁ ≤ 4 ∧
          ∀ (F₁ : Type) [Field F₁] [Algebra L₁ F₁]
            (ρ₁ : MvPolynomial (Der_100 g M) L₁ →ₐ[L₁] F₁), period_evaluation_compatible L₁ i₁ τ M F₁ ρ₁ →
            integral_specialization_condition_1 hM ρ₁ (algebraMap L L₁ ∘ y) N₁

def dedekind_height_threshold (g M : ℕ) (b₀ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    b₀ ≤ (⨆ c, ‖theta_value_at_level M τ c‖) ^ 4 * (τ.map Complex.im).det

def uniform_degree_condition_1 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ), Siegel_1 τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε →
          ∀ k : evaluation_field hM ρ, (∃ c : ℂ, ∀ᵐ z, twisted_period_evaluation s τ' σ ε ρ (k : F) z = c) →
            k ∈ Set.range (algebraMap L (evaluation_field hM ρ))

def theta_degree_condition_2 (g M : ℕ) (hM : 0 < M) (δ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → rank_evaluation_degree_condition hM ρ δ

def positive_level_condition_1 (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ), Siegel_1 τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε → rank_permutation_multiplier_condition hM ρ s τ' σ ε

def dedekind_field_condition_9 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N₁ δ : ℕ) (b₀ : ℝ), 0 < N₁ ∧ 0 < b₀ ∧ uniform_level_condition g M hM N₁ ∧
      dedekind_height_threshold g M b₀ ∧ uniform_degree_condition_1 g M hM ∧
      theta_degree_condition_2 g M hM δ ∧ positive_level_condition_1 g M hM

def twisted_period_eval_on_scalars : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ),
    Siegel_1 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε →
    ∀ a : L, ∀ᵐ z, twisted_period_evaluation s τ' σ ε ρ (algebraMap L F a) z = s a

def dedekind_prime_condition_42 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ)
    (m m' : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (e : evaluation_field hM ρ),
    Siegel_1 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε →
    AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum m = e • AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum m' →
    ∀ᵐ z, evaluation_field_comparison hM m s τ' σ ε z =
      twisted_period_evaluation s τ' σ ε ρ (e : F) z * evaluation_field_comparison hM m' s τ' σ ε z

def height_one_factorization_condition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ)
    (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (c : ℂ),
    Siegel_1 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε →
    rank_permutation_multiplier_condition hM ρ s τ' σ ε → (∀ᵐ z, evaluation_field_comparison hM m s τ' σ ε z = c) →
    ENNReal.ofReal (τ'.map Complex.im).det * (‖c‖₊ : ENNReal) ^ 2 ≤ m.archimedean_contribution s

def dedekind_specialization_hypothesis : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ)
    (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g),
    Siegel_1 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε →
    rank_permutation_multiplier_condition hM ρ s τ' σ ε → m.Regular_1 → ∃ c : ℂ, ∀ᵐ z, evaluation_field_comparison hM m s τ' σ ε z = c

def period_neighborhood_integrality_condition : Prop :=
  ∀ (g : ℕ) (P Q : (Fin g → ℂ) → ℂ), Differentiable ℂ P → Differentiable ℂ Q → (∀ᵐ z, Q z ≠ 0) →
    (∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤) →
    ∃ H : (Fin g → ℂ) → ℂ, Differentiable ℂ H ∧ ∀ z, P z = H z * Q z

def periodic_quotient_locally_square_integrable : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ)
    (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g),
    Siegel_1 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε →
    rank_permutation_multiplier_condition hM ρ s τ' σ ε → m.Regular_1 →
    ∃ P Q : (Fin g → ℂ) → ℂ, Differentiable ℂ P ∧ Differentiable ℂ Q ∧ (∀ᵐ z, Q z ≠ 0) ∧
      (∀ᵐ z, evaluation_field_comparison hM m s τ' σ ε z = P z / Q z) ∧
      (∀ p q, ∀ᵐ z, P (z + period_lattice_vector_3 τ' M p q) * Q z =
        P z * Q (z + period_lattice_vector_3 τ' M p q)) ∧
      ∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤

def period_neighborhood_dedekind_hypothesis : Prop :=
  period_neighborhood_integrality_condition → periodic_quotient_locally_square_integrable → dedekind_specialization_hypothesis

def dedekind_field_constraint : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ)
    (m m₀ : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (c₀ : ℂ),
    Siegel_1 τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ ε →
    rank_permutation_multiplier_condition hM ρ s τ' σ ε →
    (∀ k : evaluation_field hM ρ, (∃ c : ℂ, ∀ᵐ z, twisted_period_evaluation s τ' σ ε ρ (k : F) z = c) →
      k ∈ Set.range (algebraMap L (evaluation_field hM ρ))) →
    c₀ ≠ 0 → (∀ᵐ z, evaluation_field_comparison hM m₀ s τ' σ ε z = c₀) → m.Regular_1 →
    ∃ a : L, a ≠ 0 ∧ AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum m = algebraMap L (evaluation_field hM ρ) a • AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum m₀

def dedekind_constraint_of_prime_and_specialization : Prop :=
  dedekind_prime_condition_42 → dedekind_specialization_hypothesis → dedekind_field_constraint

def archimedean_log_bound_of_det_bound : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (y : Der_100 g M → L) (a : L) (κ : ℂ) (b₀ : ℝ)
    (A : ENNReal), a ≠ 0 → 0 < b₀ → (∀ c, ‖ε c‖ = 1) →
    (fun c => ε c * theta_value_at_level M τ' (σ c)) = κ • (s ∘ y) →
    b₀ ≤ (⨆ c, ‖theta_value_at_level M τ' c‖) ^ 4 * (τ'.map Complex.im).det → A ≠ ⊤ →
    ENNReal.ofReal (τ'.map Complex.im).det *
        (‖s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g‖₊ : ENNReal) ^ 2 ≤ A →
    Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) ≤
      (1 / 2 : ℝ) * Real.log A.toReal

def base_change_volume_forms_proportional : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m m₀ : AffineFunctionFieldModel L K g)
    (a : L) (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L L' K'] [IsScalarTower L K K'],
    AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum m = algebraMap L K a • AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum m₀ →
    m.base_change_volume_form L' K' = algebraMap L K' a • m₀.base_change_volume_form L' K'

def relative_place_values_lower_bound_1 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : Der_100 g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (m m₀ : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (a : L) (N₁ δ : ℕ),
    ρ (X (standard_derivation_conditions hM)) ≠ 0 → y ≠ 0 → a ≠ 0 → 0 < N₁ → affine_model_bound_condition hM ρ y m₀ N₁ →
    rank_evaluation_degree_condition hM ρ δ →
    AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum m = algebraMap L (evaluation_field hM ρ) a • AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum m₀ →
    ∀ (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
      (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (evaluation_field hM ρ) K']
      [IsScalarTower L L' K'] [IsScalarTower L (evaluation_field hM ρ) K']
      (w' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap
        (IsScalarTower.toAlgHom L (evaluation_field hM ρ) K') (IsScalarTower.toAlgHom L L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap (evaluation_field hM ρ) K')) = ⊤ →
      IsAbovePlace_1 w w' →
      ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
        (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
        (m.relative_place_values w w' O).Nonempty ∧ ∀ t ∈ m.relative_place_values w w' O,
          Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
            Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t

def local_height_contribution_lower_bounds : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → integral_specialization_condition_1 hM ρ y N₁ →
        ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          ∃ a : L, a ≠ 0 ∧
            (∀ w : HeightOneSpectrum (𝓞 L),
              ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.local_height_contribution w) ∧
            ∀ s : L →+* ℂ,
              ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archimedean_contribution s)

def relative_place_bound_of_ideal_estimates : Prop :=
  number_field_integrality_condition_3 → number_field_integral_extension_condition → number_field_ideal_condition → relative_place_values_lower_bound → base_change_volume_forms_proportional →
    relative_place_values_lower_bound_1

def period_compatible_compositum_condition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (i₁ : L₁ →+* ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
    Siegel_1 τ → i₁.comp (algebraMap L L₁) = i → period_evaluation_compatible L i τ M F ρ →
    period_relation_ideal_base_change L i τ M →
    (∀ k : evaluation_field hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (evaluation_field hM ρ))) →
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra L₁ F₁)
      (ρ₁ : MvPolynomial (Der_100 g M) L₁ →ₐ[L₁] F₁)
      (φ : evaluation_field hM ρ →+* evaluation_field hM ρ₁),
      period_evaluation_compatible L₁ i₁ τ M F₁ ρ₁ ∧ period_relation_ideal_base_change L₁ i₁ τ M ∧
        IsCompositum_1 (algebraMap L L₁) (algebraMap L (evaluation_field hM ρ))
          (algebraMap L₁ (evaluation_field hM ρ₁)) φ

def dedekind_integrality_condition_23 : Prop :=
  ∀ (L L₁ : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁] (ι : Type)
    [Fintype ι] (y : ι → L),
    Height.logHeight (algebraMap L L₁ ∘ y) = Module.finrank L L₁ * Height.logHeight y

end w_arith.AbelianHeights_1
