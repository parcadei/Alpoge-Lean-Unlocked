module
public import P.ComplexLevelCoefficient_M43957

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def twisted_theta_coordinates (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) (z : Fin g → ℂ) :
    Der_100 g M → ℂ :=
  fun c => ε c * the_102 M τ z (σ c)

def coordinate_derivation_condition {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) : Prop :=
  ∀ p : Der_100 g M → ℂ, p ≠ 0 → (∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0) →
    ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ p = κ • twisted_theta_coordinates M τ σ ε z

def evaluation_field_affine_model_condition {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}
    (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g) : Prop :=
  (∀ c, evaluation_coordinate hM ρ c ∈ m.ring) ∧
    ∀ r ∈ m.ring, ∃ (d : ℕ) (A B : MvPolynomial (Der_100 g M) L), A.IsHomogeneous d ∧
      B.IsHomogeneous d ∧ ρ B ≠ 0 ∧ ((r : evaluation_field hM ρ) : F) = ρ A / ρ B ∧
      ∃ β ∈ m.ring, ((β : evaluation_field hM ρ) : F) = ρ (X (standard_derivation_conditions hM)) ^ d / ρ B

def number_field_differential_condition_3 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ), Siegel_1 τ →
    MeasurableSet (period_neighborhood τ r) ∧ volume (period_neighborhood τ r) < ⊤

def arithmetic_derivation_condition_1 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → Siegel_1 τ → ∀ u : Fin g → ℂ,
    ∃ p q : Fin g → ℤ, u + period_lattice_vector_3 τ M p q ∈ period_neighborhood τ M

def derivation_rank_bound : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ), 0 < M → Siegel_1 τ → ∀ (u : Fin g → ℂ) (p q : Fin g → ℤ),
    ∃ e : ℂ, e ≠ 0 ∧ twisted_theta_coordinates M τ σ ε (u + period_lattice_vector_3 τ M p q) =
      e • twisted_theta_coordinates M τ σ ε u

def number_field_differential_condition_5 : Prop :=
  ∀ (g : ℕ) (U A : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
    IsOpen U → MeasurableSet A → DifferentiableOn ℂ X U → ContinuousOn H U →
    ∫⁻ z, ∑' u : {u // u ∈ U ∩ A ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
      ∫⁻ u in U ∩ A, (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 * (‖H u‖₊ : ENNReal) ^ 2

def theta_value_scalar_transport : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ), (∀ a, φ (i a) = s a) →
    (∀ P : MvPolynomial (Der_100 g M) ℂ,
      (∀ z, eval (fun c => the_102 M τ z c) P = 0) ↔
        ∀ z, eval (twisted_theta_coordinates M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    period_relation_ideal L i τ M = twisted_theta_relation_ideal L s τ' M σ ε ∧
      ∀ (y : Der_100 g M → L) (infinite_place_bounds_1 κ₁ : ℂ), theta_value_at_level M τ = infinite_place_bounds_1 • (i ∘ y) →
        (fun c => ε c * theta_value_at_level M τ' (σ c)) = κ₁ • (φ ∘ theta_value_at_level M τ) →
        (fun c => ε c * theta_value_at_level M τ' (σ c)) = (κ₁ * φ infinite_place_bounds_1) • (s ∘ y)

def coordinate_derivation_of_period_compatibility : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ), (∀ c, ε c ≠ 0) → (∀ a, φ (i a) = s a) →
    period_relation_ideal_base_change L i τ M →
    (∀ P : MvPolynomial (Der_100 g M) ℂ,
      (∀ z, eval (fun c => the_102 M τ z c) P = 0) ↔
        ∀ z, eval (twisted_theta_coordinates M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    (∀ p : Der_100 g M → ℂ, p ≠ 0 →
      (∀ P ∈ period_relation_ideal ℂ (RingHom.id ℂ) τ' M, eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * the_102 M τ' z c) →
    ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
      period_evaluation_compatible L i τ M F ρ → coordinate_derivation_condition ρ s τ' σ ε

def arithmetic_differential_condition : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (v : Der_100 g M → ℂ) (κ : ℂ) (b₀ : ℝ), 0 < b₀ →
    (∀ c, ‖ε c‖ = 1) → b₀ ≤ (⨆ c, ‖theta_value_at_level M τ c‖) ^ 4 * (τ.map Complex.im).det →
    (fun c => ε c * theta_value_at_level M τ (σ c)) = κ • v → κ ≠ 0

def fourier_bound_condition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F), ρ (X (standard_derivation_conditions hM)) ≠ 0 →
    ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g,
      ∃ m' : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.ring ≤ m'.ring ∧
        (∀ j, (m.coord j : evaluation_field hM ρ) = m'.coord j) ∧
        (m.coeff : evaluation_field hM ρ) = m'.coeff ∧ evaluation_field_affine_model_condition hM m'

def arithmetic_differential_condition_6 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g),
    Siegel_1 τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    coordinate_derivation_condition ρ s τ σ ε → evaluation_field_affine_model_condition hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ DifferentiableOn ℂ X U ∧ DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = evaluation_field_comparison hM m s τ σ ε u) ∧
      ∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ period_neighborhood τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2

def arithmetic_differential_condition_5 : Prop :=
  arithmetic_derivation_condition_1 → derivation_rank_bound → arithmetic_differential_condition_6

def differential_approximation_condition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (c : ℂ),
    Siegel_1 τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    coordinate_derivation_condition ρ s τ σ ε → evaluation_field_affine_model_condition hM m →
    (∀ᵐ z, evaluation_field_comparison hM m s τ σ ε z = c) →
    m.archimedean_contribution s ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (period_neighborhood τ M)

def number_field_derivative_condition : Prop :=
  number_field_differential_condition_3 → number_field_differential_condition_5 → arithmetic_differential_condition_6 → differential_approximation_condition

def differential_height_condition : Prop :=
  ∀ (M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 0 M) L →ₐ[L] F), ρ (X (standard_derivation_conditions hM)) ≠ 0 →
    ∃ m : AffineFunctionFieldModel L (evaluation_field hM ρ) 0, m.Regular_1

def number_field_differential_condition_17 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∃ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1

def number_field_differential_condition_1 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∃ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g,
          m.Regular_1 ∧ ∃ h : ℝ, m.lang_silverman_constant = (h : EReal)

end w_arith.AbelianHeights_1
