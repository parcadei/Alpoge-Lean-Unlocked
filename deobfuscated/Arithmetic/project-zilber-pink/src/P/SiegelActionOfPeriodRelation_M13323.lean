module
public import P.SiegelAction_M33198

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix MvPolynomial

def siegel_action_of_period_relation (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → Siegel_1 τ' → period_matrix_relation_2 M τ τ' →
    ∃ γ, matrix_congruence_condition_1 M γ ∧ τ' = siegel_action γ τ

def matrix_level_condition_1 (g M : ℕ) : Prop :=
  ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    matrix_congruence_condition_1 M γ → Siegel_1 τ → siegel_action γ τ = τ → γ = 1 ∨ γ = -1

def integral_differential_condition (g M : ℕ) [NeZero M] : Prop :=
  (∃ s, characteristic_lift_condition s ∧ characteristic_lift_polynomial (g := g) M s ∉ box_bound_ideal g M) ∧
    ∀ s, characteristic_lift_condition s →
      Algebra.Smooth ℂ
        (Localization.Away (Ideal.Quotient.mk (box_bound_ideal g M) (characteristic_lift_polynomial M s)))

def exists_level_differential_rank_and_integrality : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    siegel_action_of_period_relation g M ∧ matrix_level_condition_1 g M ∧
      (haveI : NeZero M := ⟨hM.ne'⟩; integral_differential_condition g M)

def differential_integral_condition : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → Siegel_1 τ →
      (siegel_action_denominator γ τ).det ≠ 0 ∧ Siegel_1 (siegel_action γ τ)

def differential_integrality_property_2 : Prop :=
  ∀ (g : ℕ) (γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → δ ∈ symplecticGroup (Fin g) ℤ → Siegel_1 τ →
      siegel_action (γ * δ) τ = siegel_action γ (siegel_action δ τ) ∧
        siegel_action (-γ) τ = siegel_action γ τ

def integral_estimate_condition : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → Siegel_1 τ → siegel_action γ τ = τ →
      ∃ k : ℕ, 0 < k ∧ γ ^ k = 1

def derivative_integral_condition_1 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (γ : Matrix ι ι ℤ) (n k : ℕ), 3 ≤ n → 0 < k →
    γ ^ k = 1 → matrix_congruence_condition_2 n γ → γ = 1

def genus_level_condition (g M : ℕ) : Prop :=
  ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, matrix_congruence_condition_1 M γ →
    matrix_congruence_condition_2 3 γ ∨ matrix_congruence_condition_2 3 (-γ)

def integral_differential_hypothesis : Prop :=
  ∀ (g M : ℕ) (c : Der_100 g M) (τ Δ : Matrix (Fin g) (Fin g) ℂ), Δ.IsSymm →
    DifferentiableOn ℂ (fun t : ℂ => theta_value_at_level M (τ + t • Δ) c) {t | Siegel_1 (τ + t • Δ)}

def integral_differential_bound : Prop :=
  ∀ g M : ℕ, (box_bound_ideal g M).IsPrime

def differential_integral_compatibility : Prop :=
  integral_differential_hypothesis → integral_differential_bound

def differential_bound_condition_2 : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (w : B) (u : A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) → IsUnit u →
      algebraMap A B u = w ^ k → Algebra.adjoin A {w} = ⊤ → Algebra.Etale A B

def integral_differential_criterion_1 : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (ι : Type) [Finite ι] (w : ι → B) (u : ι → A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) →
      (∀ i, algebraMap A B (u i) = w i ^ k) → Ideal.span (Set.range u) = ⊤ →
      (∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i) →
      Algebra.adjoin A (Set.range w) = ⊤ → Algebra.Etale A B

def differential_integrality_property_1 : Prop :=
  differential_bound_condition_2 → integral_differential_criterion_1

end w_arith.AbelianHeights_1

