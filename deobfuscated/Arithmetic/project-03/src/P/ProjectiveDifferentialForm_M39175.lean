module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

def projective_differential_form (L' : Type) {K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (f : Fin (g + 1) → K') : ⋀[K']^g Ω[K'⁄L'] :=
  ∑ k : Fin (g + 1), ((-1 : K') ^ (k : ℕ) * f k) •
    exteriorPower.ιMulti K' g (fun j : Fin g => KaehlerDifferential.D L' K' (f (k.succAbove j)))

def theta_derivative_coordinate (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → Der_100 g M) (b : Der_100 g M) : ℂ :=
  period_frame_value M τ z I / ((2 * Real.pi * Complex.I) ^ g * theta_value_at_level M τ b ^ 2)

def sum_rank_index (g M : ℕ) : Der_100 g M ⊕ Der_100 g M → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

def scaled_theta_derivative_monic_relation (g M N₁ : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → Der_100 g M) (b : Der_100 g M),
    ∃ (n : ℕ) (d : Fin n → MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℤ),
      (∀ j, (d j).IsWeightedHomogeneous (sum_rank_index g M) ((j + 1) * (g + 1))) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → theta_value_at_level M τ b ≠ 0 → ∀ z : Fin g → ℂ,
        (N₁ * theta_derivative_coordinate M τ z I b) ^ n +
          ∑ j : Fin n, aeval (Sum.elim (fun c => theta_value_at_level M τ c / theta_value_at_level M τ b)
            (fun c => the_102 M τ z c)) (d j) *
            (N₁ * theta_derivative_coordinate M τ z I b) ^ (n - 1 - (j : ℕ)) = 0

def projective_form_arithmetic_polynomial_bound : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    scaled_theta_derivative_monic_relation g M N₁

def number_field_coefficient_condition_3 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (f : Fin (g + 1) → K'),
    f 0 ≠ 0 →
      f 0 ^ (g + 1) • exteriorPower.ιMulti K' g
          (fun j : Fin g => KaehlerDifferential.D L' K' (f j.succ / f 0)) =
        projective_differential_form L' f

def number_field_degree_condition_4 : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (ι : Type) [Fintype ι]
    (a : Fin (g + 1) → ι → L') (r : ι → K'),
    projective_differential_form L' (fun j => ∑ c, algebraMap L' K' (a j c) * r c) =
      ∑ e : Fin (g + 1) → ι, (∏ j, algebraMap L' K' (a j (e j))) •
        projective_differential_form L' (fun j => r (e j))

def projective_differential_polynomial_condition : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AffineFunctionFieldModel L K g) (ω : ⋀[K]^g Ω[K⁄L]), ∃ e : K, ω = e • m.base_change_volume_form L K

def finite_support_condition_1 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AffineFunctionFieldModel L K g) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (f : Fin (g + 1) → K) (e : K),
    projective_differential_form L f = e • m.base_change_volume_form L K →
      projective_differential_form L' (fun j => algebraMap K K' (f j)) = algebraMap K K' e • m.base_change_volume_form L' K'

def projective_arithmetic_polynomial_condition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F), Siegel_1 τ → period_evaluation_compatible L i τ M F ρ →
    ∀ k : evaluation_field hM ρ,
      (∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (k : F) z = 0) → k = 0

def arithmetic_polynomial_system_condition_1 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F), Siegel_1 τ → period_evaluation_compatible L i τ M F ρ →
    (∀ c, ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (evaluation_coordinate hM ρ c : F) z =
      the_102 M τ z c / the_102 M τ z (standard_derivation_conditions hM)) ∧
    ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι L) (k : ι → evaluation_field hM ρ),
      ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ ((aeval k P : evaluation_field hM ρ) : F)
        z = eval₂ i (fun j => twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (k j : F) z) P

def arithmetic_polynomial_bound_9 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L) (κ : ℂ),
      theta_value_at_level M τ = κ • (i ∘ y) → κ ≠ 0 →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m₀ : AffineFunctionFieldModel L (evaluation_field hM ρ) g,
          (∀ᵐ z, evaluation_field_comparison hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          ∀ (b : Der_100 g M) (e : Fin (g + 1) → Der_100 g M)
            (V : evaluation_field hM ρ), y b ≠ 0 →
            projective_differential_form L (fun j => evaluation_coordinate hM ρ (e j)) =
              V • (algebraMap L (evaluation_field hM ρ) (y b ^ 2) • m₀.base_change_volume_form L _) →
            ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (V : F) z =
              theta_derivative_coordinate M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b /
                the_102 M τ z (standard_derivation_conditions hM) ^ (g + 1)

def arithmetic_specialization_bound : Prop :=
  number_field_coefficient_condition_3 → number_field_degree_condition_4 → projective_differential_polynomial_condition → finite_support_condition_1 →
    projective_arithmetic_polynomial_condition → arithmetic_polynomial_system_condition_1 → arithmetic_polynomial_bound_9 → mv_polynomial_degree_condition_4 →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), 4 ∣ M → scaled_theta_derivative_monic_relation g M N₁ →
      number_field_degree_bound_condition g M hM N₁


def period_frame_monic_theta_relation (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → Der_100 g M,
    ∃ q : Polynomial (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℚ), q.Monic ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), Siegel_1 τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * theta_value_at_level M τ c)
            (fun c => (t : ℂ) * the_102 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (period_frame_value M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def number_field_polynomial_condition_209 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → period_frame_monic_theta_relation g M) →
    projective_form_arithmetic_polynomial_bound

end w_arith.AbelianHeights_1
