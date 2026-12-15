module
public import P.AnalyticMatrixBoundTransfer_M01925

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField MeasureTheory

def level_characteristic_condition (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ →
          ∀ (b : Der_100 g M) (φ : affine_chart_to_sections hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (affine_chart_to_sections hM ρ b) a) = i a) →
              haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
              UniqueFactorizationMonoid (Localization.AtPrime (RingHom.ker φ))

def level_period_condition (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ →
          ∀ (b : Der_100 g M) (φ : affine_chart_to_sections hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (affine_chart_to_sections hM ρ b) a) = i a) →
            ∀ z₀ : Fin g → ℂ,
            (∀ k : affine_chart_to_sections hM ρ b, IsAlgebraic L (k : evaluation_field hM ρ) →
              ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
                ((k : evaluation_field hM ρ) : F) z = φ k) →
            the_102 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                the_102 M τ z₀ c / the_102 M τ z₀ b) →
            haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
            ∀ s t : affine_chart_to_sections hM ρ b, t ≠ 0 →
              IsRelPrime (algebraMap (affine_chart_to_sections hM ρ b) (Localization.AtPrime (RingHom.ker φ)) s)
                (algebraMap (affine_chart_to_sections hM ρ b) (Localization.AtPrime (RingHom.ker φ)) t) →
              (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)), IsOpen U ∧ z₀ ∈ U ∧
                AnalyticOnNhd ℂ H U ∧ ∀ᵐ z ∂(volume.restrict U),
                  twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ
                    (((s : evaluation_field hM ρ) / (t : evaluation_field hM ρ) :
                      evaluation_field hM ρ) : F) z = H z) →
              φ t ≠ 0

def analytic_number_field_hypothesis : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    level_characteristic_condition g M hM ∧ level_period_condition g M hM) → analytic_number_field_condition_3

end w_arith.AbelianHeights_1
