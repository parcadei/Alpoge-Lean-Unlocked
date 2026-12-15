module
public import P.WeightedNormMulLe_M37356

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Height Module

namespace Cone

variable (𝒞 : Cone)

def extend_coordinates {L L' : Type} [Field L] [Field L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (t a)) y

def arithmetic_error_bound (g e d : ℕ) (ε : ℝ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
    finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      (∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates t y) G = 0) → (∃ α, aeval (𝒞.extend_coordinates t y) (𝒞.Δ α) ≠ 0) →
      t ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          err (Real.log |(discr L : ℝ)| / finrank ℚ L) (Real.log |(discr L' : ℝ)|)

end Cone

def coordinate_extension_polynomial_condition_1 : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.affine_chart_data g e b → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ,
    𝒞.arithmetic_error_bound g e d ε fun D _ => g * D + C

def coordinate_extension_polynomial_condition : Prop :=
  ∀ (𝒞 : Cone) (g M : ℕ), 𝒞.LatticeThetaFunction g M → ∃ D : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    (∃ f, derivation_divergence M τ f ≠ 0) →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
        (index_equiv_3 : 𝒞.θ ≃ Der_100 g M) (frame_equiv : 𝒞.Φ ≃ Frame g M) (y' : 𝒞.η → L') (κ : ℂ),
        i'.comp (algebraMap L L') = i ∧ finrank L L' ≤ D ∧ κ ≠ 0 ∧ y ≠ 0 ∧
        (∀ G ∈ 𝒞.I, aeval (𝒞.extend_coordinates (y ∘ index_equiv_3) y') G = 0) ∧
        (∃ α, aeval (𝒞.extend_coordinates (y ∘ index_equiv_3) y') (𝒞.Δ α) ≠ 0) ∧
        ∀ f, i' (aeval (𝒞.extend_coordinates (y ∘ index_equiv_3) y') (𝒞.W f)) = κ * derivation_divergence M τ (frame_equiv f)

def relative_height_eq_of_proportional_embeddings : Prop :=
  ∀ (L L₁ L₂ ι ι' : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁]
    [Field L₂] [NumberField L₂] [Algebra L L₂] [Finite ι] [Finite ι'] (i₁ : L₁ →+* ℂ)
    (i₂ : L₂ →+* ℂ) (e : ι ≃ ι') (w₁ : ι → L₁) (w₂ : ι' → L₂) (κ : ℂ),
    i₁.comp (algebraMap L L₁) = i₂.comp (algebraMap L L₂) → κ ≠ 0 →
    (∀ j, i₁ (w₁ j) = κ * i₂ (w₂ (e j))) → relative_height L w₁ = relative_height L w₂

end w_arith.AbelianHeights_1
