module

public import P.MatrixOrbitCondition_M22951

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

def elliptic_discriminant_condition_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (p : ℕ) (x y : L) (h : W.toAffine.Nonsingular x y), W.Δ ≠ 0 → p.Prime →
    w.valuation L (6 * p : L) = 1 → w.valuation L (W.c₄ ^ 3) ≤ w.valuation L W.Δ →
    p • (Affine.Point.some x y h : W.toAffine.Point) = 0 →
      w.valuation L ((12 * x + W.b₂) ^ 6) ≤ w.valuation L W.Δ ∧
        w.valuation L ((2 * y + W.a₁ * x + W.a₃) ^ 4) ≤ w.valuation L W.Δ

def weierstrass_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (w : HeightOneSpectrum (𝓞 L))
    (p : ℕ) (x₁ y₁ x₂ y₂ : L) (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂), W.Δ ≠ 0 → p.Prime → w.valuation L (6 * p : L) = 1 →
    w.valuation L (W.c₄ ^ 3) ≤ w.valuation L W.Δ →
    p • (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = 0 →
    p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 →
    w.valuation L ((12 * (x₁ - x₂)) ^ 6) < w.valuation L W.Δ →
    w.valuation L ((2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂)) ^ 4) < w.valuation L W.Δ →
      x₁ = x₂ ∧ y₁ = y₂

def weierstrass_local_condition : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (d : ℕ) (t : F) (ϖ : L),
    w.asIdeal.LiesOver v.asIdeal → 0 < d → w.valuation L (d : L) = 1 → t ≠ 0 →
    (d : ℤ) ∣ finite_place_order w (algebraMap F L t) → IsCoprime (d : ℤ) (finite_place_order v t) → finite_place_order w ϖ = 1 →
      ∃ (σ : L ≃ₐ[F] L) (ζ : L), prime_stabilizer_condition w σ ∧ w.valuation L (ζ ^ d - 1) < 1 ∧
        (∀ i : ℕ, 0 < i → i < d → w.valuation L (ζ ^ i - 1) = 1) ∧
        w.valuation L (σ ϖ - ζ * ϖ) < w.valuation L ϖ

def curve_valuation_hypothesis : Prop :=
  elliptic_discriminant_condition_3 → weierstrass_condition → weierstrass_local_condition → elliptic_valuation_condition_3

end Corollaries_1
