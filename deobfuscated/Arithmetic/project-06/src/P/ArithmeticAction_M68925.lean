module
public import Mathlib

@[expose] public section

open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real
open scoped Classical MatrixGroups

namespace GaloisImages_1

def ExplicitBounds_1 (A E : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ 12 / 11 *
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) +
    A * (log |(discr F : ℝ)| + finrank ℚ F * (1 + log (finrank ℚ F)) ^ E)

variable {F : Type} [Field F]

abbrev FieldPointFunctor (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def arithmeticAction_1 (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    FieldPointFunctor W →+ FieldPointFunctor W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def WithoutComplexMultiplication_1 (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def ContainsSpecialLinear_1 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ FieldPointFunctor W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, arithmeticAction_1 W σ (e v) = e (g.1 *ᵥ v)

def Full_1 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ FieldPointFunctor W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, arithmeticAction_1 W σ (e v) = e (g.1 *ᵥ v)

def is_surjective_mod_prime (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ FieldPointFunctor W) (φ : Matrix (Fin 2) (Fin 2) (ZMod p)), Function.Injective e ∧
    φ.trace = 0 ∧ φ.det ≠ 0 ∧ ∀ σ, ∃ M, (∀ v, arithmeticAction_1 W σ (e v) = e (M *ᵥ v)) ∧ (M * φ = φ * M ∨ M * φ = -(φ * M))

def serre_uniformity_at_prime (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ T : FieldPointFunctor W, addOrderOf T = p ∧ ∀ σ, arithmeticAction_1 W σ T ∈ AddSubgroup.zmultiples T

def Uniform_1 (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic], WithoutComplexMultiplication_1 W → ∀ p : ℕ, p.Prime →
    (c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear_1 W p ∧ (¬(p : ℤ) ∣ discr F → Full_1 W p)) ∧
      (c * finrank ℚ F ^ 2 < p → (ContainsSpecialLinear_1 W p ∨ serre_uniformity_at_prime W p) ∧ ¬is_surjective_mod_prime W p)

def PolynomialProjectionFamily : Prop := ∀ A E : ℕ, ExplicitBounds_1 A E → Uniform_1 ((A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)))

end GaloisImages_1
