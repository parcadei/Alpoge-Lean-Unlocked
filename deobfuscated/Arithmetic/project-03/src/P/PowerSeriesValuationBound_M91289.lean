module
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition
open NumberField IsDedekindDomain
open scoped Nat

def ordered_multiindex_derivation {L K : Type} [CommRing L] [CommRing K] [Algebra L K] {g : ℕ}
    (D : Fin g → Derivation L K K) (α : Fin g →₀ ℕ) : K →ₗ[L] K :=
  (List.ofFn fun j => (D j : K →ₗ[L] K) ^ α j).prod

def dedekind_number_field_condition_19 : Prop := ∀ (L K : Type) [CommRing L] [CommRing K] [Algebra L K] (g : ℕ)
  (D : Fin g → Derivation L K K) (α : Fin g →₀ ℕ) (x y : K),
  ordered_multiindex_derivation D α (x * y) = ∑ p ∈ Finset.antidiagonal α,
    ((∏ j, (α j).choose (p.1 j) : ℕ) : K) * (ordered_multiindex_derivation D p.1 x * ordered_multiindex_derivation D p.2 y)

def power_series_valuation_bound_1 {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] {g : ℕ} (v : Valuation L Γ)
    (F : MvPowerSeries (Fin g) L) (a : Γ) : Prop :=
  (∀ β, v (MvPowerSeries.coeff β F) ≤ a) ∧ ∃ α, v (MvPowerSeries.coeff α F) = a

def dedekind_local_condition_2 : Prop := ∀ (L Γ : Type) [Field L] [LinearOrderedCommGroupWithZero Γ] (g : ℕ) (v : Valuation L Γ)
  (F G : MvPowerSeries (Fin g) L) (a b : Γ), power_series_valuation_bound_1 v F a → power_series_valuation_bound_1 v G b → power_series_valuation_bound_1 v (F * G) (a * b)

def dedekind_extension_condition_11 : Prop := ∀ (L : Type) [Field L] [NumberField L] (g l : ℕ) (w : HeightOneSpectrum (𝓞 L)),
  l.Prime → (l : 𝓞 L) ∈ w.asIdeal → ∀ α : Fin g →₀ ℕ,
    w.valuation L ((l : L) ^ (2 * α.degree)) ≤ w.valuation L (l : L) ^ α.degree * w.valuation L (∏ j, ((α j)! : L))

def exists_integral_polynomial_value_multiple : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (u : Fin g → K) (R : Subring K),
  Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range u)) K → (∀ i, u i ∈ R) →
  (∀ c : 𝓞 L, algebraMap L K c ∈ R) → ∀ r ∈ R, r ≠ 0 → ∃ P : MvPolynomial (Fin g) (𝓞 L), P ≠ 0 ∧
    ∃ y ∈ R, MvPolynomial.aeval u (MvPolynomial.map (algebraMap (𝓞 L) L) P) = r * y

def dedekind_weight_condition_1 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g l E : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (R : Subring K) (u : Fin g → R) (D : Fin g → Derivation L K K) (ev : R →+* L),
  l.Prime → (l : 𝓞 L) ∈ w.asIdeal → (∀ c : L, w.valuation L c ≤ 1 → ∃ h : algebraMap L K c ∈ R, ev ⟨_, h⟩ = c) →
  (∀ r, w.valuation L (ev r) ≤ 1) → (∀ i j, D j (u i) = if i = j then (l : K) ^ E else 0) →
  (∀ j, ∀ r ∈ R, D j r ∈ R) → ∃ τ : R →+* MvPowerSeries (Fin g) L,
    (∀ (c : L) (h : algebraMap L K c ∈ R), w.valuation L c ≤ 1 → τ ⟨_, h⟩ = MvPowerSeries.C c) ∧
    (∀ i, τ (u i) = MvPowerSeries.C (ev (u i)) + MvPowerSeries.C ((l : L) ^ (E + 2)) * MvPowerSeries.X i) ∧
    ∀ r α, w.valuation L (MvPowerSeries.coeff α (τ r)) ≤ w.valuation L (l : L) ^ α.degree

end w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition
