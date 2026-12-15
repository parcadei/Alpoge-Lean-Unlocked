module
public import P.PrescribedLocalFactors_M01398

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def triple_indices (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    fun x => x.1 * x.2.2 = m ∧ x.2.1 < x.2.2

noncomputable def modular_height_1 (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

def finite_place_height_condition : Prop :=
  ∀ l : ℕ, l.Prime → ∃ F : Polynomial ℤ, F.natDegree = 2 * l ∧ F.leadingCoeff = -1 ∧
    F.map (Int.castRingHom (ZMod l)) = -(Polynomial.X ^ l - Polynomial.X) ^ 2 ∧
    ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ triple_indices l, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (modular_discriminant τ) = ∏ x ∈ triple_indices l, (modular_discriminant τ - modular_discriminant (pt x))

def different_ideal_condition_7 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ IsSquare m → ∃ F : Polynomial ℤ, IsUnit F.leadingCoeff ∧
    ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ triple_indices m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (modular_discriminant τ) = ∏ x ∈ triple_indices m, (modular_discriminant τ - modular_discriminant (pt x))

def marked_residue_condition_1 : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℤ), ¬ IsSquare A.det → ∀ τ : ℍ,
    (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1) → IsIntegral ℤ (modular_discriminant τ)

def prime_decomposition_condition_4 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ τ : ℍ, τ ∈ ModularGroup.fd → τ.im ≤ 2 → ∀ pt : ℕ × ℕ × ℕ → ℍ,
    (∀ x ∈ triple_indices m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
    ∑ x ∈ triple_indices m, modular_height_1 (pt x) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m)

end Corollaries_1
