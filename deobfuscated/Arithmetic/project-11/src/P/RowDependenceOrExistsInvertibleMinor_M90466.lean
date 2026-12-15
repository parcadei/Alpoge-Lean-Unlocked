import P.TorsionBound_M36443
import P.IntegralConjugateFamily_M50007
import P.ExistsAlgClosedValuationExtension_M94603
import P.ExistsHomogeneousExtension_M82765

section

noncomputable section
namespace w_arith.V.AlgebraicSpecialization_1
open NumberField Module AbcStatement_1 Polynomial Matrix
open Fintype (card)

def row_100 {Φ : Type} {s : ℕ} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : ℚ := (Matrix.of fun a k => μ (I k) a).det

def directional_valuation_estimate {Φ : Type} {s : ℕ} (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) : Prop :=
  ∀ (a : InfinitePlace ℚ → Fin s → Φ) (b : FinitePlace ℚ → Fin s → Φ), (∀ w, row_100 μ (a w) ≠ 0) →
    (∀ w, row_100 μ (b w) ≠ 0) → w_arith.V.adelic_height (row_100 μ) (fun I k => f (I k)) a b ≤ V

def rational_vector_condition {Φ : Type} {s : ℕ} (M : ℕ) (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (v : Fin s → ℚ) : Prop :=
  ∀ (φ : Φ) (q : ℕ), q.Prime → padicNorm q (v ⬝ᵥ μ φ) ≤ if q ∣ M ∨ padicNorm q (f φ) = 1 then 1 else q

def exists_bounded_integral_pairing_partition : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (ν : Φ → Fin s → ℚ) (V : ℝ),
  (∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν)) →
  (∀ b : Nat.Primes → Fin s → Φ, (∀ q, row_100 ν (b q) ≠ 0) → ∑ᶠ q, Real.log (ExplicitBounds_1.LocalArithmetic_1.rational_place_norm (some q) (row_100 ν (b q))) ≤ V) →
    ∃ (C : ℕ) (cl : (Fin s → ℤ) → Fin C), (C : ℝ) ≤ Real.exp V ∧
      ∀ y y', cl y = cl y' → ∀ φ, ∃ t : ℤ, (fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ = t

def exists_distinct_bounded_vectors_same_image : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) (M ρ C : ℕ)
  (exists_bounded_column_map : (Fin s → ℚ) → Fin C), (∀ φ, f φ ≠ 0) → 0 < M → directional_valuation_estimate f μ V → C * M * Real.exp V < ρ ^ s →
    ∃ v v', v ≠ v' ∧ exists_bounded_column_map v = exists_bounded_column_map v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧ rational_vector_condition M f μ (v - v')

def bounded_conjugate_generating_family : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, ExplicitBounds_1.NumberFieldIdeals_1.complex_element_condition m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨ ∃ z, ExplicitBounds_1.NumberFieldIdeals_1.IntegralConjugateFamily m π z ∧
      ‖z‖ ≤ Real.exp ((2 * (n + 1) + ExplicitBounds_1.ArithmeticCoefficients.pairing_degree_bound (n + 1) : ℕ) * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def intermediate_field_of_extension_laws : Prop := ExplicitBounds_1.LocalArithmetic_1.directional_derivative_nonneg_criterion.intermediate_field_iteration_condition → ExplicitBounds_1.LocalArithmetic_1.is_surjective_mod_prime.AbsoluteValueExtensionLaws → exists_bounded_integral_pairing_partition → exists_distinct_bounded_vectors_same_image

end w_arith.V.AlgebraicSpecialization_1
