import P.UnramifiedOutsideWith_M23269
import P.IntegralConjugateFamily_M50007
import P.ExistsHomogeneousExtension_M82765

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition
open w_arith w_arith.Variants_1 w_arith.Variants_1.ExplicitInequalities_1 w_arith.Variants_1.ExplicitInequalities_1.Torsion_1 NumberField Module

def subfield_count_bound (c : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ)
  (m : ℕ), finrank ℚ K = n + 1 → (∀ x, NumberFieldIdeals_1.complex_element_condition m (σ x)) → ∃ α : (Fin (n + 1) →
      Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, NumberFieldIdeals_1.IntegralConjugateFamily m π z ∧ ‖z‖ ≤ Real.exp (c n * (1 + Real.log |(discr K : ℝ)|)) ∧ z
          0 = σ (α π)

def intermediate_field_bound_24 (J₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n c g : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ),
  (J₀ n c g : ℝ) ≤ J → ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, NumberFieldIdeals_1.IntegralConjugateFamily m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ)
        ≤
        Real.exp (J / (g + 1))

def intermediate_degree_bound (n : ℕ) : ℕ := 2 * (n + 1) + ArithmeticCoefficients.pairing_degree_bound (n + 1)

def extension_degree_bound_of_functions (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  2 ^ d ^ d * 3 ^ (J₀ (d - 1) (c (d - 1)) (d ^ d * (g + 1) - 1) + 1)

def intermediate_field_condition_106 : Prop := ∀ (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ), NumberFieldIdeals_1.embedding_condition_of_discr_prime_support →
  subfield_count_bound c → intermediate_field_bound_24 J₀ → uniform_bivariate_bound (extension_degree_bound_of_functions c J₀)

end ExplicitBounds_1.CountingFieldsBounds_1.subgroup_growth_polynomial_condition
