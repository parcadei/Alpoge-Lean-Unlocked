module
public import P.EtaleSolution_M71087
public import P.IntegralZeroSetBounds_M82356

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField IsDedekindDomain Module

def projective_endomorphism_lower_bound : Prop :=
  ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x : F, x ≠ 0 → ¬ IsOfFinOrder x → c ≤ ht x

def dedekind_extension_condition_67 : Prop := w_arith.erdos_szemeredi_conjecture_1.dedekind_field_condition → projective_endomorphism_lower_bound

def dedekind_field_condition_37 : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ x y : F, x ^ n + y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def dedekind_extension_property_2 : Prop := epsilon_bound_condition 1 → dedekind_field_condition_37

def dedekind_extension_condition_23 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, a ≠ 0 → b ≠ 0 → ∀ n : ℕ, C * (1 + ht a + ht b) ≤ n →
      a * x ^ n + b * y ^ n = 1 → x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def dedekind_extension_criterion_1 : Prop := epsilon_bound_condition 1 → dedekind_extension_condition_23

def global_order_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Finset F) (x : F), (∀ z ∈ s, z ≠ 0) → x ≠ 0 →
    x ≠ 1 → (∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) →
      ∃ z ∈ s, v.valuation F z ≠ 1) →
    logarithmicRadical_1 x ≤ 2 * ∑ z ∈ s, ht z

def number_field_prime_bound_9 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ a b x y : F, IntermediateField.adjoin ℚ {a, b, x, y} = ⊤ → a ≠ 0 → b ≠ 0 → ∀ n : ℕ,
      C * (1 + ht a + ht b) ≤ n → a * x ^ n + b * y ^ n = 1 →
        x * y = 0 ∨ (IsOfFinOrder x ∧ IsOfFinOrder y)

def dedekind_extension_hypothesis_2 : Prop :=
  global_order_condition → w_arith.erdos_szemeredi_conjecture_1.number_ring_ideal_factorization_condition → projective_endomorphism_lower_bound → epsilon_bound_condition 1 → number_field_prime_bound_9

def number_field_prime_condition_14 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] (z : K),
    ht (algebraMap K F z) = ht z

def dedekind_extension_relation : Prop := number_field_prime_condition_14 → number_field_prime_bound_9 → dedekind_extension_condition_23

def dedekind_extension_bound_5 : Prop := number_field_prime_bound_9 → dedekind_field_condition_37

end Corollaries_1
