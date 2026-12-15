module
public import P.NumberFieldPairHeight_M36319
public import P.RecursiveIndependenceBound_M48537

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def ratio_height_bound_of_power_sum_zero (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (m : ℕ) (c β : Fin m → K) (k : ℤ), (∀ l, β l ≠ 0) → c ≠ 0 → ∑ l, c l * β l ^ k = 0 →
      ∃ i j, i ≠ j ∧ c i ≠ 0 ∧ c j ≠ 0 ∧
        |(k : ℝ)| * formHeight_1 ![β i / β j] ≤
          2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (formHeight_1 ![c l] + formHeight_1 ![β l]) +
            ideal_bound A m d * (1 + Real.log |(discr K : ℝ)|)

def nontorsion_height_lower_bound_spec (extension_set_of_finset : ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d → ∀ γ : K, γ ≠ 0 →
    (∀ m : ℕ, 0 < m → γ ^ m ≠ 1) → 1 ≤ (extension_set_of_finset d : ℝ) * formHeight_1 ![γ]

def number_field_polynomial_condition_154 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (P : Polynomial K), P.natDegree ≤ e → ∀ k : ℤ,
    formHeight_1 ![P.eval (k : K)] ≤ formHeight_1 (fun j : Fin (e + 1) => P.coeff j) +
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1)

def polynomial_height_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (α : Fin n → K) (l : Fin n), formHeight_1 ![α l] ≤ formHeight_1 α

def polynomial_degree_condition_145 : Prop :=
  ∀ u a b : ℝ, 0 ≤ u → 0 ≤ b → u ≤ a + b * Real.log (u + 1) → u ≤ 2 * a + b ^ 2

def extension_degree_budget (A : ℕ → ℕ → ℕ → ℕ) (extension_set_of_finset : ℕ → ℕ) (n e d : ℕ) : ℕ :=
  2 * extension_set_of_finset d * (2 * (n ^ 2 + 2) * (n + 1 + n * e) + ideal_bound A n d) + (extension_set_of_finset d * (2 * (n ^ 2 + 2) * n * e)) ^ 2

end w_arith.Roth_1.Subspace_1
