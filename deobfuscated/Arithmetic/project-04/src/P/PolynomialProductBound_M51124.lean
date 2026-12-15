import P.ExistsIntegralLiftOfInteger_M71588

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial

def polynomial_support_condition_34 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (augmented_variable_index ι φ s) ≤ trace_projected_ad_mul_ad k ∧ Fintype.card (base_or_paired_fiber_index κ φ s) ≤ trace_projected_ad_mul_ad k ∧ Fintype.card φ ≤ trace_projected_ad_mul_ad k ∧ n ≤ trace_projected_ad_mul_ad k ∧ s ≤ trace_projected_ad_mul_ad k ∧
    k < trace_projected_ad_mul_ad k ∧ 1 ≤ k

def polynomial_product_bound : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (integral_transform_congruence : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), 0 < J → ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ → M ≠ 0 → derivation_finset_prod M ≤ k * J →
  (∀ l, 0 ≤ augmented_variable_weight (s := s) n k τ u l ∧ augmented_variable_weight (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, (∀ f, g j f ≤ trace_projected_ad_mul_ad k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      derivation_finset_prod (eval z (u j f)) ≤ (diagonal_homeomorph k * J) / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ transform_filtered_polynomial k γ j ∧
    transform_filtered_polynomial k γ j + 1 / (trace_projected_ad_mul_ad k : ℝ) ≤ ∑ f, g j f * (derivation_finset_prod (eval z (u j f)) / (diagonal_homeomorph k * J))) ∧
  M' s z u M ≠ 0 ∧ derivation_finset_prod (M' s z u M) ≤ (trace_projected_ad_mul_ad k : ℝ) * (diagonal_homeomorph k * J)

def polynomial_degree_condition_58 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (integral_transform_congruence Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ integral_transform_congruence →
    ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (diagonal_homeomorph k * J) ^ 10 →
  ∀ l : augmented_variable_index ι φ s, e' n k q J τ z u l * Real.log q ≤ augmented_variable_weight n k τ u l * (diagonal_homeomorph k * J) ∧
    Q' * (derivation_finset_prod (y' n k q J z u l) - e' n k q J τ z u l * Real.log q) ≤ diagonal_homeomorph k * J

def polynomial_support_condition_4 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (integral_transform_congruence Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ integral_transform_congruence →
    ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (diagonal_homeomorph k * J) ^ 10 →
  (∀ i : base_or_paired_fiber_index κ φ s, has_negligible_height (trace_projected_ad_mul_ad k) Q' (diagonal_homeomorph k * J) (augmented_polynomial_family n k τ ρ u i) ∧
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (augmented_polynomial_family n k τ ρ u i) = 0) ∧
  ∀ j < s, ∀ f, y' n k q J z u (determinant_equations_of_special_linear s j f) = eval z (u j f)

def polynomial_witness_condition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (integral_transform_congruence : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), 0 < J → ConstantTuple_1.packing_polynomial_bounds s k integral_transform_congruence J z ρ u g τ γ →
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
    (∀ z', weighted_congruence_relation q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
      ConstantTuple_1.weighted_polynomial_family n s (trace_projected_ad_mul_ad k) p z' (augmented_polynomial_family n k τ ρ u) (fun j f => X (determinant_equations_of_special_linear s j f)) g (augmented_variable_weight n k τ u) (transform_filtered_polynomial k γ)) →
    ConstantTuple_1.weighted_polynomial_family n s k p z ρ u g τ γ

end w_arith.E.finsupp_integer_weight_compatibility
