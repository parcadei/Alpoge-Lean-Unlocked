import P.ConstantH_M44363

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial

abbrev augmented_variable_index (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev base_or_paired_fiber_index (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def aeval_sum_eq_zero_iff : augmented_variable_index ι φ s := Sum.inr (Sum.inl ())
def augmented_variable (j : Fin s) (f : φ) (a : Fin 4) : augmented_variable_index ι φ s := Sum.inr (Sum.inr ((j, f), a))

def packing_parameter_bound_1 (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
def inv_forty_mul_sixth_power (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
def trace_projected_ad_mul_ad (k : ℕ) : ℕ := 1000 * k ^ 8
def diagonal_homeomorph (k : ℕ) : ℕ := 4 * k
def exists_integral_lift_of_integer (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(packing_parameter_bound_1 n k : ℝ) * τ l⌉₊
def weighted_degree (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (augmented_variable_index ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (aeval_sum_eq_zero_iff : augmented_variable_index ι φ s)
      (E - Finsupp.weight w a))
    (U.coeff a)
def level_operator_weight (n k : ℕ) : ℝ := (1 / (packing_parameter_bound_1 n k : ℝ) + inv_forty_mul_sixth_power k) / diagonal_homeomorph k
def augmented_variable_weight (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : augmented_variable_index ι φ s → ℝ
  | Sum.inl l => exists_integral_lift_of_integer n k τ l * level_operator_weight n k
  | Sum.inr (Sum.inl _) => level_operator_weight n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (diagonal_homeomorph k : ℝ)), weighted_degree (exists_integral_lift_of_integer n k τ) (u j f) * level_operator_weight n k,
      (1 / 4 + inv_forty_mul_sixth_power k) / diagonal_homeomorph k, (1 / (packing_parameter_bound_1 n k : ℝ) + 2 * inv_forty_mul_sixth_power k) / diagonal_homeomorph k] : Fin 4 → ℝ) a
def transform_filtered_polynomial (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / diagonal_homeomorph k
def determinant_equations_of_special_linear (s : ℕ) (j : ℕ) (f : φ) : augmented_variable_index ι φ s := if h : j < s then augmented_variable ⟨j, h⟩ f 0 else aeval_sum_eq_zero_iff

def polynomial_size_bound_of_real_parameter (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((packing_parameter_bound_1 n k : ℝ) * Real.log q)⌉₊
def augmented_polynomial_family (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    base_or_paired_fiber_index κ φ s → MvPolynomial (augmented_variable_index ι φ s) ℤ
  | Sum.inl i => hom (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (exists_integral_lift_of_integer n k τ) (weighted_degree (exists_integral_lift_of_integer n k τ) (u j f)) (u j f) - X (augmented_variable j f 0) * X
                             (augmented_variable j f 1),
      X (augmented_variable j f 2) * X aeval_sum_eq_zero_iff + X (augmented_variable j f 3) * X (augmented_variable j f 0) - 1] : Fin 2 → MvPolynomial (augmented_variable_index ι φ s) ℤ) a
end

end w_arith.E.finsupp_integer_weight_compatibility

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial

def polynomial_support_condition_34 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (augmented_variable_index ι φ s) ≤ trace_projected_ad_mul_ad k ∧ Fintype.card (base_or_paired_fiber_index κ φ s) ≤ trace_projected_ad_mul_ad k ∧ Fintype.card φ ≤ trace_projected_ad_mul_ad k ∧ n ≤
      trace_projected_ad_mul_ad k ∧ s ≤ trace_projected_ad_mul_ad k ∧
    k < trace_projected_ad_mul_ad k ∧ 1 ≤ k

end w_arith.E.finsupp_integer_weight_compatibility

end

end

namespace w_arith.E.finsupp_integer_weight_compatibility

theorem polynomial_support_condition_holds_4 : polynomial_support_condition_34 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have h_loc_20446 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have h_le_8543 : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [trace_projected_ad_mul_ad, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

end w_arith.E.finsupp_integer_weight_compatibility

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.finsupp_integer_weight_compatibility
open Ari_102 MvPolynomial

namespace polynomial_product_bound

theorem packing_parameter_cast (n k : ℕ) : (packing_parameter_bound_1 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [packing_parameter_bound_1]

theorem lift_le_mul_sq {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : exists_integral_lift_of_integer n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold exists_integral_lift_of_integer
  rw [Nat.ceil_le, packing_parameter_cast]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

end polynomial_product_bound

end w_arith.E.finsupp_integer_weight_compatibility

end

end
