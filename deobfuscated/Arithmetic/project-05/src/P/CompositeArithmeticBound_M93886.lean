module
public import P.Kappa40_M96122

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def number_field_finite_family_condition_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K) (x : Fin n → K), 0 ≤ linear_forms_height L x

def number_field_finite_family_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n ≤ q → linear_forms_independence_condition L →
    ∀ j, L j ≠ 0

def finite_family_bound_condition (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n < q → linear_forms_independence_condition L →
    ∀ x : Fin n → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) →
    ∃ (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin q) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin q),
      Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 ∧
      (q : ℝ) * affineHeight_1 x ≤ linear_forms_place_weight L T h_loc_6440 arithmetic_parameter_bound_3 x + linear_forms_height L x -
        (n.choose 2 : ℝ) * (Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ)) + C n q * log_height_linear_family L

def composite_arithmetic_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (n q d t : ℕ) : ℕ :=
  max (A n q d (2 * t + 1)) (2 * (t + 1) * C n q + 1)

end w_arith.Roth_1.Subspace_1
