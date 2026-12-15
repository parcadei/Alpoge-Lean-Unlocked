module
public import P.LogHeightLinearFamily_M41196

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def packing_polynomial_condition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (h_loc_6440 w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x ≠ 0) →
      0 < lhs L T h_loc_6440 arithmetic_parameter_bound_3 x ∧
        Real.log (lhs L T h_loc_6440 arithmetic_parameter_bound_3 x) = -((Module.finrank ℚ K : ℝ) * linear_forms_place_weight L T h_loc_6440 arithmetic_parameter_bound_3 x)

def fueter_polya_bound_condition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < relativeLogHeight_1 x

def list_height_and_log_norm_bounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ listHeight_1 L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (finite_place_finset_weight T) ∧ ∀ r, affineHeight_1 (L r) ≤ listHeight_1 L

def packing_polynomial_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    integer_exponent_condition x → ∃ (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin (n + 1))
      (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin (n + 1)), Fra_100 (successor_vector_family n) T h_loc_6440 arithmetic_parameter_bound_3 ∧
      Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ) = coordinate_height_2 x ∧
      ((n : ℝ) + 1) * affineHeight_1 x - n * Real.log n ≤ linear_forms_place_weight (successor_vector_family n) T h_loc_6440 arithmetic_parameter_bound_3 (fun j : Fin n => x j.succ)

def pairing_polynomial_fueter_polya_conjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    integer_exponent_condition x →
      affineHeight_1 (fun j : Fin n => x j.succ) ≤ affineHeight_1 x ∧ affineHeight_1 x ≤ affineHeight_1 (fun j : Fin n => x j.succ) + Real.log n

def fueter_polya_condition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), log_height_linear_family (successor_vector_family (K := K) n) = 1 + Real.log |(discr K : ℝ)|

def packing_degree_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)

def kappa40_1 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end w_arith.Roth_1.Subspace_1
