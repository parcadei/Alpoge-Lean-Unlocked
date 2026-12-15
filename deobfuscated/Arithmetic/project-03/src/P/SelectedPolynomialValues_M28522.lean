module
public import P.AbcPolynomialBound_M44426
public import P.ExtensionDegreeBudget_M35475

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def selected_polynomial_values {K : Type} [Field K] {n m : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (ι : Fin m → Fin n) (k : ℕ) : Fin m → K :=
  fun l => (P (ι l)).eval (k : K) * α (ι l) ^ k

def polynomial_height_term {K : Type} [Field K] [NumberField K] {n : ℕ} (e : ℕ) (α : Fin n → K)
    (P : Fin n → Polynomial K) (k : ℕ) : ℝ :=
  abc_polynomial_bound e α P + e * Real.log ((k : ℝ) + 1) + Real.log ((e : ℝ) + 1)

def polynomial_condition_over_number_fields_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ w : InfinitePlace K,
        ∃ (h_loc_6440 : InfinitePlace K → Fin m → Fin (m + 1)) (arithmetic_parameter_bound_3 : FinitePlace K → Fin m → Fin (m + 1)),
          Fra_100 (successor_vector_family m) T h_loc_6440 arithmetic_parameter_bound_3 ∧
            (m : ℝ) * affineHeight_1 y + (w.mult : ℝ) / (Module.finrank ℚ K : ℝ) * Real.log (infiniteNorm_1 w y / w (∑ l, y l)) ≤
              linear_forms_place_weight (successor_vector_family m) T h_loc_6440 arithmetic_parameter_bound_3 y

open Classical in
def number_field_root_condition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ v : FinitePlace K,
        ∃ (h_loc_6440 : InfinitePlace K → Fin m → Fin (m + 1)) (arithmetic_parameter_bound_3 : FinitePlace K → Fin m → Fin (m + 1)),
          Fra_100 (successor_vector_family m) (insert v T) h_loc_6440 arithmetic_parameter_bound_3 ∧
            (m : ℝ) * affineHeight_1 y + Real.log (finite_place_vector_value v y / v (∑ l, y l)) / (Module.finrank ℚ K : ℝ) ≤
              linear_forms_place_weight (successor_vector_family m) (insert v T) h_loc_6440 arithmetic_parameter_bound_3 y ∧
            Real.log (finite_place_finset_weight (insert v T)) ≤
              Real.log (finite_place_finset_weight T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def polynomial_degree_bound_9 (R : ℕ → ℕ → ℕ → ℕ) (n e d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun n' => R n' e d

def selected_values_exponent_criterion : Prop :=
  ∀ R : ℕ → ℕ → ℕ → ℕ, abc_bound_condition_2 R →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), abc_tuple_condition α →
        (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
          ((polynomial_degree_bound_9 R n e d : ℝ) + 1) * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|) ≤ k →
          (∃ i, (P i).eval (k : K) ≠ 0) →
          ∃ (m : ℕ) (ι : Fin m → Fin n), Function.Injective ι ∧ (∀ l, (P (ι l)).eval (k : K) ≠ 0) ∧
            (∀ i, (P i).eval (k : K) ≠ 0 → ∃ l, ι l = i) ∧
            ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, selected_polynomial_values α P ι k l ∧
            (∀ l, selected_polynomial_values α P ι k l ≠ 0) ∧ ∑ l, selected_polynomial_values α P ι k l ≠ 0 ∧
            integer_exponent_condition (Fin.cons (-(∑ l, selected_polynomial_values α P ι k l)) (selected_polynomial_values α P ι k) : Fin (m + 1) → K)

def polynomial_height_term_estimates : Prop :=
  ∀ extension_set_of_finset : ℕ → ℕ, nontorsion_height_lower_bound_spec extension_set_of_finset →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d → 2 ≤ n →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), abc_tuple_condition α →
        (∀ i, (P i).natDegree ≤ e) → ∀ (k m : ℕ) (ι : Fin m → Fin n), Function.Injective ι →
          (∀ l, (P (ι l)).eval (k : K) ≠ 0) →
          1 ≤ (extension_set_of_finset d : ℝ) * affineHeight_1 α ∧
          affineHeight_1 (selected_polynomial_values α P ι k) ≤ k * affineHeight_1 α + m * polynomial_height_term e α P k ∧
          (2 ≤ m → (k : ℝ) ≤ extension_set_of_finset d * (affineHeight_1 (selected_polynomial_values α P ι k) + 2 * polynomial_height_term e α P k)) ∧
          (∃ T : Finset (FinitePlace K),
            (∀ v : FinitePlace K, (∃ l l', v (selected_polynomial_values α P ι k l) ≠ v (selected_polynomial_values α P ι k l')) → v ∈ T) ∧
              Real.log (finite_place_finset_weight T) ≤ 4 * d * m * polynomial_height_term e α P k) ∧
          (∀ (w : InfinitePlace K) (l : Fin m),
            Real.exp (-(d * polynomial_height_term e α P k)) ≤ w ((P (ι l)).eval (k : K))) ∧
          (∀ (v : FinitePlace K) (l : Fin m),
            Real.exp (-(d * polynomial_height_term e α P k)) ≤ v ((P (ι l)).eval (k : K))) ∧
          0 ≤ polynomial_height_term e α P k ∧
          polynomial_height_term e α P k ≤
            (1 + e) * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1)

def number_field_polynomial_complexity_bound (s c n e d t : ℕ) : ℕ :=
  (2 * (6 * c * (t + 1) * d * n ^ 3 * (1 + e)) + (6 * c * (t + 1) * d * n ^ 3 * e) ^ 2 + 1) +
    (2 * (c * s + 2 * c * (1 + e)) + (2 * c * e) ^ 2 + 1)

def weighted_height_error_criterion : Prop :=
  ∀ (a s c n e d t m : ℕ) (k X E Y ha hy N : ℝ), number_field_polynomial_complexity_bound s c n e d t ≤ a → (a : ℝ) * X ≤ k →
    1 ≤ d → 1 ≤ m → m ≤ n → 1 ≤ X → 0 ≤ E → 0 ≤ Y → E + Y ≤ (1 + e) * X + e * Real.log (k + 1) →
    1 ≤ (c : ℝ) * ha → hy ≤ k * ha + m * E → (2 ≤ m → k ≤ c * (hy + 2 * E)) → N ≤ 4 * d * m * (E + Y) →
      (2 ≤ m → (s : ℝ) * X < hy) ∧
        d * E + d * hy / (((4 * d * (t + 1) : ℕ) : ℝ) + 1) + (m.choose 2 : ℝ) * N ≤ 1 / ((t : ℝ) + 1) * k * ha

def polynomial_complexity_bound_from_ternary_map (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun m => A m d (4 * d * (t + 1))

def polynomial_extension_bound_2 (A R : ℕ → ℕ → ℕ → ℕ) (extension_set_of_finset : ℕ → ℕ) (n e d t : ℕ) : ℕ :=
  number_field_polynomial_complexity_bound (polynomial_complexity_bound_from_ternary_map A n d t) (extension_set_of_finset d) n e d t + polynomial_degree_bound_9 R n e d + 1

end w_arith.Roth_1.Subspace_1
