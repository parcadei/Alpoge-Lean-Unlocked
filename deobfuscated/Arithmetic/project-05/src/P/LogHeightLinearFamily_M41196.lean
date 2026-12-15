module
public import P.TransferDerivationBounds_M47247

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def log_height_linear_family {R : ℕ} (L : Fin R → Fin n → K) : ℝ := 1 + listHeight_1 L + Real.log |(discr K : ℝ)|

def linear_forms_place_weight {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  ((∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm_1 w x / w (L (h_loc_6440 w i) ⬝ᵥ x))) +
    ∑ v ∈ T, ∑ i : Fin n, Real.log (finite_place_vector_value v x / v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ)

def linear_form_family_bound (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight_1 y ≤ A * log_height_linear_family L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * log_height_linear_family L < affineHeight_1 x →
      ∀ (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R),
        Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
        linear_forms_place_weight L T h_loc_6440 arithmetic_parameter_bound_3 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight_1 x +
          (n.choose 2 : ℝ) * (Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ))

def independent_forms_condition : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, linear_form_family_bound n R d t A
def linear_form_family_bound_spec (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → linear_form_family_bound n R d t (A n R d t)
def uniform_linear_form_condition : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ linear_form_family_bound_spec fun n R d t => A (n, R, d, t)

def linear_form_pair_bound (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight_1 y ≤ B * (1 + listHeight_1 L) → y ⬝ᵥ x ≠ 0) → (A : ℝ) * log_height_linear_family L < affineHeight_1 x →
      ∀ (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R),
        Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
        linear_forms_place_weight L T h_loc_6440 arithmetic_parameter_bound_3 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight_1 x +
          (n.choose 2 : ℝ) * (Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ))

def linear_forms_height_condition : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, linear_form_pair_bound n R d t A (B n)
def combined_independence_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → linear_form_pair_bound n R d t (A n R d t) (B n)
def uniform_independence_condition_1 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    combined_independence_bound (fun n R d t => A (n, R, d, t)) B

def coordinate_height_2 (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)

def integer_exponent_condition (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0

def successor_vector_family (n : ℕ) : Fin (n + 1) → Fin n → K :=
  fun r j => if r = 0 ∨ r = j.succ then 1 else 0

def independence_degree_bound (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → integer_exponent_condition x →
      (A : ℝ) * log_height_linear_family (successor_vector_family (K := K) n) < affineHeight_1 (fun j : Fin n => x j.succ) →
      ∀ (T : Finset (FinitePlace K)) (h_loc_6440 : InfinitePlace K → Fin n → Fin (n + 1))
        (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin (n + 1)), Fra_100 (successor_vector_family n) T h_loc_6440 arithmetic_parameter_bound_3 →
        linear_forms_place_weight (successor_vector_family n) T h_loc_6440 arithmetic_parameter_bound_3 (fun j : Fin n => x j.succ) ≤
          ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight_1 (fun j : Fin n => x j.succ) +
            (n.choose 2 : ℝ) * (Real.log (finite_place_finset_weight T) / (Module.finrank ℚ K : ℝ))

def linear_forms_degree_condition : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, independence_degree_bound n d t A
def linear_independence_bound_spec (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → independence_degree_bound n d t (A n d t)
def exists_computable_independence_bound_1 : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ linear_independence_bound_spec fun n d t => A (n, d, t)

def linear_forms_independence_condition {q : ℕ} (L : Fin q → Fin n → K) : Prop :=
  ∀ s : Fin n → Fin q, Function.Injective s → LinearIndependent K fun i => L (s i)

def linear_forms_height {q : ℕ} (L : Fin q → Fin n → K) (x : Fin n → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      (∑ j : Fin q, Real.log (finite_place_vector_value v x * finite_place_vector_value v (L j) / v (L j ⬝ᵥ x)))) / (Module.finrank ℚ K : ℝ)

def independence_family_bound_1 (n q d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin q → Fin n → K, linear_forms_independence_condition L → ∀ x : Fin n → K, x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight_1 y ≤ A * log_height_linear_family L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * log_height_linear_family L < affineHeight_1 x →
      ((q : ℝ) - n - 1 / ((t : ℝ) + 1)) * affineHeight_1 x ≤ linear_forms_height L x

def linear_forms_rank_condition : Prop := ∀ n q d t : ℕ, 2 ≤ n → ∃ A : ℕ, independence_family_bound_1 n q d t A
def effective_independence_condition (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n q d t : ℕ, 2 ≤ n → independence_family_bound_1 n q d t (A n q d t)
def number_field_linear_independence : Prop := ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ effective_independence_condition fun n q d t => A (n, q, d, t)

def independence_height_bound_1 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → integer_exponent_condition x →
      affineHeight_1 x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * coordinate_height_2 x + A * (1 + Real.log |(discr K : ℝ)|)

def linear_forms_approximation_condition : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, independence_height_bound_1 n d t A
def uniform_independence_bound (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → independence_height_bound_1 n d t (A n d t)
def arithmetic_independence_condition : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ uniform_independence_bound fun n d t => A (n, d, t)

end w_arith.Roth_1.Subspace_1
