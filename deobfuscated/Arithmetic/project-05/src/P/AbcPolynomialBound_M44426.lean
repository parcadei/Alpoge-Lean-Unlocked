module
public import P.TransferDerivationBounds_M47247
public import P.LogHeightLinearFamily_M41196

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def field_tuple_height (α : Fin n → K) : ℝ := 1 + formHeight_1 α + Real.log |(discr K : ℝ)|

def uniform_complex_degree_bound (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : Fin n → F)
    (x : Fin n → ℤ), ∑ i, σ (α i) * (x i : ℂ) ≠ 0 →
      Real.exp (-((A : ℝ) * field_tuple_height α)) * integer_vector_height x ^ (-((n : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖∑ i, σ (α i) * (x i : ℂ)‖

def rational_abc_condition_9 : Prop := ∀ n d t : ℕ, ∃ A : ℕ, uniform_complex_degree_bound n d t A
def abc_bound_condition_1 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, uniform_complex_degree_bound n d t (A n d t)
def rational_abc_height_condition : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ abc_bound_condition_1 fun n d t => A (n, d, t)

def abc_error_term (r : ℝ) : ℝ := |r - round r|

def abc_degree_threshold_bound (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℝ) (α : Fin n → F),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
      Real.exp (-((A : ℝ) * field_tuple_height α)) ≤
        |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, abc_error_term (q * σ (α i))

def rational_abc_radical_condition : Prop := ∀ n d t : ℕ, ∃ A : ℕ, abc_degree_threshold_bound n d t A
def abc_height_bound_condition (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, abc_degree_threshold_bound n d t (A n d t)
def rational_abc_uniform_condition : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ abc_height_bound_condition fun n d t => A (n, d, t)

def abc_tuple_threshold_bound (k d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : F)
    (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ β : ℂ, Polynomial.aeval β P = 0 → β ≠ σ α →
      Real.exp (-((A : ℝ) * field_tuple_height ![α])) *
          (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖σ α - β‖

def rational_abc_effective_condition : Prop := ∀ k d t : ℕ, ∃ A : ℕ, abc_tuple_threshold_bound k d t A
def abc_radical_bound_condition (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ k d t : ℕ, abc_tuple_threshold_bound k d t (A k d t)
def rational_abc_exponent_condition : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ abc_radical_bound_condition fun k d t => A (k, d, t)

def supported_at_places (T : Finset (FinitePlace K)) (x : K) : Prop := x ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ T → v x = 1

def abc_degree_bound (n d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (T : Finset (FinitePlace K))
    (a x : Fin n → K), (∀ i, supported_at_places T (x i)) → ∑ i, a i * x i = 1 →
      (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      formHeight_1 x ≤ A * (1 + formHeight_1 a + Real.log |(discr K : ℝ)| + Real.log (finite_place_finset_weight T))

def rational_abc_inequality_1 : Prop := ∀ n d : ℕ, ∃ A : ℕ, abc_degree_bound n d A
def abc_inequality_bound (A : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, abc_degree_bound n d (A n d)
def abc_inequality_rat : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ abc_inequality_bound fun n d => A (n, d)

def abc_exponent_bound (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def abc_length_bound (n A : ℕ) : Prop :=
  ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, a i ≠ 0) →
      ∀ i, |(a i : ℝ)| ≤ (2 * (abc_exponent_bound (∏ j, (a j).natAbs) : ℝ)) ^ A

def exists_abc_length_bound : Prop := ∀ n : ℕ, ∃ A : ℕ, abc_length_bound n A
def abc_length_bound_spec (A : ℕ → ℕ) : Prop := ∀ n : ℕ, abc_length_bound n (A n)
def abc_inequality_rationals_1 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ abc_length_bound_spec A

def abc_coefficient_condition {r : ℕ} (μ : Fin r → K) : Prop :=
  ∀ (L : IntermediateField ℚ K) (c : K), c ≠ 0 → (∀ l ∈ L, c * l ∈ Submodule.span ℚ (Set.range μ)) →
    L = ⊥ ∨ (Module.finrank ℚ L = 2 ∧ ∀ φ : L →+* ℂ, ∃ l : L, φ l ≠ starRingEnd ℂ (φ l))

def abc_rank_degree_bound (r d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ μ : Fin r → 𝓞 K,
    LinearIndependent ℚ (fun j => (μ j : K)) → abc_coefficient_condition (fun j => (μ j : K)) →
    ∀ (z : Fin r → ℤ) (m : ℤ), m ≠ 0 → Algebra.norm ℚ (∑ j, (z j : K) * μ j) = m →
      Real.log (integer_vector_height z) ≤
        A * (1 + formHeight_1 (fun j => (μ j : K)) + Real.log |(discr K : ℝ)| + Real.log |(m : ℝ)|)

def rational_abc_condition_4 : Prop := ∀ r d : ℕ, ∃ A : ℕ, abc_rank_degree_bound r d A
def abc_bound_condition (A : ℕ → ℕ → ℕ) : Prop := ∀ r d : ℕ, abc_rank_degree_bound r d (A r d)
def rational_abc_bound_4 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ abc_bound_condition fun r d => A (r, d)

def abc_polynomial_bound (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : ℝ :=
  formHeight_1 α + ∑ i, formHeight_1 (fun j : Fin (e + 1) => (P i).coeff j)

def abc_tuple_condition (α : Fin n → K) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ m : ℕ, 0 < m → (α i / α j) ^ m ≠ 1

def abc_parameter_condition (n e d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    abc_tuple_condition α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℤ,
      ∑ i, (P i).eval (k : K) * α i ^ k = 0 → (∃ i, (P i).eval (k : K) ≠ 0) →
      (|k| : ℝ) ≤ A * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|)

def rational_abc_coprime_condition : Prop := ∀ n e d : ℕ, ∃ A : ℕ, abc_parameter_condition n e d A
def abc_bound_condition_2 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d : ℕ, abc_parameter_condition n e d (A n e d)
def effective_abc_condition : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ abc_bound_condition_2 fun n e d => A (n, e, d)

def abc_extension_threshold_bound (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    abc_tuple_condition α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
      (A : ℝ) * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)|) ≤ k → ∀ (w : InfinitePlace K) (i : Fin n),
      (P i).eval (k : K) ≠ 0 →
      w (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight_1 α) ≤ w (∑ j, (P j).eval (k : K) * α j ^ k)

def rational_abc_condition_1 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, abc_extension_threshold_bound n e d t A
def quaternary_bound_condition (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d t : ℕ, 2 ≤ n → abc_extension_threshold_bound n e d t (A n e d t)
def rational_abc_inequality_6 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ quaternary_bound_condition fun n e d t => A (n, e, d, t)

def abc_relative_threshold_bound (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    abc_tuple_condition α → (∀ i, (P i).natDegree ≤ e) → ∀ (v : FinitePlace K) (k : ℕ),
      (A : ℝ) * (1 + abc_polynomial_bound e α P + Real.log |(discr K : ℝ)| +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ k → ∀ i : Fin n,
      (P i).eval (k : K) ≠ 0 →
      v (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * affineHeight_1 α) ≤ v (∑ j, (P j).eval (k : K) * α j ^ k)

def rational_abc_bound_7 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, abc_relative_threshold_bound n e d t A
def abc_relative_threshold_bound_1 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n e d t : ℕ, 2 ≤ n → abc_relative_threshold_bound n e d t (A n e d t)
def rational_abc_inequality_2 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ abc_relative_threshold_bound_1 fun n e d t => A (n, e, d, t)

def abc_height_threshold_bound (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ a x : Fin (n + 1) → K, (∀ i, a i ≠ 0) → ∑ i, a i * x i = 0 →
      integer_exponent_condition (fun i => a i * x i) →
      affineHeight_1 x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * coordinate_height_2 (fun i => a i * x i) +
        A * (1 + Real.log |(discr K : ℝ)| + affineHeight_1 a)

def rational_abc_bound_condition : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, abc_height_threshold_bound n d t A
def abc_bound_condition_3 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → abc_height_threshold_bound n d t (A n d t)
def exists_computable_abc_bound : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ abc_bound_condition_3 fun n d t => A (n, d, t)

def abc_uniform_constant_bound (n d C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ α : Fin n → F,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ → Real.log |(discr F : ℝ)| ≤ C * (1 + formHeight_1 α)

def rational_abc_conjecture : Prop := ∀ n d : ℕ, ∃ C : ℕ, abc_uniform_constant_bound n d C
def uniform_polynomial_bound_condition_3 (C : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, abc_uniform_constant_bound n d (C n d)
def rational_abc_condition_2 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ uniform_polynomial_bound_condition_3 fun n d => C (n, d)

end w_arith.Roth_1.Subspace_1
