module
public import P.NumberFieldPolynomialCondition_M67458

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

def arithmetic_integrality_property_1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ L : ℕ, 0 < L ∧
    L ≤ torsionBound_1 (Module.finrank ℚ K) ∧ ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1

def intermediate_field_height_condition_3 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence_1 k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (β γ : Fin k → K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective β ∧ (∀ j, β j ≠ 0) ∧ IntermediateField.adjoin ℚ (Set.range β) = ⊤ ∧
      (∀ j, number_field_height (β j) ≤ H) ∧ formHeight_1 β ≤ k * H ∧
      (∀ j, number_field_height (γ j) ≤ recurrence_height_bound_1 k H) ∧ ∀ m, (u m : K) = ∑ j, γ j * β j ^ m

def field_generator_condition_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k L hβ hγ : ℕ) (β γ : Fin k → K),
    Function.Injective β → (∀ j, β j ≠ 0) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) →
    (∀ j, number_field_height (β j) ≤ hβ) → (∀ j, number_field_height (γ j) ≤ hγ) → ∀ r : ℕ, r < L →
    ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ abc_tuple_condition α ∧ (∀ s, e s ≠ 0) ∧
      (∀ s, number_field_height (α s) ≤ L * hβ) ∧ (∀ s, number_field_height (e s) ≤ k * (hγ + L * hβ + 1)) ∧
      ∀ m : ℕ, ∑ j, γ j * β j ^ (L * m + r) = ∑ s, e s * α s ^ m

def field_extension_condition_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K),
    formHeight_1 x ≤ ∑ j, number_field_height (x j) ∧ affineHeight_1 x ≤ formHeight_1 x

def intermediate_field_dimension_condition : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ) (R : ℝ), 0 < R → (∀ m, (scaled_exponential_sum e z R m).im = 0) →
    ∀ m₁, (scaled_exponential_sum e z R m₁).re < 0 → ∀ M : ℕ, ∃ m, M ≤ m ∧ (scaled_exponential_sum e z R m).re < 0

def extension_property_1 : Prop := polynomial_root_bound_condition → intermediate_field_dimension_condition

def extension_bound_spec_1 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h D : ℕ) (α e : Fin n → K),
    abc_tuple_condition α → (∀ s, e s ≠ 0) → (∀ s, number_field_height (α s) ≤ h) →
    (∀ s, number_field_height (e s) ≤ h) → Real.log |(discr K : ℝ)| ≤ D →
    (∀ m, (exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0) →
    ∀ R : ℝ, (∃ s, ‖σ (α s)‖ = R) → (∀ s, ‖σ (α s)‖ ≤ R) →
    ∀ m, skolem_iteration_bound A n (Module.finrank ℚ K) h D ≤ m →
      (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 ∧
      ((0 < (exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) m).re ∧
          0 < (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).re) ∨
        ((exponential_power_sum (fun s => σ (e s)) (fun s => σ (α s)) m).re < 0 ∧
          (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0))

def tower_condition : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ, number_field_polynomial_bound_condition_2 → real_moments_restrict_to_norm_shell → num_105 → field_extension_condition_5 →
    quaternary_bound_condition A → extension_bound_spec_1 A

def field_tower_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Fin n → K) (h : ℕ), (∀ j, μ j ≠ 0) →
    (∀ j, number_field_height (μ j) ≤ h) →
    ∃ (r : ℕ) (b : Fin r → Fin n → ℤ),
      (∀ i j, |b i j| ≤ positivity_bound_1 n (Module.finrank ℚ K) h) ∧
      (∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ b i j) ^ m = 1) ∧
      ∀ c : Fin n → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ c j) ^ m = 1) →
        ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)

def extension_degree_bound_condition : Prop := polynomial_height_property → field_polynomial_bound_condition_1 → num_105 → field_tower_condition

def intermediate_degree_condition_1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, number_field_height (c i) ≤ h) →
    ∃ A : Matrix (Fin s → Fin (2 * positivity_threshold s D₀)) (Fin s → Fin (2 * positivity_threshold s D₀)) (Polynomial K),
      (∀ a b, (A a b).natDegree ≤ positivity_cutoff s D₀) ∧
      (∀ a b l, number_field_height ((A a b).coeff l) ≤ skolem_positivity_bound s m D₀ h) ∧
      ∀ (u : ℂ) (x : Fin s → ℂ), (∀ j, x j ≠ 0) →
        (∀ j, x j ^ (positivity_threshold s D₀ : ℤ) - x j ^ (-(positivity_threshold s D₀ : ℤ)) =
          -u * ∑ i, (e i j : ℂ) * σ (c i) * laurent_monomial x (e i)) →
        ∀ a, ∑ b, ((A a b).map σ).eval u * laurent_monomial x (exponent_of_fin (positivity_threshold s D₀) b) =
          laurent_polynomial_eval (fun i => σ (c i)) e x * laurent_monomial x (exponent_of_fin (positivity_threshold s D₀) a)

def generator_condition : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Polynomial ℂ)) (y₀ : ℂ),
    (∀ ε : ℝ, 0 < ε → ∀ U : ℝ, ∃ u y : ℂ, U ≤ ‖u‖ ∧ ‖y - y₀‖ < ε ∧
      ((polynomial_matrix_charpoly A).map (Polynomial.evalRingHom y)).eval u = 0) →
    (polynomial_matrix_charpoly A).leadingCoeff.eval y₀ = 0

def extension_dimension_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] (T hA : ℕ)
    (A : Matrix ι ι (Polynomial K)), (∀ a b, (A a b).natDegree ≤ T) →
    (∀ a b l, number_field_height ((A a b).coeff l) ≤ hA) →
    (∀ i l, number_field_height (((polynomial_matrix_charpoly A).coeff i).coeff l) ≤ positivity_height_bound (Fintype.card ι) T hA) ∧
      ∀ i, ((polynomial_matrix_charpoly A).coeff i).natDegree ≤ Fintype.card ι

def intermediate_reduction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, number_field_height (c i) ≤ h) →
    (∀ x, all_coordinates_norm_one x → (laurent_polynomial_eval (fun i => σ (c i)) e x).im = 0) →
    (∀ x, all_coordinates_norm_one x → 0 ≤ (laurent_polynomial_eval (fun i => σ (c i)) e x).re) ∨
      ∃ x, all_coordinates_norm_one x ∧ (laurent_polynomial_eval (fun i => σ (c i)) e x).re ≤
        -1 / (positivity_index_bound (Module.finrank ℚ K) s m D₀ h : ℝ)

def field_basis_bound_condition : Prop :=
  laurent_minimum_critical_point_condition → intermediate_degree_condition_1 → generator_condition → extension_dimension_condition → nonzero_root_norm_lower_bound →
    num_105 → intermediate_reduction

def intermediate_extension_condition_5 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h : ℕ) (α e : Fin n → K) (R : ℝ),
    (∀ s, α s ≠ 0) → (∀ s, number_field_height (α s) ≤ h) → (∀ s, number_field_height (e s) ≤ h) →
    (∀ m, (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0) →
    (∃ m₁, (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) →
    ∀ N₀ : ℕ, ∃ m, N₀ ≤ m ∧ m < N₀ + dimension_degree_height_bound n (Module.finrank ℚ K) h ∧
      (scaled_exponential_sum (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0

def field_generator_bound_condition : Prop :=
  arithmetic_integrality_property_1 → field_tower_condition → polynomial_bound_over_number_fields → number_field_polynomial_condition_3 → intermediate_reduction →
    num_105 → intermediate_extension_condition_5

def field_tower_condition_2 : Prop :=
  ∀ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (C : ℕ × ℕ → ℕ), Computable A → Computable C →
    Computable₂ (positivity_search_bound_1 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))) ∧
      Computable₂ (combined_growth_bound (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d)))

end w_arith.Roth_1.Subspace_1
