module
public import P.AffineRatioCoverPointCoordinates_M24388
public import P.Bounded_M51105

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.PrimeAverages_1
open MeasureTheory w_arith.V.EffectiveForm_1

def finite_measure_bound_1 (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ (a b : ℤ) (T : Finset (Fin 4 → ℤ)),
  (∀ x ∈ T, (∀ i, (N : ℤ) ≤ x i ∧ x i ≤ 2 * N) ∧ ∑ i, x i = a ∧ ∑ i, x i ^ 3 = b) →
    (T.card : ℝ) ≤ K n * (N : ℝ) ^ (1 / (n + 1) : ℝ)

def growth_function_condition_4 (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ a : ℤ → ℂ,
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 ≤
      K n * (N : ℝ) ^ (1 / (n + 1) : ℝ) * (∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖a k‖ ^ 2) ^ 4

def measure_bound_of_finite_measure_bound : Prop := ∀ K : ℕ → ℕ, finite_measure_bound_1 K → integer_pair_count_subpower_bound fun ε => (K ⌈1 / ε⌉₊ : ℝ)

def cubic_fourier_moment_identity_1 : Prop := ∀ (N : ℕ) (a : ℤ → ℂ),
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 =
      ∫ t, ‖torus_exp_sum (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8

def number_field_absolute_value_comparison_3 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ,
  (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) ≤ G' n

def growth_condition_of_lift_and_measure_bound : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → finite_measure_bound_1 G → growth_function_condition_4 G'

end w_arith.PolynomialMeasure_10.PrimeAverages_1
