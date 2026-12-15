module
public import P.NumberFieldTowerCondition_M35896
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
open UnitAddTorus MeasureTheory w_arith.PolynomialMeasure_10.admissible_support_index

def torus_fourier_sum (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) : ℂ :=
  ∑ x ∈ integer_box d n, a x * mFourier x t

def measure_estimate_condition_1 (K : ℝ → ℝ) : Prop := ∀ p : ℝ, 4 ≤ p → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  ∫ t, ‖torus_fourier_sum 4 n a t‖ ^ p ≤
    (625 * K ε) ^ ((p - 4) / 4) * K ε * (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) * lattice_coefficient_functional 4 n a ^ (p / 2)

def torus_fourier_condition : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ), ∫ t, ‖torus_fourier_sum d n a t‖ ^ 4 ≤ lattice_weight_sum d n a

def coordinate_model_compatibility : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)),
  ‖torus_fourier_sum d n a t‖ ^ 2 ≤ (integer_box d n).card * lattice_coefficient_functional d n a

def fourth_moment_count_bound : Prop := ∀ n : ℕ, 1 ≤ n →
  ((integer_box 4 n).card : ℝ) ^ 4 ≤ 625 * (n : ℝ) ^ 2 * lattice_weight_sum 4 n (fun _ => 1)

def torus_fourier_condition_1 : Prop := ∀ (p : ℝ), 4 ≤ p → ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  ∫ t, ‖torus_fourier_sum d n a t‖ ^ p ≤
    ((integer_box d n).card * lattice_coefficient_functional d n a) ^ ((p - 4) / 2) * ∫ t, ‖torus_fourier_sum d n a t‖ ^ (4 : ℝ)

def product_circle_measure_bound : Prop := ∀ K : ℝ → ℝ, real_function_bound_condition K → ∀ ε > (0 : ℝ), 0 ≤ K ε

def torus_measure_condition : Prop := ∀ K : ℝ → ℝ, (∀ ε > (0 : ℝ), 0 ≤ K ε) → real_function_bound_condition K → measure_estimate_condition_1 K

end w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
