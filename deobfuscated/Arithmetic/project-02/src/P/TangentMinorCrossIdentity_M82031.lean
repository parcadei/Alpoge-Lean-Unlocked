import Mathlib

open scoped ENNReal BigOperators
noncomputable section
namespace w_arith.witt_lift_polynomial_condition

def finsum_over_fiber_eq_base_add_ite (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j
def compare_local_measure_profiles (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def tangent_minor_cross_identity (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))
def lie_word_functional_of_graph_condition (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ∑' α : Fin m → ℕ, tangent_minor_cross_identity p m T ^ finsum_over_fiber_eq_base_add_ite p α
def weighted_level_bound (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def FiniteMeasureScaleBounds (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * weighted_level_bound m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

def extended_norm_bound_1 : Prop := ∀ (p m : ℕ) (T : ℝ), 2 ≤ p → 0 < T → lie_word_functional_of_graph_condition p m T ≠ 0 ∧ lie_word_functional_of_graph_condition p m T ≠ ⊤ ∧ ∃ μ : ℝ, 0 ≤ μ ∧
  p ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ ∧
  ∑' α : Fin m → ℕ, (compare_local_measure_profiles p α : ℝ≥0∞) * tangent_minor_cross_identity p m T ^ finsum_over_fiber_eq_base_add_ite p α = ENNReal.ofReal μ * lie_word_functional_of_graph_condition p m T

def nonnegative_norm_comparison : Prop := ∀ (p m g : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α : Fin m → ℕ, (if g < compare_local_measure_profiles p α then tangent_minor_cross_identity p m T ^ finsum_over_fiber_eq_base_add_ite p α else 0) ≤ m * tangent_minor_cross_identity p m T ^ g * lie_word_functional_of_graph_condition p m T

def extended_nonnegative_bound_1 : Prop := ∀ (p m D i : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < compare_local_measure_profiles p x.2.2 then tangent_minor_cross_identity p m T ^ finsum_over_fiber_eq_base_add_ite p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * weighted_level_bound m D i T) * lie_word_functional_of_graph_condition p m T

abbrev bid_100 (p m N : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + compare_local_measure_profiles p x.2.1 + compare_local_measure_profiles p x.2.2 ≤ N * p ^ m}
abbrev wit_100 (p m D i : ℕ) : Type := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + compare_local_measure_profiles p x.2.1 < (D + i) * p ^ m}
abbrev idempotent_transform_condition (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < compare_local_measure_profiles p x.2.1}

def extended_nonnegative_bound : Prop := ∀ (q p m D i N : ℕ) (T : ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → FiniteMeasureScaleBounds q m D i N T →
  q * (∑' x : wit_100 p m D i, tangent_minor_cross_identity p m T ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2) +
      ∑' x : idempotent_transform_condition p m D i, tangent_minor_cross_identity p m T ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2)) <
    ∑' x : bid_100 p m N, tangent_minor_cross_identity p m T ^ (finsum_over_fiber_eq_base_add_ite p x.1.2.1 + finsum_over_fiber_eq_base_add_ite p x.1.2.2)

def extended_nonnegative_bound_2 : Prop := ∀ h t : ℕ, 5 ≤ t →
  FiniteMeasureScaleBounds 3 (2 ^ h) (4 * t * (h + 3)) t (8 * t * (h + 3) + 17 * t) (4 * t / Real.log 2)

def extended_nonnegative_comparison : Prop := nonnegative_norm_comparison → extended_nonnegative_bound_1
def extended_nonnegative_convergence : Prop := extended_norm_bound_1 → extended_nonnegative_bound_1 → extended_nonnegative_bound

end w_arith.witt_lift_polynomial_condition
