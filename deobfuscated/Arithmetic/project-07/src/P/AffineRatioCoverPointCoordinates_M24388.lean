module
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.PrimeAverages_1
open UnitAddTorus MeasureTheory

def torus_exp_sum (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) : ℂ :=
  ∑ n ∈ I, a n * mFourier ![n, n ^ 3] t

def integer_pair_count (I : Finset ℤ) (s c : ℤ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 4 => I).filter fun x => ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c).card

def fourier_energy (I : Finset ℤ) (a : ℤ → ℂ) : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2

def integer_pair_count_subpower_bound (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ s c : ℤ,
  (integer_pair_count (Finset.Icc (N : ℤ) (2 * N)) s c : ℝ) ≤ C ε * (N : ℝ) ^ ε

def measure_bound_condition_1 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ s : ℕ, 1 ≤ s → ∀ m : ℤ,
  ({p : ℤ × ℤ × ℤ | 3 * |p.1| ≤ s ∧ 3 * |p.2.1| ≤ s ∧ 3 * |p.2.2| ≤ s ∧
    s * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) + 2 * p.1 * p.2.1 * p.2.2 = m}.ncard : ℝ) ≤ C ε * (s : ℝ) ^ ε

def counting_constant_condition (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ a : ℤ → ℂ,
  ∫ t, ‖torus_exp_sum (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8 ≤
    K ε * (N : ℝ) ^ ε * fourier_energy (Finset.Icc (-(N : ℤ)) N) a ^ 4

def fourier_measure_bound : Prop := ∀ (I : Finset ℤ) (a : ℤ → ℂ) (R : ℝ), (∀ s c, (integer_pair_count I s c : ℝ) ≤ R) →
  ∫ t, ‖torus_exp_sum I a t‖ ^ 8 ≤ R * fourier_energy I a ^ 4

def bounded_arithmetic_data : Prop := ∀ (J : ℕ) (I : Finset ℤ) (P : Fin J → Finset ℤ) (a : ℤ → ℂ),
  (∀ j k, j ≠ k → Disjoint (P j) (P k)) → (∀ j, P j ⊆ I) → (∀ n ∈ I, ∃ j, n ∈ P j) →
    ∫ t, ‖torus_exp_sum I a t‖ ^ 8 ≤ (J : ℝ) ^ 7 * ∑ j, ∫ t, ‖torus_exp_sum (P j) a t‖ ^ 8

def fourier_cardinality_bound : Prop := ∀ (I : Finset ℤ) (a : ℤ → ℂ),
  ∫ t, ‖torus_exp_sum (I.image fun n => -n) a t‖ ^ 8 = ∫ t, ‖torus_exp_sum I (fun n => a (-n)) t‖ ^ 8

def finite_measure_condition_21 : Prop := ∀ (I I' : Finset ℤ) (s c : ℤ), I ⊆ I' → integer_pair_count I s c ≤ integer_pair_count I' s c

def torus_cardinality_bound : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
  (((2 * Nat.log 2 N + 3 : ℕ) : ℝ)) ^ 7 ≤ (14 / (ε * Real.log 2) + 3) ^ 7 * (N : ℝ) ^ ε

def torus_measure_power_bound : Prop := ∀ C : ℝ → ℝ, integer_pair_count_subpower_bound C →
  counting_constant_condition fun ε => (28 / (ε * Real.log 2) + 3) ^ 7 * max (C (ε / 2)) 0

def affine_ratio_cover_point_coordinates : Prop := ∀ (N : ℕ) (x : Fin 4 → ℤ), (∀ i, x i ∈ Finset.Icc (N : ℤ) (2 * N)) →
  3 * |x 0 + x 1 - x 2 - x 3| ≤ ∑ i, x i ∧ 3 * |x 0 - x 1 + x 2 - x 3| ≤ ∑ i, x i ∧
    3 * |x 0 - x 1 - x 2 + x 3| ≤ ∑ i, x i ∧
    3 * ((∑ i, x i) * ((x 0 + x 1 - x 2 - x 3) ^ 2 + (x 0 - x 1 + x 2 - x 3) ^ 2 + (x 0 - x 1 - x 2 + x 3) ^ 2) +
      2 * (x 0 + x 1 - x 2 - x 3) * (x 0 - x 1 + x 2 - x 3) * (x 0 - x 1 - x 2 + x 3)) =
      16 * ∑ i, x i ^ 3 - (∑ i, x i) ^ 3

def finite_measure_condition : Prop := ∀ C : ℝ → ℝ, measure_bound_condition_1 C →
  integer_pair_count_subpower_bound fun ε => max (C ε) 0 * 8 ^ ε

end w_arith.PolynomialMeasure_10.PrimeAverages_1
