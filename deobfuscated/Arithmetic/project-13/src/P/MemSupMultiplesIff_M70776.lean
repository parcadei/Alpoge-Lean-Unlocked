import P.TrdegOfIndependentCoordinatePolynomial_M46731
import P.ExistsRelationWithNonzeroConstant_M11504

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

def prime_residue_condition_1 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → has_normalized_inverse_data Q x w → w ≤ w' → has_normalized_inverse_data Q x w'
def prime_residue_lifting : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [has_normalized_inverse_data Q x w] [has_normalized_inverse_data Q y w'],
    has_normalized_inverse_data Q (x * y) (w + w')
def prime_residue_compatibility_1 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [has_normalized_inverse_data Q x w] [has_normalized_inverse_data Q y w'],
    has_normalized_inverse_data Q (x + y) (max w w' + 1)
def prime_residue_separation : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [has_normalized_inverse_data Q x w], has_normalized_inverse_data Q (x ^ k) (k * w)
def prime_residue_generation : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [has_normalized_inverse_data Q x w], has_normalized_inverse_data Q (√x) ((w + 1) / 2)
def prime_residue_regularity : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], has_normalized_inverse_data Q (k : ℝ) k
def prime_residue_uniformity : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q →
    (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, has_normalized_inverse_data Q (f i) w) → has_normalized_inverse_data Q (∑ i ∈ s, f i) (k + w)

def prime_residue_condition_83 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.hol_101 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.hol_101 m' q'
def modular_matrix_condition_13 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.hol_101 m q → S.hol_101 m' q' → S.hol_101 (m + m') fun P => q P ∧ q' P
def prime_residue_condition_9 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {ι : Type}
    (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.hol_101 m (r i)) → S.hol_101 (s.card * m) fun P =>
      ∀ i ∈ s, r i P
def modular_lift_condition_2 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (m : ℝ)
    (q : Nat.Primes → Prop),
  S.hol_101 m q → m < S.W.card → ∃ P ∈ S.W, q P
def prime_residue_condition_44 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n)
    (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.hol_101 0 q
def prime_residue_condition_63 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (f : Nat.Primes → ℝ)
    (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.hol_101 (2 * T / ε) fun P => f P ≤ ε
def residue_reduction_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (u : ℤ) (T : ℝ), u ≠ 0 →
    (|u| : ℝ) ≤ Real.exp T →
  S.hol_101 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

def mem_sup_multiples_iff (M n : ℕ) : ℕ := max (max n 10) M
def auxiliary_coefficient_bound (M n : ℕ) : ℕ := 17 * 1755 ^ n + mem_sup_multiples_iff M n + 5
def bounded_projection_weight (n : ℕ) : ℕ := 1729 * 2 ^ n
def prime_level_bound (M n : ℕ) : ℕ := max (auxiliary_coefficient_bound M n * bounded_projection_weight n) (10 * ((n + 4) * 10 + 21))
def modular_index_bound (M n : ℕ) : ℕ := prime_level_bound M n + 10 * (auxiliary_coefficient_bound M n + 30) + auxiliary_coefficient_bound M n * bounded_projection_weight n

def prime_reduction_condition_10 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
    ∀ (a : σ × Fin n → ℝ≥0),
  weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
      ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) (l : ℝ),
  𝒥.normalized_moment_condition_1 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter η x ≤ l) → 2 * k + 8 ≤ p →
  independent_sum_pair_condition (tendsto_centered_value_log 𝒥) (∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) α γ a k
    (η * (n * ∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def prime_residue_condition_66 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (finite_place_sum_bound J : ℝ)

def prime_window_2 (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
    Nat.Prime).subtype Nat.Prime

namespace FlatUltrafilterModel
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n)
def prime_power_level : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def residue_constant_3 : ℝ := 3 / √W.t
def prime_residue_constant_1 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def residue_constant : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def prime_residue_constant_2 : ℝ := √(2 * n) * weight_pairing_of_twisted_conjugacy W.J * (scale_index_1 W.b W.J : ℝ)
def ultrafilter_residue_scale (k : ℕ) (s : ℝ) : ℝ := weight_pairing_of_twisted_conjugacy W.J * (n * exists_integral_lift_of_integer W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (scale_index_1 W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end FlatUltrafilterModel

def prime_residue_hypothesis : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (finite_place_sum_bound J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((prime_window_2 J) \ B).card ∧
    ∀ P ∈ prime_window_2 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧
        Real.log (P : ℕ) ≤ 11 * Real.log J
def prime_residue_hypothesis_1 : Prop := prime_residue_condition_66 → prime_residue_hypothesis

def modular_approximation_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (b C : ℕ) (J t : ℝ),
    FiniteScaleParameters S b J t →
  ContainsSpecialLinear_1 n b C S.c₀ J t → S.prime_density_constant ≤ 5 * J ^ 5 ∧ S.trdeg_of_independent_coordinate_polynomials ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.exists_uniform_approximation_exponent p ≤ S.lam / t ^ 6

def prime_residue_condition_7 : Prop :=
  prime_residue_condition_1 ∧ prime_residue_lifting ∧ prime_residue_compatibility_1 ∧ prime_residue_separation ∧ prime_residue_generation ∧ prime_residue_regularity ∧ prime_residue_uniformity ∧
  prime_residue_condition_83 ∧ modular_matrix_condition_13 ∧ prime_residue_condition_9 ∧ modular_lift_condition_2 ∧ prime_residue_condition_44 ∧ prime_residue_condition_63 ∧ residue_reduction_condition ∧
  modular_approximation_condition

end w_arith.E
