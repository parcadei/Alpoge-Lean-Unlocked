import P.TrdegOfIndependentCoordinatePolynomial_M46731
import P.ExistsRelationWithNonzeroConstant_M11504

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

def prime_residue_condition_1 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → has_normalized_inverse_data Q x w → w ≤ w' → has_normalized_inverse_data Q x w'
def prime_residue_lifting : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [has_normalized_inverse_data Q x w] [has_normalized_inverse_data Q y w'], has_normalized_inverse_data Q (x * y) (w + w')
def prime_residue_compatibility_1 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [has_normalized_inverse_data Q x w] [has_normalized_inverse_data Q y w'], has_normalized_inverse_data Q (x + y) (max w w' + 1)
def prime_residue_separation : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [has_normalized_inverse_data Q x w], has_normalized_inverse_data Q (x ^ k) (k * w)
def prime_residue_generation : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [has_normalized_inverse_data Q x w], has_normalized_inverse_data Q (√x) ((w + 1) / 2)
def prime_residue_regularity : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], has_normalized_inverse_data Q (k : ℝ) k
def prime_residue_uniformity : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q → (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, has_normalized_inverse_data Q (f i) w) → has_normalized_inverse_data Q (∑ i ∈ s, f i) (k + w)

def prime_residue_condition_83 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.hol_101 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.hol_101 m' q'
def modular_matrix_condition_13 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.hol_101 m q → S.hol_101 m' q' → S.hol_101 (m + m') fun P => q P ∧ q' P
def prime_residue_condition_9 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {ι : Type} (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.hol_101 m (r i)) → S.hol_101 (s.card * m) fun P => ∀ i ∈ s, r i P
def modular_lift_condition_2 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (m : ℝ) (q : Nat.Primes → Prop),
  S.hol_101 m q → m < S.W.card → ∃ P ∈ S.W, q P
def prime_residue_condition_44 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.hol_101 0 q
def prime_residue_condition_63 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (f : Nat.Primes → ℝ) (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.hol_101 (2 * T / ε) fun P => f P ≤ ε
def residue_reduction_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (u : ℤ) (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.hol_101 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

open Classical in
def prime_moment_bound_condition {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), PrimeLocalAnalysis.NormalizedMomentBounds (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → PrimeLocalAnalysis.specialize_at_vanishing_parameter ((Real.log J)⁻¹ ^ 2) l ≤ PrimeLocalAnalysis.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        PrimeLocalAnalysis.NormalizedMomentBounds (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').normalized_moment_condition_1 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : characteristic_locus → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → PrimeLocalAnalysis.locus_weight_bound J z L →
        ∃ (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ), A.type_a_weight_parity_condition y ∧ y.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * PrimeLocalAnalysis.lo ((Real.log J)⁻¹ ^ 2) l *
            PrimeLocalAnalysis.det_scaled_evaluations_eq_smul ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ reduction_of_canonical_height_hypotheses → ∀ (E : characteristic_locus → ZMod ((p : ℕ) ^ n)) (I : Finset prime_measure_index), siegel_uniformization_1 E →
            RelationTerm.power_series_evaluation_condition (Setoid.ker E) I → RelationTerm.power_series_evaluation_condition (Setoid.ker L) I →
            PrimeLocalAnalysis.finite_event_weight I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.map_105 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

def prime_residue_class_condition : Prop := ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (c₀ : ℝ), d.UniformBoxBounds c₀ → ∀ (n C₀ m b c : ℕ) (C₁ J : ℝ),
  10 ≤ C₀ → n ≤ m → C₀ ≤ m → C₁ ≤ m → c₀ ≤ m → 17 * 1755 ^ n + m + 5 ≤ b → 1729 * 2 ^ n ≤ c →
  10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J → Real.log J ^ (b * c) ≤ J →
  prime_moment_bound_condition d (fun p _ _ _ 𝒥 => Pri_101.moment_admissibility (p := p) 𝒥) n C₀ C₁ b (max (b * c) (10 * ((n + 4) * C₀ + 21))) J

def prime_residue_condition_102 : Prop := ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ), d.UniformBoxBounds c₀ → ContainsSpecialLinear_1 n b C c₀ J (Real.log J) →
  prime_moment_bound_condition d (fun p _ _ _ 𝒥 => Pri_101.moment_admissibility (p := p) 𝒥) n 10 2 b C J →
  ∃ W : FlatUltrafilterModel d n, W.J = J ∧ W.b = b ∧ W.C = C ∧ W.c₀ = c₀

def mem_sup_multiples_iff (M n : ℕ) : ℕ := max (max n 10) M
def auxiliary_coefficient_bound (M n : ℕ) : ℕ := 17 * 1755 ^ n + mem_sup_multiples_iff M n + 5
def bounded_projection_weight (n : ℕ) : ℕ := 1729 * 2 ^ n
def prime_level_bound (M n : ℕ) : ℕ := max (auxiliary_coefficient_bound M n * bounded_projection_weight n) (10 * ((n + 4) * 10 + 21))

def modular_index_bound (M n : ℕ) : ℕ := prime_level_bound M n + 10 * (auxiliary_coefficient_bound M n + 30) + auxiliary_coefficient_bound M n * bounded_projection_weight n
def permutation_bound_condition (M n : ℕ) : ℕ := modular_index_bound M n ^ 2 + 10 ^ 6 * (mem_sup_multiples_iff M n + 1) ^ 3 + prime_level_bound M n + 11 * n + 20 + 10 ^ 30
def SubmoduleExpr (M n : ℕ) : ℕ := 3 ^ permutation_bound_condition M n

def variable_specialization_condition : Prop := ∀ (M n : ℕ) (J : ℝ), (SubmoduleExpr M n : ℝ) ≤ J → adjoint_relation_of_local_coordinates ≤ Real.log J ∧
  10 ^ 6 * ((mem_sup_multiples_iff M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧ Real.log J ^ (auxiliary_coefficient_bound M n * bounded_projection_weight n) ≤ J ∧
  ∀ c₀ : ℝ, c₀ ≤ M → ContainsSpecialLinear_1 n (auxiliary_coefficient_bound M n) (prime_level_bound M n) c₀ J (Real.log J)

def exists_flat_ultrafilter_model : Prop := ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (c₀ : ℝ) (M : ℕ), d.UniformBoxBounds c₀ → c₀ ≤ M →
  ∀ (n : ℕ) (J : ℝ), (SubmoduleExpr M n : ℝ) ≤ J →
    ∃ W : FlatUltrafilterModel d n, W.J = J ∧ W.c₀ = c₀ ∧ W.b = auxiliary_coefficient_bound M n ∧ W.C = prime_level_bound M n ∧ W ∈ {W : FlatUltrafilterModel d n | adjoint_relation_of_local_coordinates ≤ W.t}

def prime_residue_condition_3 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y ⌊W.t ^ (W.b + 5)⌋₊) ∧ PrimeSumParameters d W.c₀ W.b W.C W.J (exists_integral_lift_of_integer W.J W.Λ) W.ζ j z (PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) y reduction_of_canonical_height_hypotheses err

def prime_reduction_condition_10 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ → ∀ (a : σ × Fin n → ℝ≥0),
  weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) → ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ) (l : ℝ),
  𝒥.normalized_moment_condition_1 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter η x ≤ l) → 2 * k + 8 ≤ p →
  independent_sum_pair_condition (tendsto_centered_value_log 𝒥) (∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) α γ a k
    (η * (n * ∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def prime_residue_condition_66 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (finite_place_sum_bound J : ℝ)

def ultrafilter_modular_prime_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n),
  ((scale_index_1 W.b W.J : ℕ) : ℝ) ^ 2 / 3 ≤ exists_integral_lift_of_integer W.J W.Λ ∧ exists_integral_lift_of_integer W.J W.Λ ≤ Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.J) W.Λ ∧
  Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * exists_integral_lift_of_integer W.J W.Λ ∧
  Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.J) W.Λ ≤ 2 / 5 * ((scale_index_1 W.b W.J : ℕ) : ℝ) ^ 2

def prime_window_2 (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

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
    ∀ P ∈ prime_window_2 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J
def prime_residue_hypothesis_1 : Prop := prime_residue_condition_66 → prime_residue_hypothesis

def analytic_bound_condition_1 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y W.prime_power_level ∧ d.D y ≤ (1 + W.residue_constant_3) * ((j : ℕ) + 1) * exists_integral_lift_of_integer W.J W.Λ * z + W.prime_residue_constant_1 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * finite_place_sum_bound W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ prime_window_2 W.J, P ∉ B → ∃ E, modular_observable_condition ((P : ℕ) ^ n) (fun _ : Unit => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.map_105 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.residue_constant
def analytic_bound_of_prime_residue : Prop := prime_residue_condition_3 → analytic_bound_condition_1

def lattice_bound_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n),
  (∀ P ∈ prime_window_2 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    independent_sum_pair_condition (W.ζ P) (exists_integral_lift_of_integer W.J W.Λ) α γ a k (W.ultrafilter_residue_scale k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.ultrafilter_residue_scale k s ∧ W.ultrafilter_residue_scale k s ≤ n * ((scale_index_1 W.b W.J : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def lattice_bound_of_prime_reduction : Prop := prime_reduction_condition_10 → lattice_bound_condition

def ultrafilter_prime_residue_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n), ∀ P ∈ prime_window_2 W.J,
  IndependentSumAdditivity (W.ζ P) (exists_integral_lift_of_integer W.J W.Λ) (frequency_weight_1 W.J W.Λ) (scale_index_1 W.b W.J) ∧
  Pri_101.BlockNormalForm (W.ζ' P) (Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.J) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    siegel_uniformization_1 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.prime_residue_constant_2 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    siegel_uniformization_1 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def exists_backward_orbit_with_prescribed_sizes : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : ThresholdIndexedPath d n, FiniteScaleParameters S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

def prime_congruence_of_residue_and_bounds : Prop := prime_residue_hypothesis → analytic_bound_condition_1 → lattice_bound_condition → ultrafilter_prime_residue_condition → ultrafilter_modular_prime_condition → exists_backward_orbit_with_prescribed_sizes

def modular_approximation_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) (b C : ℕ) (J t : ℝ), FiniteScaleParameters S b J t →
  ContainsSpecialLinear_1 n b C S.c₀ J t → S.prime_density_constant ≤ 5 * J ^ 5 ∧ S.trdeg_of_independent_coordinate_polynomials ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.exists_uniform_approximation_exponent p ≤ S.lam / t ^ 6

def prime_residue_condition_7 : Prop :=
  prime_residue_condition_1 ∧ prime_residue_lifting ∧ prime_residue_compatibility_1 ∧ prime_residue_separation ∧ prime_residue_generation ∧ prime_residue_regularity ∧ prime_residue_uniformity ∧
  prime_residue_condition_83 ∧ modular_matrix_condition_13 ∧ prime_residue_condition_9 ∧ modular_lift_condition_2 ∧ prime_residue_condition_44 ∧ prime_residue_condition_63 ∧ residue_reduction_condition ∧
  exists_flat_ultrafilter_model ∧ exists_backward_orbit_with_prescribed_sizes ∧ modular_approximation_condition

end w_arith.E
