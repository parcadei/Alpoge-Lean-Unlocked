import P.DistLeOfRareResidueError_M27798
import P.PrimeWindowBounds_M39810
import P.ArithmeticComplexityBounds_M32193
import P.PrimeWindowBounds_M70215

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeSums
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

structure FlatUltrafilterModel {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.UniformBoxBounds c₀
  contains_special_linear_2 : ExplicitBounds_1.PrimeSumParameters_2 n b C c₀ J t
  ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n
  residue_weight_bounds_2 : PrimeSumParameters_1 d b C J t (finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy t) (t ^ b)) ζ
  extend_valuation_transfer : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    Pri_101.PrimeResidues_6.IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy t) (finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy t) (t ^ b)) (scale_index_1 b t) (ζ' P) (ζ P)

def FlatUltrafilterModel.Λ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n) : Finset ℝ := finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy W.t) (W.t ^ W.b)

def prime_residue_condition_3 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y ⌊W.t ^ (W.b + 5)⌋₊) ∧ PrimeSumParameters d W.c₀ W.b W.C W.J W.t (exists_integral_lift_of_integer W.t W.Λ) W.ζ j z (PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) y reduction_of_canonical_height_hypotheses err

def ultrafilter_modular_prime_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n),
  ((scale_index_1 W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ exists_integral_lift_of_integer W.t W.Λ ∧ exists_integral_lift_of_integer W.t W.Λ ≤ Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ ∧
  Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * exists_integral_lift_of_integer W.t W.Λ ∧
  Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ ≤ 2 / 5 * ((scale_index_1 W.b W.t : ℕ) : ℝ) ^ 2

namespace FlatUltrafilterModel
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n)
def prime_power_level : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def residue_constant_3 : ℝ := 3 / √W.t
def prime_residue_constant_1 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def residue_constant : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def prime_residue_constant_2 : ℝ := √(2 * n) * weight_pairing_of_twisted_conjugacy W.t * (scale_index_1 W.b W.t : ℝ)
def ultrafilter_residue_scale (k : ℕ) (s : ℝ) : ℝ := weight_pairing_of_twisted_conjugacy W.t * (n * exists_integral_lift_of_integer W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (scale_index_1 W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end FlatUltrafilterModel

def analytic_bound_condition_1 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y W.prime_power_level ∧ d.D y ≤ (1 + W.residue_constant_3) * ((j : ℕ) + 1) * exists_integral_lift_of_integer W.t W.Λ * z + W.prime_residue_constant_1 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * finite_place_sum_bound W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ ExplicitBounds_1.prime_window_1 W.J, P ∉ B → ∃ E, ExplicitBounds_1.modular_event_bound ((P : ℕ) ^ n) (fun _ : Unit => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.map_105 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.residue_constant
def analytic_bound_of_prime_residue : Prop := prime_residue_condition_3 → analytic_bound_condition_1

def lattice_bound_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n),
  (∀ P ∈ ExplicitBounds_1.prime_window_1 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    independent_sum_pair_condition (W.ζ P) (exists_integral_lift_of_integer W.t W.Λ) α γ a k (W.ultrafilter_residue_scale k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.ultrafilter_residue_scale k s ∧ W.ultrafilter_residue_scale k s ≤ n * ((scale_index_1 W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def lattice_bound_of_prime_reduction : Prop := ExplicitBounds_1.prime_set_condition_2 → lattice_bound_condition

def ultrafilter_prime_residue_condition : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n), ∀ P ∈ ExplicitBounds_1.prime_window_1 W.J,
  IndependentSumAdditivity (W.ζ P) (exists_integral_lift_of_integer W.t W.Λ) (frequency_weight_1 W.t W.Λ) (scale_index_1 W.b W.t) ∧
  Pri_101.BlockNormalForm (W.ζ' P) (Pri_101.finite_spectrum_bound (weight_pairing_of_twisted_conjugacy W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    siegel_uniformization_1 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.prime_residue_constant_2 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    siegel_uniformization_1 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def exists_backward_orbit_with_prescribed_sizes : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : FlatUltrafilterModel d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : ExplicitBounds_1.PrimeCutoffData d n, ExplicitBounds_1.PrimeWindowBounds S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.combined_degree_bound_4 = W.c₀ ∧ S.exists_nonsingular_derivative_matrix = W.ζ ∧ S.weight_eq = W.ζ'

def prime_congruence_of_residue_and_bounds : Prop := ExplicitBounds_1.prime_window_sdiff_card_and_member_bounds → analytic_bound_condition_1 → lattice_bound_condition → ultrafilter_prime_residue_condition → ultrafilter_modular_prime_condition → exists_backward_orbit_with_prescribed_sizes

end w_arith.E.PrimeSums
