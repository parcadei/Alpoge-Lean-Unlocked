import P.ExistsComputableThetaLevel_M07047
import P.FlatUltrafilterModel_M75260
import P.ExistsUniformAdjointResidualBound_M84161
import P.ExistsTensorPowerBoundOfMonotone_M58324
import P.UniformSingleCoordinate_M91281
import P.NormalizedMomentSumBound_M22662
import P.WeightedIrreducibilityBounds_M30832

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

structure ThresholdIndexedPath {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n : ℕ) where
  c₀ : ℝ
  hA : d.UniformBoxBounds c₀
  W : Finset Nat.Primes
  pmin : ℕ
  residue_polynomial_1 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ residue_polynomial_1
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  parameter_nonneg_4 : 0 ≤ κ
  residue_coordinate_1 : ℝ
  ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n
  moment_bounds_of_normalization : ∀ P ∈ W, IndependentSumAdditivity (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), siegel_uniformization_1 (fun ω α => E α ω) →
        ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, Pri_101.BlockNormalForm (ζ' P) κ'
  mab_100 : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n))
      (a : σ × Fin n → ℝ≥0),
    siegel_uniformization_1 (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ residue_coordinate_1 * ∑ q, (a q : ℝ)
  residue_map : ℕ → ℝ → ℝ
  valuation_det_le_of_span : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0)
      (k : ℕ), α ≠ γ →
    weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin →
        independent_sum_pair_condition (ζ P) κ α γ a k (residue_map k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  nonneg_of_sq_le : ∀ z ∈ sizes, 0 ≤ z
  residue_parameter_eq : ℕ
  hL : ℝ
  galois_integral_label : ℝ
  eL : ℝ
  weight_eq_inv_fourth : ℝ
  lift : ℝ → Fin n → A.M.F
  prime_finset_condition_3 : ∀ z ∈ sizes, ∀ j : Fin n, A.type_a_weight_parity_condition (lift z j) ∧ weighted_atlas_transform.is_bounded_integral_filtration (lift z j) residue_parameter_eq ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + galois_integral_label ∧
    ∀ P ∈ W, ∃ E, modular_observable_condition ((P : ℕ) ^ n) (fun _ : Unit => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) E weight_eq_inv_fourth ∧
      dist (A.map_105 P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  ThetaAdditionLaw : ℕ
  auxiliary_matrix_minor : ℝ
  η : ℝ
  one_le : 1 ≤ ThetaAdditionLaw
  inv_sq_pos : 0 < η

namespace ThresholdIndexedPath
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n)

def wit_100 (y : A.M.F) : Prop := A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y S.ThetaAdditionLaw ∧ d.D y ≤ S.auxiliary_matrix_minor
def prime_density_constant : ℝ := 4 * (S.auxiliary_matrix_minor + S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2) / S.η
def trdeg_of_independent_coordinate_polynomials : ℝ := √(8 * S.ThetaAdditionLaw * S.η)
def exists_uniform_approximation_exponent (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.residue_polynomial_1))
def hol_101 (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end ThresholdIndexedPath

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ}
structure FiniteScaleParameters (S : ThresholdIndexedPath d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  exists_group_factorization : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  residue_polynomial_1 : S.residue_polynomial_1 = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  exists_integral_lift_of_integer : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤
          2 / 5 * (S.lam : ℝ) ^ 2
  residue_coordinate_1 : 0 ≤ S.residue_coordinate_1 ∧ S.residue_coordinate_1 ≤ √(2 * n) * S.lam / t ^ 2
  residue_map : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.residue_map k s ∧ S.residue_map k s ≤
          n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  residue_parameter_eq : (S.residue_parameter_eq : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  galois_integral_label : 0 ≤ S.galois_integral_label ∧ S.galois_integral_label ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  weight_eq_inv_fourth : 0 ≤ S.weight_eq_inv_fourth ∧ S.weight_eq_inv_fourth ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  ThetaAdditionLaw : S.ThetaAdditionLaw = ⌊J ^ (1 / 4 : ℝ)⌋₊
  auxiliary_matrix_minor : S.auxiliary_matrix_minor = J ^ 3
  η : S.η = J⁻¹ ^ 2
end w_arith.E
