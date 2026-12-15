module
public import P.CompactChartDensityGluing_M69642
public import P.ExistsRelationWithNonzeroConstant_M69302
public import P.PairedIntegralsEqDiagonal_M43883
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformAdjointResidualBound_M84161
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.HomogeneousEliminationData_M89851
public import P.DerivationEmbeddingInvariance_M08891

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def pri_102 : Prop :=
  (∀ p : ℕ, Ari_102.Pri_101.ima_100 p = Set.Ioo 1 (p : ℝ)) ∧
    ∀ (p : ℕ) (η l : ℝ), Ari_102.PrimeLocalAnalysis.HomogeneousEliminationData p η l ↔
      7 ≤ p ∧ 0 < η ∧ η < 1 / 4 ∧ 1 ≤ Ari_102.PrimeLocalAnalysis.lo η l ∧ Ari_102.PrimeLocalAnalysis.specialize_at_vanishing_parameter η l ≤ p

def dense_place_measure_condition (A : DenseRationalPlaceSystem) : Prop :=
  ∀ (P : Nat.Primes) (y z : A.M.F), (Set.range z.step).Finite → (∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) →
    (A.pl P).b y ((A.pl P).exists_fixed_tripotent_of_idempotent z) ≤ matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z).exists_maximal_ideal_of_valuation

def prime_component_map_sup (A : DenseRationalPlaceSystem) : Prop :=
  ∀ (ℓ : Nat.Primes), ∀ U ∈ A.arithmetic_bounds_of_common_scale, ∀ U' ∈ A.arithmetic_bounds_of_common_scale, A.disjoint_average_norm_dist_bounds ℓ (U ⊔ U') = A.disjoint_average_norm_dist_bounds ℓ U ⊔ A.disjoint_average_norm_dist_bounds ℓ U'

def mat_100 (p : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (Ari_102.Pri_101.ima_100 p).indicator γ

def nonnegative_function_family_bound (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, Measurable (a m)) ∧ (∃ B : ℝ≥0, ∀ m μ, a m μ ≤ B) ∧ (∀ m μ, a (m + 1) μ ≤ a m μ) ∧
    ∀ m, n ≤ m → a m = 0

def bal_100 (j : ℕ) (I : Set ℝ) : ℕ → ℝ → ℝ≥0 := fun m => if m < j then I.indicator 1 else 0

def sum_filtration_increments {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (E : characteristic_locus → ZMod (p ^ n)) : W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range n) fun m => S.G (mat_100 p (a m - a (m + 1))) n (m + 1) E

def exists_uniform_arithmetic_bound (Q : ℕ) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := ∑' i : ℤ, γ (μ * (Q : ℝ) ^ i)

def modular_event_bound {m : ℕ} [NeZero m] (τ : ℝ) (E : characteristic_locus → ZMod m) (V : characteristic_locus → ℤ) : Prop :=
  siegel_uniformization_1 E ∧ thi_100 (fun ω => E ω ≠ derivation_residue_set m V ω) ≤ τ

def primes_in_range (x : ℝ) : Finset Nat.Primes := (Finset.range (⌊x⌋₊ + 1)).subtype Nat.Prime

def primes_in_interval (x y : ℝ) : Finset Nat.Primes := (primes_in_range y).filter fun P => x ≤ (P : ℝ)

open Classical in
def prime_interval_estimate (x y ε : ℝ) (Q : Nat.Primes → Prop) : Prop :=
  ∑ P ∈ (primes_in_interval x y).filter (fun P => ¬ Q P), Real.log P ≤ ε * ∑ P ∈ primes_in_interval x y, Real.log P

def profile_sequence (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m => if m = 0 then γ else 0

structure indexed_polynomial_family_parameter_condition where
  S : Finset Nat.Primes
  w : Nat.Primes → ℝ
  Λ : ℝ
  lambda_pos : 0 < Λ
  seven_le_mem : ∀ P ∈ S, 7 ≤ (P : ℕ)
  nonneg : ∀ P, 0 ≤ w P
  supp : ∀ P ∉ S, w P = 0
  sum_fiber_eq_sum_sigma : ∑ P ∈ S, w P = 1
  weighted_value_le_log_bound : ∀ P ∈ S, w P ≤ Real.log P / Λ

namespace indexed_polynomial_family_parameter_condition

def BoundedFiltration (ω : indexed_polynomial_family_parameter_condition) (lo hi : ℝ) : Prop := ∀ P ∈ ω.S, lo ≤ (P : ℝ) ∧ (P : ℝ) ≤ hi

def complex_realization_condition (ω : indexed_polynomial_family_parameter_condition) (Y : ℕ) (ζ : ℝ) : Prop := ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + ζ)

open Classical in
def hol_101 (ω : indexed_polynomial_family_parameter_condition) (ε : ℝ) (Q : Nat.Primes → Prop) : Prop := ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε

end indexed_polynomial_family_parameter_condition

structure FlatUltrafilterModel where
  A : DenseRationalPlaceSystem
  d : SubspaceDegree A
  exists_bihomogeneous_coordinates : d.UniformBoxBounds 2000
  exact : prime_component_map_sup A
  exists_int_of_linear_tests : pri_102
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, CommonMeasureFamily (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Ari_102.Pri_101.DerivationEmbeddingInvariance (digits P)

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel)

def con_100 (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : characteristic_locus → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  if h : 7 ≤ (P : ℕ) then (w.core P).exi_102 (sum_filtration_increments (w.sys P h) n a E) else 0

def indicator_transform_at_six (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : characteristic_locus → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).exi_102 ((w.digits P).indicator_transform_at_six (mat_100 P γ) e)

def WeightedFiberEstimate (x : w.A.M.F) (R B e : ℝ) : Prop := ∃ y, IsRat w.d y R B ∧ dist y x ≤ e

def IndexedClassPresentation (ω : indexed_polynomial_family_parameter_condition) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) {q : ℕ} (X : characteristic_locus → ZMod q) (x : w.A.M.F) (e τ ε : ℝ) :
    Prop :=
  ω.hol_101 ε fun P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ n), modular_event_bound τ E (exists_uniform_adjoint_residual_bound X) → dist (w.A.map_105 P x) (w.con_100 P n a E) ≤ e

structure EquivariantApproximation (ω : indexed_polynomial_family_parameter_condition) (q : ℕ) [NeZero q] (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (characteristic_locus → ZMod q) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, siegel_uniformization_1 X → (Y X).mul_volume_ball_le_lintegral_of_circle_average = 0
  fix : ∀ X, siegel_uniformization_1 X → bou_100 X (Y X)
  approx : ∀ X, siegel_uniformization_1 X → w.WeightedFiberEstimate (Y X) R B e
  names : ∀ X, siegel_uniformization_1 X → w.IndexedClassPresentation ω n a X (Y X) e τ ε

end FlatUltrafilterModel

end com_125
