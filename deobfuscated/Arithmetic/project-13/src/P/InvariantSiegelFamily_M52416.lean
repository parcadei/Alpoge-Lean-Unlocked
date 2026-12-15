import P.TrdegOfIndependentCoordinatePolynomial_M46731
import P.ExistsComputableThetaLevel_M07047

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def Inv_100 (S : ThresholdIndexedPath d n) (Z : σ → augmented_index_sum) (p m : ℝ) : Prop :=
  S.hol_101 m fun P => ∃ E, modular_observable_condition ((P : ℕ) ^ n) Z E p

abbrev rational_place_family (A : DenseRationalPlaceSystem) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def is_equivariant_submodule_map (S : ThresholdIndexedPath d n) (w : rational_place_family A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : configuration_permutation_subgroup), siegel_uniformization_1 (fun ω α => E α ω) → g • w P E = w P fun α => prime_power_lift_condition_reindex g (E α)

def backward_orbit_bound_1 (S : ThresholdIndexedPath d n) (Z : σ → augmented_index_sum) (w : rational_place_family A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.hol_101 m fun P => ∀ E, modular_observable_condition ((P : ℕ) ^ n) Z E p → dist (A.map_105 P y) (w P E) ≤ e

def PeriodicSubmodule (S : ThresholdIndexedPath d n) (Z : σ → augmented_index_sum) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  backward_orbit_bound_1 S Z (fun P E => S.ζ P E a) y e p m

def map_111 (S : ThresholdIndexedPath d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * sum_100 σ n S.κ x y * b y

def g_of_lefschetz_and_symmetric_operators (S : ThresholdIndexedPath d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(map_111 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def backward_orbit_weight_2 (S : ThresholdIndexedPath d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.galois_integral_label) +
    Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2)

end w_arith.E.SubmoduleLimitModel
