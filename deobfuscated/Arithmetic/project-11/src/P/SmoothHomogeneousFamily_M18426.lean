import P.ArithmeticComplexityBounds_M32193

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.meromorphic_valuation_condition_2

open Ari_102 Ari_102.number_field_zeta_condition MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def SmoothHomogeneousFamily (S : PrimeCutoffData d n) (Z : σ → residue_measure) (p m : ℝ) : Prop :=
  S.prime_interval_estimate m fun P => ∃ E, modular_event_bound ((P : ℕ) ^ n) Z E p

abbrev rational_place_family_1 (A : DenseRationalPlaceSystem) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def prime_cutoff_compatible (S : PrimeCutoffData d n) (w : rational_place_family_1 A n σ) : Prop :=
  ∀ P ∈ S.finite_place_sum_bound, ∀ E (g : configuration_permutation_subgroup), siegel_uniformization_1 (fun ω α => E α ω) → g • w P E = w P fun α => prime_power_lift_condition_reindex g (E α)

def period_derivation_condition (S : PrimeCutoffData d n) (Z : σ → residue_measure) (w : rational_place_family_1 A n σ) (y : A.M.F) (e p m : ℝ) :
    Prop :=
  S.prime_interval_estimate m fun P => ∀ E, modular_event_bound ((P : ℕ) ^ n) Z E p → dist (A.map_105 P y) (w P E) ≤ e

def prime_cutoff_bound (S : PrimeCutoffData d n) (Z : σ → residue_measure) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  period_derivation_condition S Z (fun P E => S.exists_nonsingular_derivative_matrix P E a) y e p m

def paired_residue_bound (S : PrimeCutoffData d n) (a b : σ × Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, a x * sum_100 σ n S.κ x y * b y

def prime_cutoff_pairing (S : PrimeCutoffData d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(paired_residue_bound S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def prime_cutoff_sum (S : PrimeCutoffData d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.finite_prime_scale) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.prime_sum_constant_1) +
    Fintype.card (σ × Fin n) * (2 * S.combined_degree_bound_4 * (S.unimodular_lift_bound_2 : ℝ) ^ 2)

end ExplicitBounds_1.meromorphic_valuation_condition_2
