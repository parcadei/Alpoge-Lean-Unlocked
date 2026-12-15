import P.InvariantSiegelFamily_M52416

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.IntegralZeroSetBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ}

def permutation_support_condition (I : Finset prime_measure_index) (g : configuration_permutation_subgroup) : Prop := ∃ K : Finset prime_measure_index, Disjoint I K ∧ Renaming g.1 K

def mem_valuation_relation_of_basis_power (S : ThresholdIndexedPath d n) (I : Finset prime_measure_index) (y : A.M.F) (e m : ℝ) : Prop :=
  S.hol_101 m fun P => ∃ (Γ : Type) (E : characteristic_locus → Γ) (w : (A.res P).M.F), Indep E (PrimeLocalAnalysis.fin_110 I) ∧
    (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h E = E → h • w = w) ∧ dist (A.map_105 P y) w ≤ e

def algebraic_coordinate_polynomial_condition (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → augmented_index_sum) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  S.hol_101 m fun P => ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), modular_observable_condition ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : configuration_permutation_subgroup, (∀ α, prime_power_lift_condition_reindex h (E α) = E α) → h • w = w) ∧ dist (A.map_105 P y) w ≤ e

def IndependentTriple (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset prime_measure_index) (F : σ → augmented_index_sum)
    (g : configuration_permutation_subgroup) (p m : ℝ) : Prop :=
  S.hol_101 m fun P => ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), modular_observable_condition ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => prime_power_lift_condition_reindex g⁻¹ (E α) ω) (PrimeLocalAnalysis.fin_110 I)

structure ApproximateInvariantBounds (S : ThresholdIndexedPath d n) (I : Finset prime_measure_index) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.wit_100 y → S.wit_100 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : configuration_permutation_subgroup) (y : A.M.F), permutation_support_condition I g → S.wit_100 y → Φ y - a' * isi_100 y.exists_maximal_ideal_of_valuation ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.wit_100 y → Φ y ≤ a * isi_100 y.exists_maximal_ideal_of_valuation

end w_arith.E.IntegralZeroSetBounds
