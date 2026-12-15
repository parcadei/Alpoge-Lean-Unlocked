module

public import P.Eval2PderivSumSmulMap_M00513
public import P.SiegelScaleEstimate_M48164

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

def radius_weighted_sign_order_data (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : SignOrderData r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def product_siegel_family {sc : RationalUltrascale} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α)) :
    Inv_100 w (∀ α, ZMod (Q α)) :=
  Inv_100.wei_100 fun α => Inv_100.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toEquivariantApproximation.toInv_100

def fiber_residue_weight (P : Nat.Primes) (n : ℕ) (a : Φ → SignOrderData r) (E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : marked_geometric_fiber) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then prime_power_fiber_scaling_finset_sum Finset.univ fun φ => optional_residue_weight (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

def prime_residue_transform (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : characteristic_locus → ∀ α : Φ × Fin (r + 1), ZMod (Q α)) :
    (w.core P).W'.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition (w.core P).W' fun o => restrict_residue_prefix i (A o)) ⊞₂
    ρ₀ • witt_lift_matrix_condition (w.core P).W' A

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17
