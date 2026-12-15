module

public import P.LocalExponentSumSubCorrection_M52190
public import P.SatisfiesMaskedBounds_M82434

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

structure AdjointInvariantProjector (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ) : Prop where
  log_terms_le_fractional_powers : FiniteMeasureScaleBounds c sc g
  one_le_z : 100 ≤ z
  valuation_bound_of_transcendental_ratio : z ≤ S
  pow_le_scale_1 : S ^ c ≤ sc.T
  scale_error_le_fourth_pow : (sc.n : ℝ) ≤ z
  log_bound_eq : sc.n * Real.log sc.Y ≤ z
  filtration_mono : (g.K : ℝ) ≤ S
  exp_le_pow_mul_exp : Real.exp (g.K * g.η) ≤ 2
  scale_eq_4 : g.η ≤ (z ^ 3)⁻¹
  bound_eq_trans : (g.β * sc.T) ^ c ≤ sc.G

def family_mass (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ)

def ultrascale_ball_weight (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) : ℝ := sc.n * g.β * Real.exp (g.K * g.η)

def _root_.com_125.ValuativeRankOneBounds.rank_one_radius {g : FiniteSetWithZeroAndFinset} (s : ValuativeRankOneBounds g) : ℝ :=
  ∑ i ∈ Finset.range g.K, g.η * s.φ i * (s.f i * (g.β * Real.exp (i * g.η)))

structure Frame {σ : Type} [Fintype σ] (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ) (N : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) : Prop where
  card_le : (Fintype.card σ : ℝ) ≤ S
  eight_le_level : S ^ 20 ≤ N
  period_index_le_exp : (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ)
  tiles : ∀ α, g.is_ball_bound (a α)
  one_le_place_scale : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α
  measure_eq_1 : ∀ α, Real.log (q α) ≤ z
  omega_dvd_modulus : ∀ α, Ω α ∣ q α
  pow_mul_weight_le : ∀ α, sc.T ^ c * Ω α ≤ q α
  omega_mul_upsilon_le_exp : ∀ α, (q α : ℝ) ≤ 2 * sc.T ^ c * Ω α

def prime_incidence_weight {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (α : σ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => α ∈ A j), (Q j : ℕ)

variable (w : FlatUltrafilterModel)

def _root_.com_125.FlatUltrafilterModel.prime_pairing (P : Nat.Primes) (y z : w.A.M.F) : ℝ := (w.A.pl P).b y ((w.A.pl P).exists_fixed_tripotent_of_idempotent z)

variable {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def _root_.com_125.FlatUltrafilterModel.invariant_pair_value (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α))
    (X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) : w.A.M.F :=
  w.invariant_approximation_element (fun k : σ × Fin N => J k.1) X

def _root_.com_125.FlatUltrafilterModel.line_estimate_of_local_max (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) : w.A.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))

def residue_family_transform {σ : Type} [DecidableEq σ] {N : ℕ} {q q' bounded_range_condition : σ → ℕ} (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1)) (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1))
    (X' : ∀ k : σ × Fin N, characteristic_locus → ZMod (q' k.1)) : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1) :=
  fun k ω => if k.1 ∈ ch then X₁ k ω + ((E k ω).val : ZMod (q k.1)) + ((bounded_range_condition k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))
    else X₁ k ω

def _root_.com_125.FlatUltrafilterModel.residue_coordinate_family {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q bounded_range_condition : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (bounded_range_condition α)] (ch : Finset σ) (X₁ : ∀ k : σ × Fin N, characteristic_locus → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, characteristic_locus → ZMod (bounded_range_condition k.1)) : w.A.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ ch) fun k =>
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (X₁ k) (E k))

end ExtendedRiemannHypothesis_1
