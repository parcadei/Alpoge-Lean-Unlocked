module

public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.ExistsUniformWeightPowerBound_M38826
public import P.LocalExponentSumSubCorrection_M52190

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def RationalUltrascale.depth (sc : RationalUltrascale) (m : ℕ) : RationalUltrascale where
  ω := sc.ω
  n := max 1 (min m sc.n)
  T := sc.T
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := le_max_left _ _
  log_bound_eq := by
    rcases le_or_gt 0 (Real.log sc.Y) with h | h
    · calc ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ (sc.n : ℝ) * Real.log sc.Y := by
            apply mul_le_mul_of_nonneg_right _ h
            exact_mod_cast max_le sc.one_le_parameter (min_le_right _ _)
        _ ≤ sc.T := sc.log_bound_eq
    · have h0 : ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le
      linarith [sc.hundred_le_thirtieth_power]
  hundred_le_thirtieth_power := sc.hundred_le_thirtieth_power
  cubic_splitting_bound := sc.cubic_splitting_bound
  ramification_index_pos := sc.ramification_index_pos
  linear_count_le_log_cube := sc.linear_count_le_log_cube
  tau_pos := sc.tau_pos
  tau_eq_1 := sc.tau_eq_1
  bound_trans_eq := sc.bound_trans_eq

theorem RationalUltrascale.depth_index {sc : RationalUltrascale} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ sc.n) : (RationalUltrascale.depth sc m).n = m := by
  show max 1 (min m sc.n) = m
  rw [min_eq_left h2, max_eq_right h1]

theorem RationalUltrascale.depth_scale_parameters (sc : RationalUltrascale) (m : ℕ) :
    (RationalUltrascale.depth sc m).ω = sc.ω ∧ (RationalUltrascale.depth sc m).T = sc.T ∧ (RationalUltrascale.depth sc m).e = sc.e ∧
      (RationalUltrascale.depth sc m).τ = sc.τ ∧ (RationalUltrascale.depth sc m).G = sc.G ∧ (RationalUltrascale.depth sc m).lo = sc.lo ∧
      (RationalUltrascale.depth sc m).Y = sc.Y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev galois_weight_type (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0

def galois_weight_type.power_series_evaluation_condition (g : FiniteSetWithZeroAndFinset) (m : ℕ) (a : galois_weight_type L) : Prop :=
  ∀ τ, nonnegative_function_family_bound m (a τ) ∧ g.is_ball_bound (a τ) ∧ ∀ k μ, a τ k μ ≤ 1

def galois_weight_pairing_2 (m : ℕ) (a a' : galois_weight_type L) : ℝ := ∑ τ, profile_comparison m (a τ) (a' τ)

def galois_weight_bound_2 (m : ℕ) (a : galois_weight_type L) : ℝ := ∑ τ, weight_family_integral m (a τ)

def galois_weight_pairing_1 (m : ℕ) (a a' : galois_weight_type L) : ℝ := galois_weight_pairing_2 m a a + galois_weight_pairing_2 m a' a' - 2 * galois_weight_pairing_2 m a a'

def SublatticeShiftAndTailConditions (w : Quantitative_1.FlatUltrafilterModel L) (sc : RationalUltrascale) (c : ℕ) (B : ℝ) (m : ℕ) (a : galois_weight_type L) : Prop :=
  1 ≤ m ∧ m ≤ sc.n ∧ ∃ g : FiniteSetWithZeroAndFinset, w.ball_scale_condition c sc g ∧ g.β * sc.T ≤ B ∧ galois_weight_type.power_series_evaluation_condition g m a

def SmallRangeSequence (w : Quantitative_1.FlatUltrafilterModel L) (sc : RationalUltrascale) (m q : ℕ) : Prop :=
  sc.Y ^ m * sc.lo ≤ q ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

structure EquivariantArithmeticFamily (w : Quantitative_1.FlatUltrafilterModel L) (sc : RationalUltrascale) (c : ℕ) (B : ℝ) where
  pow_100 : galois_weight_type L → (q : ℕ) → [NeZero q] → (characteristic_locus → mem_of_coordinate_extension w.D q) → w.W.M.F
  eqv : ∀ {m q : ℕ} [NeZero q] {a : galois_weight_type L}, SublatticeShiftAndTailConditions w sc c B m a → SmallRangeSequence w sc m q → Eqv (pow_100 a q)
  preserved_under_nonneg_shift : ∀ {m q : ℕ} [NeZero q] {a : galois_weight_type L} (X : characteristic_locus → mem_of_coordinate_extension w.D q), SublatticeShiftAndTailConditions w sc c B m a → SmallRangeSequence w sc m q →
    siegel_uniformization_1 X → mem_polar_cone_1 (pow_100 a q X)
  fix : ∀ {m q : ℕ} [NeZero q] {a : galois_weight_type L} (X : characteristic_locus → mem_of_coordinate_extension w.D q), SublatticeShiftAndTailConditions w sc c B m a → SmallRangeSequence w sc m q →
    siegel_uniformization_1 X → bou_100 X (pow_100 a q X)
  approx : ∀ {m q : ℕ} [NeZero q] {a : galois_weight_type L} (X : characteristic_locus → mem_of_coordinate_extension w.D q), SublatticeShiftAndTailConditions w sc c B m a → SmallRangeSequence w sc m q →
    siegel_uniformization_1 X → w.WeightedFiberEstimate (pow_100 a q X) sc.G sc.G (sc.e / sc.T ^ 2)
  zero : ∀ (q : ℕ) [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension w.D q), pow_100 0 q X = 0
  parameter_estimate : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q i)) (κ : ν → ℝ≥0), (Fintype.card ν : ℝ) ≤ sc.T →
    (∀ i, SublatticeShiftAndTailConditions w sc c B m (a i)) → (∀ i, SmallRangeSequence w sc m (q i)) → (∀ i, siegel_uniformization_1 (X i)) → (∀ i, κ i ≤ 1) →
    w.galois_approximation_condition (RationalUltrascale.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.conjugate_integer_family 1 (X i))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => κ i • pow_100 (a i) (q i) (X i))

end ExtendedRiemannHypothesis_1
