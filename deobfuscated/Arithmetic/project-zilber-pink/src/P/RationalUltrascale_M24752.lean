module
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

structure FiniteSetWithZeroAndFinset where
  β : ℝ
  η : ℝ
  K : ℕ
  beta_condition : 0 < β
  inv_sq_pos : 0 < η
  scale_eq_4 : η ≤ 1 / 50

namespace FiniteSetWithZeroAndFinset

def tendsto_centered_value_log (g : FiniteSetWithZeroAndFinset) (i : ℕ) : Set ℝ := Set.Ioc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))

end FiniteSetWithZeroAndFinset

structure ValuativeRankOneBounds (g : FiniteSetWithZeroAndFinset) where
  φ : ℕ → ℝ≥0
  f : ℕ → ℕ
  pointwise_le : ∀ i, φ i ≤ 1
  φ_one : ∀ i, 2 ≤ f i → φ i = 1

namespace ValuativeRankOneBounds
variable {g : FiniteSetWithZeroAndFinset} (s : ValuativeRankOneBounds g)

def concatenate_intervals : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range g.K, if m < s.f i then s.φ i * (g.tendsto_centered_value_log i).indicator 1 μ else 0

def profile_transform (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.φ i : ℝ) * (g.tendsto_centered_value_log i).indicator 1 μ

def submodule_level_value (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.f i : ℝ) * (g.tendsto_centered_value_log i).indicator 1 μ

def rooted_direction_relation (hi : ℝ) : Prop := ∀ i < g.K, s.φ i ≠ 0 → s.f i ≠ 0 → g.β * Real.exp ((i + 1) * g.η) ≤ hi

end ValuativeRankOneBounds

structure RationalUltrascale where
  ω : indexed_polynomial_family_parameter_condition
  n : ℕ
  T : ℝ
  e : ℝ
  τ : ℝ
  G : ℝ
  lo : ℝ
  Y : ℝ
  exists_computable_growth_exponent : ω.BoundedFiltration lo Y
  one_le_parameter : 1 ≤ n
  log_bound_eq : n * Real.log Y ≤ T
  hundred_le_thirtieth_power : 100 ≤ T
  cubic_splitting_bound : T ≤ G
  ramification_index_pos : 0 < e
  linear_count_le_log_cube : e ≤ 1 / T
  tau_pos : 0 < τ
  tau_eq_1 : τ ≤ (e / T) ^ 4
  bound_trans_eq : (G / e) ^ 20 ≤ ω.Λ

def AdmissibleScale (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (T' : ℝ) : Prop :=
  (g.K : ℝ) ≤ T' ∧ Real.exp (g.K * g.η) ≤ T' ∧ T' ^ c ≤ g.β ∧ (g.β * T') ^ c ≤ sc.lo ∧
    (g.β * T') ^ c ≤ sc.ω.Λ ∧ sc.lo = (⌊sc.lo⌋₊ : ℝ) ∧ sc.ω.complex_realization_condition ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ sc.Y ≤ 2 * sc.lo

def FiniteMeasureScaleBounds (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) : Prop := (sc.e ≤ (sc.T ^ c)⁻¹ ∧ g.β⁻¹ ≤ sc.τ) ∧ AdmissibleScale c sc g sc.T

structure Tow_100 (g : FiniteSetWithZeroAndFinset) (L : ℕ) where
  exists_common_period_mod_ideal : ℕ → ℕ
  anti : Antitone exists_common_period_mod_ideal
  flat : ∀ i < L, exists_common_period_mod_ideal i = exists_common_period_mod_ideal 0
  zero : ∀ i, g.K ≤ i → exists_common_period_mod_ideal i = 0

namespace Tow_100
variable {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L)

def n : ℕ := t.exists_common_period_mod_ideal 0

def linear_functional_bound_of_thresholds (i : ℕ) : ℕ := t.exists_common_period_mod_ideal i - t.exists_common_period_mod_ideal (i + L)

def real_scale_1 (μ : ℝ) : ℝ :=
  if μ ≤ g.β then (t.exists_common_period_mod_ideal 0 : ℝ) else ∑ i ∈ Finset.range g.K, (t.exists_common_period_mod_ideal i : ℝ) * (g.tendsto_centered_value_log i).indicator 1 μ

def measure_profile (iA : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range iA, if m < t.linear_functional_bound_of_thresholds i then (g.tendsto_centered_value_log i).indicator 1 μ else 0

end Tow_100

def FiniteSetWithZeroAndFinset.ball_pair_weight (g : FiniteSetWithZeroAndFinset) (i₀ i₁ : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  if m = 0 then ∑ i ∈ Finset.Ico i₀ i₁, (g.tendsto_centered_value_log i).indicator 1 μ else 0

namespace FlatUltrafilterModel
variable (w : FlatUltrafilterModel)

structure InvariantPairApproximation (sc : RationalUltrascale) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.EquivariantApproximation sc.ω q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  concatenate_intervals : nonnegative_function_family_bound sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * sc.Y ^ sc.n ≤ sc.τ * q
  measure_eq_1 : Real.log q ≤ sc.T

theorem InvariantPairApproximation.small_range_specialization {sc sc' : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ) (height_bound_scaled_monomial : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.InvariantPairApproximation sc' q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ height_bound_scaled_monomial ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.concatenate_intervals, J.le_one, J.supp, height_bound_scaled_monomial,
    J.measure_eq_1.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy.mono hG hG, hd.trans he⟩
  · have h := J.names X hX
    unfold IndexedClassPresentation indexed_polynomial_family_parameter_condition.hol_101 at h ⊢
    classical
    refine le_trans ?_ (h.trans he)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hP
      simp only [Finset.mem_filter] at hP ⊢
      exact ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
    · intro P _ _
      exact sc.ω.nonneg P

variable {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def invariant_approximation_element {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (X : ∀ α, characteristic_locus → ZMod (q α)) : w.A.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y (X α)

def uniform_pair_approximation {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, characteristic_locus → ZMod (q α), siegel_uniformization_1 (fun ω α => X α ω) →
    w.WeightedFiberEstimate (w.invariant_approximation_element J X) R D (ε * Real.sqrt (Fintype.card σ))

def galois_approximation_condition (sc : RationalUltrascale) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → characteristic_locus → ℤ) (x : w.A.M.F) : Prop :=
  x.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ w.WeightedFiberEstimate x sc.G sc.G sc.e ∧ sc.ω.hol_101 (1 / 10) fun P =>
    ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω α => E α ω) →
      (∀ α, thi_100 (fun ω => E α ω ≠ derivation_residue_set _ (V α) ω) ≤ sc.τ) →
      dist (w.A.map_105 P x) (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (a α) (E α)) ≤ sc.e

end FlatUltrafilterModel

end com_125
