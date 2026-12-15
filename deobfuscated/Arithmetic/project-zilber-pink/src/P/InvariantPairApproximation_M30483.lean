module
public import P.DistLeOfRareResidueError_M33057
public import P.RationalUltrascale_M24752

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

structure InvariantPairApproximation (sc : RationalUltrascale) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.EquivariantApproximation sc.ω β q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  generated_algebra_of_ideal_bounds : w.GeneratedFunctionAlgebra sc.ω
  concatenate_intervals : nonnegative_function_family_bound sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q
  measure_eq_1 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

theorem InvariantPairApproximation.small_range_specialization {sc sc' : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc β q a) (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y)
    (hT : sc.T ≤ sc'.T) (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ)
    (height_bound_scaled_monomial : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.InvariantPairApproximation sc' β q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ height_bound_scaled_monomial ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.preserved_under_nonneg_shift, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.generated_algebra_of_ideal_bounds, J.concatenate_intervals, J.le_one, J.supp,
    height_bound_scaled_monomial, J.measure_eq_1.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans hG⟩, hd.trans he⟩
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

variable {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

def invariant_approximation_element {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)) (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) :
    w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y (X α)

def uniform_pair_approximation {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α), siegel_uniformization_1 (fun o α => X α o) →
    w.WeightedFiberEstimate (w.invariant_approximation_element J X) R D (ε * Real.sqrt (Fintype.card σ))

open Classical in
def prime_power_approximation_1 {ν : Type} [Fintype ν] (P : Nat.Primes) (n : ℕ) (ε : ℝ)
    (E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (V : ν → characteristic_locus → 𝓞 L) : Prop :=
  siegel_uniformization_1 (fun o i => E i o) ∧ ∀ α τ', thi_100 (fun o => E (α, τ') o ≠ w.pow_100 P n (τ' • V α o)) ≤ ε

open Classical in
def galois_approximation_condition {ν : Type} [Fintype ν] (sc : RationalUltrascale) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → characteristic_locus → 𝓞 L) (x : w.W.M.F) : Prop :=
  x.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ w.WeightedFiberEstimate x sc.G sc.G sc.e ∧ sc.ω.hol_101 (1 / 10) fun P =>
    ∀ E : ν × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_approximation_1 P sc.n sc.τ E V →
      dist (w.dist_le_of_rare_residue_error P x) (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i)) ≤ sc.e

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
