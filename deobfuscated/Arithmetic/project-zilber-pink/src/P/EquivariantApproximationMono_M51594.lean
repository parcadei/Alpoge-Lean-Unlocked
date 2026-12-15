module
public import P.InvariantPairApproximation_M30483
public import P.MulVolumeBallLeLintegralOfCircleAverag_M76719
public import P.AdmissibleScaleOfLe_M09968

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.GaloisWeights
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field com_125.LogarithmicSums_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem equivariant_approximation_mono (w : FlatUltrafilterModel L) (sc : RationalUltrascale) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ} (ζ : w.EquivariantApproximation sc.ω β q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he : e ≤ sc.e) (hτ : sc.τ ≤ τ) (hε : ε ≤ sc.e) (combine_arithmetic_bounds : w.GeneratedFunctionAlgebra sc.ω) (hs : nonnegative_function_family_bound sc.n a)
    (hl : ∀ m μ, a m μ ≤ 1) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (h_loc_11213 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) (exh_100 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J : w.InvariantPairApproximation sc β q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', combine_arithmetic_bounds, hs, hl, hsupp, h_loc_11213, exh_100⟩, h⟩

theorem mul_pow_le_mul_pow_add_two {d Y B : ℝ} {k : ℕ} (hd : 1 ≤ d) (hY : 0 ≤ Y) (hB : 1 ≤ B) :
    Y * B ^ k ≤ d * Y * B ^ (k + 2) := by
  have h1 : B ^ k ≤ B ^ (k + 2) := pow_le_pow_right₀ hB (by omega)
  have h2 : 0 ≤ Y * B ^ (k + 2) := mul_nonneg hY (pow_nonneg (by linarith) _)
  calc Y * B ^ k ≤ Y * B ^ (k + 2) := mul_le_mul_of_nonneg_left h1 hY
    _ ≤ d * (Y * B ^ (k + 2)) := le_mul_of_one_le_left h2 hd
    _ = d * Y * B ^ (k + 2) := by ring

def rescale_rational_ultrascale (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := sc.log_bound_eq.trans (card_mul_le_mul_cube sc.hundred_le_thirtieth_power)
  hundred_le_thirtieth_power := (sc.hundred_le_thirtieth_power).trans (card_mul_le_mul_cube sc.hundred_le_thirtieth_power)
  cubic_splitting_bound := by
    have := (double_and_cube_le_pow sc.hundred_le_thirtieth_power hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  ramification_index_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_thirtieth_power]) _)
  linear_count_le_log_cube := inv_pow_le_inv_cube sc.hundred_le_thirtieth_power cS
  tau_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_thirtieth_power]) _)
  tau_eq_1 := inv_pow_le_fourth_power sc.hundred_le_thirtieth_power cS
  bound_trans_eq := hΛ

def normalize_rational_ultrascale (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := sc.log_bound_eq.trans (by linarith [sc.hundred_le_thirtieth_power])
  hundred_le_thirtieth_power := by linarith [sc.hundred_le_thirtieth_power]
  cubic_splitting_bound := by
    have := (double_and_cube_le_pow sc.hundred_le_thirtieth_power hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  ramification_index_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_thirtieth_power]) _)
  linear_count_le_log_cube := (inverse_power_bounds_1 sc.hundred_le_thirtieth_power cS).1
  tau_pos := lt_min sc.tau_pos (inv_pos.2 (pow_pos (by linarith [sc.hundred_le_thirtieth_power]) _))
  tau_eq_1 := (min_le_right _ _).trans (inverse_power_bounds_1 sc.hundred_le_thirtieth_power cS).2
  bound_trans_eq := hΛ

end com_125.Field.Quantitative_1.GaloisWeights
