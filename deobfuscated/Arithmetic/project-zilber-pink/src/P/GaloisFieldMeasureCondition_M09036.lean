module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.InvariantPairApproximation_M30483
public import P.LocalExponentSumSubCorrection_M52190

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

def galois_equivariant_approximation_condition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.extension_set_of_finset ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : indexed_polynomial_family_parameter_condition) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.BoundedFiltration (lam ^ c) Y → w.parameter_size_condition ω Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.EquivariantApproximation ω β q n (bal_100 j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def galois_field_measure_condition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.finite_ball_scale_bound c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], nonnegative_function_family_bound sc.n a → g.is_ball_bound a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.EquivariantApproximation sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def galois_number_field_condition_7 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : FlatUltrafilterModel L) (m : ℕ) (ℓ : ℝ) (sc sc₁ : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (Lp : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → w.ball_scale_condition c' sc g → w.extension_set_of_finset ≤ ℓ →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (Lp * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (exists_common_period_mod_ideal : Fin k → Tow_100 g Lp) (iA is_term_binary_apply : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (infinite_place_bounds_1 : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ infinite_place_bounds_1 ∧ infinite_place_bounds_1 ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (exists_common_period_mod_ideal α).n ≤ 2 * m ∧ Lp ≤ iA α ∧ iA α ≤ is_term_binary_apply α ∧ is_term_binary_apply α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (is_term_binary_apply α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < is_term_binary_apply α → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 1) ∧ (∀ α i, is_term_binary_apply α ≤ i → (exists_common_period_mod_ideal α).exists_common_period_mod_ideal i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (exists_common_period_mod_ideal α).real_scale_1 μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * infinite_place_bounds_1 * real_measure_profile (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (exists_common_period_mod_ideal α).real_scale_1 (r α * μ) ≤ (∑ α, r α) * infinite_place_bounds_1 * real_measure_profile (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (exists_common_period_mod_ideal α).n ≤ 4 * (∑ α, r α) * infinite_place_bounds_1 + k * ℓ ^ c ∧
      ∀ (h_loc_18859 h_loc_11862 : L ≃ₐ[ℚ] L) (representation_mem_of_pair : ℕ) [NeZero representation_mem_of_pair] (inv_height_bound_iff_mul_mem : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ representation_mem_of_pair → Real.log representation_mem_of_pair ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1 ∧ inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1 ≤ representation_mem_of_pair ∧
          Real.exp (ℓ ^ c) ≤ inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1) →
        ∀ (unit_scale_pair_approx : ∀ α, w.InvariantPairApproximation sc₁ h_loc_18859 (inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1) (g.ball_pair_weight (iA α) (is_term_binary_apply α)))
          (JB : ∀ α, w.InvariantPairApproximation sc h_loc_11862 representation_mem_of_pair ((exists_common_period_mod_ideal α).measure_profile (iA α))),
          w.uniform_pair_approximation unit_scale_pair_approx ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (inv_height_bound_iff_mul_mem (exists_common_period_mod_ideal α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.uniform_pair_approximation JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

end com_125.Field.Quantitative_1
