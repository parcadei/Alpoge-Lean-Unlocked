module
public import P.ErrorBoundTransform_M77087

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
namespace ProjectiveKobayashiChain
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def scaled_weight (l : ℝ) (e : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => l.toNNReal * e (μ / l)

theorem error_transform_scaled_weight {l : ℝ} (hl : 0 < l) (k : ℕ) (e : ℝ → ℝ≥0) :
    error_bound_transform k (scaled_weight l e) = scaled_weight l (error_bound_transform k e) := by
  funext μ
  simp only [error_bound_transform, scaled_weight]
  have h1 : Real.toNNReal μ = l.toNNReal * Real.toNNReal (μ / l) := by
    rw [← Real.toNNReal_mul hl.le, mul_div_cancel₀ μ hl.ne']
  rw [h1, mul_div_assoc, ← mul_tsub, mul_div_assoc (l.toNNReal) (e (μ / l)) 2,
    ← mul_max_of_nonneg _ _ (by positivity)]

theorem scaled_weight_div_scale {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) (μ : ℝ) : scaled_weight l e μ / l.toNNReal = e (μ / l) := by
  unfold scaled_weight
  exact mul_div_cancel_left₀ _ (Real.toNNReal_pos.mpr hl).ne'

theorem integral_scaled_weight {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) :
    ∫ μ, (scaled_weight l e μ : ℝ) = l * (l * ∫ x, (e x : ℝ)) := by
  have h : ∀ μ, (scaled_weight l e μ : ℝ) = l * (e (μ / l) : ℝ) := fun μ => by
    simp [scaled_weight, Real.coe_toNNReal l hl.le]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => (e x : ℝ)) l, abs_of_pos hl, smul_eq_mul]

theorem profile_truncation_le (k : ℕ) (e : ℝ → ℝ≥0) (x : ℝ) : error_bound_transform k e x ≤ e x :=
  max_le tsub_le_self (half_le_self (by positivity))

theorem measurable_indexed_transform (k : ℕ) {e : ℝ → ℝ≥0} (he : Measurable e) : Measurable (error_bound_transform k e) := by
  unfold error_bound_transform
  exact (he.sub (measurable_real_toNNReal.div_const _)).max (he.div_const _)

theorem base_change_compatibility_mono (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.BaseChangeCompatibility ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.BaseChangeCompatibility ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hsum, hP⟩ := h X hX
  exact ⟨y, f, { hy with ht := hy.ht.trans hB }, eq_zero_of_rat_mul_integral, hsum.trans he, hP⟩


end ProjectiveKobayashiChain
end com_125
