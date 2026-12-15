module
public import P.ExistsIntegralScaleExponent_M54999
public import P.ProfileTruncationLe_M77227
public import P.OneLeLogScaleIndex_M84127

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

def galois_approximation_bound (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => e (μ / l)) (fun _ => q) B err

def profile_scale_condition (l : ℝ) (e : ℝ → ℝ≥0) : Prop :=
  Measurable e ∧ (∀ x, e x ≤ 1) ∧ (∀ x, 0 ≤ x → (e x : ℝ) ≤ x) ∧ ∀ x, e x ≠ 0 → x ∈ Set.Icc (1 / l) 2

theorem profile_scale_condition.error_bound_transform {l : ℝ} {e : ℝ → ℝ≥0} (h : profile_scale_condition l e) (k : ℕ) : profile_scale_condition l (error_bound_transform k e) := by
  obtain ⟨hm, h1, hx, hs⟩ := h
  refine ⟨measurable_indexed_transform k hm, fun x => (profile_truncation_le k e x).trans (h1 x),
    fun x hx0 => (NNReal.coe_le_coe.mpr (profile_truncation_le k e x)).trans (hx x hx0), fun x eva_108 => hs x ?_⟩
  intro h0
  apply eva_108
  exact le_antisymm ((profile_truncation_le k e x).trans h0.le) (by positivity)

theorem profile_scale_condition.iterate {l : ℝ} {e : ℝ → ℝ≥0} (h : profile_scale_condition l e) (k n : ℕ) :
    profile_scale_condition l ((com_125.error_bound_transform k)^[n] e) := by
  induction n generalizing e with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (h.error_bound_transform k)

theorem exists_ultrafilter_error_exponent : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    UltrafilterScale ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → profile_scale_condition l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    galois_approximation_bound w ω S l e q₀ B err →
    galois_approximation_bound w ω S l (error_bound_transform k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (error_bound_transform k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := exists_integral_scale_exponent
  refine ⟨c, fun w ω S G L l B err k b q q₀ _ _ e hreg hL hLc hS hP hl h_loc_18329 he h_loc_11775 prime_measure_eq_4 h_le_3510 hb hbL hbq hq hB
    hlo_101 hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1]
  have hlo_200 : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, uniform_points_of_dehomogenization⟩ := he
  have h_loc_24996 : (fun μ => scaled_weight l e μ / l.toNNReal) = fun μ => e (μ / l) := funext (scaled_weight_div_scale hlo_200 e)
  have h_loc_9861 : (fun μ => error_bound_transform k (scaled_weight l e) μ / l.toNNReal) = fun μ => error_bound_transform k e (μ / l) := by
    rw [error_transform_scaled_weight hlo_200]; exact funext (scaled_weight_div_scale hlo_200 _)
  have hmeas : Measurable (scaled_weight l e) := by
    unfold scaled_weight
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have noe_100 : ∀ μ, (scaled_weight l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [scaled_weight, NNReal.coe_mul, Real.coe_toNNReal l hlo_200.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have h_loc_24055 : ∀ μ, 0 ≤ μ → (scaled_weight l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ hlo_200.le)
    simp only [scaled_weight, NNReal.coe_mul, Real.coe_toNNReal l hlo_200.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this hlo_200.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, scaled_weight l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have eva_108 : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [scaled_weight, h0])
    obtain ⟨h1, h2⟩ := uniform_points_of_dehomogenization _ eva_108
    constructor
    · exact (div_le_div_iff_of_pos_right hlo_200).mp h1
    · have := (div_le_iff₀ hlo_200).mp h2; linarith
  have combine_arithmetic_bounds : w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => scaled_weight l e μ / l.toNNReal)
      (fun _ => q₀) B err := by rw [h_loc_24996]; exact h
  have h1 := hc w ω S G L l B err k b q q₀ (scaled_weight l e) hreg hL hLc hS hP hl h_loc_18329 hmeas noe_100 h_loc_24055 hsupp h_loc_11775 prime_measure_eq_4 h_le_3510
    hb hbL hbq hq hB hlo_101 hq₀ combine_arithmetic_bounds
  rw [h_loc_9861] at h1
  unfold galois_approximation_bound
  refine base_change_compatibility_mono w h1 (le_of_eq ?_) le_rfl
  rw [error_transform_scaled_weight hlo_200, integral_scaled_weight hlo_200, integral_scaled_weight hlo_200]
  field_simp

end ProjectiveKobayashiChain
end com_125
