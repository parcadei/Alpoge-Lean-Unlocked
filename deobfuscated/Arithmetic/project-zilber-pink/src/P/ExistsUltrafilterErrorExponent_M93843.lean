module
public import P.ExistsIntegralScaleExponent_M84227
public import P.BaseChangeCompatibilityMono_M61653
public import P.OneLeLogScaleIndex_M84127
public import P.ErrorBoundTransform_M60270

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace ProjectiveKobayashiChain

def galois_approximation_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (S l : ℝ)
    (e : ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence fun μ => e (μ / l)) β (fun _ => q) B err

theorem exists_ultrafilter_error_exponent (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → 2 ≤ iterated_ratio_closure → iterated_ratio_closure ^ c ≤ S → Real.log S ≤ iterated_ratio_closure → (∀ P ∈ ω.S, Real.log P ≤ iterated_ratio_closure) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → com_125.ProjectiveKobayashiChain.profile_scale_condition l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ iterated_ratio_closure ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * iterated_ratio_closure → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    galois_approximation_bound w ω S l e β q₀ B err →
    galois_approximation_bound w ω S l (error_bound_transform k e) β q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (error_bound_transform k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * iterated_ratio_closure ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := com_125.Field.Quantitative_1.exists_integral_scale_exponent L
  refine ⟨c, fun w ω β S G iterated_ratio_closure l B err k b q q₀ _ _ e hreg extension_size_le hL hLc hS hP hl h_loc_18329 he h_loc_11775 prime_measure_eq_4 h_le_3510 hb hbL hbq hq hB
    hlo_101 hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hlo_200 : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, uniform_points_of_dehomogenization⟩ := he
  have h_loc_24996 : (fun μ => com_125.ProjectiveKobayashiChain.scaled_weight l e μ / l.toNNReal) = fun μ => e (μ / l) :=
    funext (com_125.ProjectiveKobayashiChain.scaled_weight_div_scale hlo_200 e)
  have h_loc_9861 : (fun μ => error_bound_transform k (com_125.ProjectiveKobayashiChain.scaled_weight l e) μ / l.toNNReal) = fun μ => error_bound_transform k e (μ / l) := by
    rw [com_125.ProjectiveKobayashiChain.error_transform_scaled_weight hlo_200]; exact funext (com_125.ProjectiveKobayashiChain.scaled_weight_div_scale hlo_200 _)
  have hmeas : Measurable (com_125.ProjectiveKobayashiChain.scaled_weight l e) := by
    unfold com_125.ProjectiveKobayashiChain.scaled_weight
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have noe_100 : ∀ μ, (com_125.ProjectiveKobayashiChain.scaled_weight l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [com_125.ProjectiveKobayashiChain.scaled_weight, NNReal.coe_mul, Real.coe_toNNReal l hlo_200.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have h_loc_24055 : ∀ μ, 0 ≤ μ → (com_125.ProjectiveKobayashiChain.scaled_weight l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ hlo_200.le)
    simp only [com_125.ProjectiveKobayashiChain.scaled_weight, NNReal.coe_mul, Real.coe_toNNReal l hlo_200.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this hlo_200.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, com_125.ProjectiveKobayashiChain.scaled_weight l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have eva_108 : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [com_125.ProjectiveKobayashiChain.scaled_weight, h0])
    obtain ⟨h1, h2⟩ := uniform_points_of_dehomogenization _ eva_108
    constructor
    · exact (div_le_div_iff_of_pos_right hlo_200).mp h1
    · have := (div_le_iff₀ hlo_200).mp h2; linarith
  have combine_arithmetic_bounds : w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) =>
      profile_sequence fun μ => com_125.ProjectiveKobayashiChain.scaled_weight l e μ / l.toNNReal) β (fun _ => q₀) B err := by
    rw [h_loc_24996]; exact h
  have h1 := hc w ω β S G iterated_ratio_closure l B err k b q q₀ (com_125.ProjectiveKobayashiChain.scaled_weight l e) hreg extension_size_le hL hLc hS hP hl h_loc_18329 hmeas noe_100 h_loc_24055
    hsupp h_loc_11775 prime_measure_eq_4 h_le_3510 hb hbL hbq hq hB hlo_101 hq₀ combine_arithmetic_bounds
  rw [h_loc_9861] at h1
  unfold galois_approximation_bound
  refine com_125.Field.Quantitative_1.ProjectiveKobayashiChain.base_change_compatibility_mono w h1 (le_of_eq ?_) le_rfl
  rw [com_125.ProjectiveKobayashiChain.error_transform_scaled_weight hlo_200, com_125.ProjectiveKobayashiChain.integral_scaled_weight hlo_200, com_125.ProjectiveKobayashiChain.integral_scaled_weight hlo_200]
  field_simp

end ProjectiveKobayashiChain

end com_125.Field.Quantitative_1
