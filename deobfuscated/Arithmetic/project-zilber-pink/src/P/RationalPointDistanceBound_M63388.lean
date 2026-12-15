module
public import P.WeightedIncidenceOperator_M91876
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M48227
public import P.SumModelLevelIntegrals_M77060
public import P.FiniteExceptionalFiberBound_M11661
public import P.ScaledFiltrationErrorLeOne_M67438

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace PrimeIdealModel
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓)

theorem model_level_integral_nonneg (𝔟 : SaturatedSiegelFamilyData M) (s : O) (E : ℝ) : 0 ≤ B.model_level_integral 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem rational_point_distance_bound {ι : O →+* prime_field_alg_closure P} {RationalSymplecticTransport : Fin_101.{0} (prime_field_alg_closure P)} (Z : GradedCoefficientSystem B ι RationalSymplecticTransport) {k : ℕ} (D : Data_1 M k)
    (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q) {u u' : O} (h_ne_zero_489 : u - u' ∈ 𝔓)
    (hu : D.uniform_polynomial_criterion (algebraMap O 𝔽 u, 1)) (hu' : D.uniform_polynomial_criterion (algebraMap O 𝔽 u', 1)) :
    dist (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 (algebraMap O 𝔽 u, 1)).exists_maximal_ideal_of_valuation))
        (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 (algebraMap O 𝔽 u', 1)).exists_maximal_ideal_of_valuation)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * Z.valuation_neighborhood_condition D.exi_107 ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) q / (q * k) +
        20 * (R₀ + 1)) := by
  obtain ⟨i, hi⟩ := B.integral_model_level_shift Z D u hq (R₀ + 1)
  set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
  set compatible_derivation : ℝ := Z.valuation_neighborhood_condition D.exi_107 ((ι u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) q with h_arg_12968
  set I : ℝ := ∫ a, B.model_level_integral (D.exi_107.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ)) with hI
  set has_normalized_inverse_data : ℝ := (4 * q ^ 2 * D.arithmetic_compatibility_of_three_comparisons + 2 * ((R₀ + 1 : ℕ) : ℝ) * compatible_derivation) / q with h_le_2249
  set S : ℝ := 4 * R₀ + 2 * has_normalized_inverse_data / k with hS
  have hI0 : 0 ≤ I := integral_nonneg fun a => B.model_level_integral_nonneg _ _ _
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_mem_1226 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hS0 : 0 ≤ S := by
    have : 0 ≤ has_normalized_inverse_data := le_trans hI0 hi
    positivity
  have h_loc_542 : ((P : ℕ) : O) ∈ 𝔓 := by
    rw [← Z.ker, RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero _ _
  have side : ∀ t : O, s - t ∈ 𝔓 → D.uniform_polynomial_criterion (algebraMap O 𝔽 t, 1) →
      dist (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 (algebraMap O 𝔽 t, 1)).exists_maximal_ideal_of_valuation))
        (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 (algebraMap O 𝔽 s, 1)).exists_maximal_ideal_of_valuation)) ^ 2 ≤ S := by
    intro t hP ht
    by_cases hst : s = t
    · rw [hst, dist_self]
      simpa using hS0
    · refine le_trans (B.finite_exceptional_fiber_bound D hk hR hst hP ht) ?_
      rw [hS]
      gcongr
  have h1 := side u (by rw [hs]; simpa using Ideal.mul_mem_right _ _ h_loc_542) hu
  have h2 := side u' (by
    have : s - u' = (u - u') + ((P : ℕ) : O) * ((i : ℕ) : O) := by rw [hs]; ring
    rw [this]; exact Ideal.add_mem _ h_ne_zero_489 (Ideal.mul_mem_right _ _ h_loc_542)) hu'
  set nilpotent_ad_exp := B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 (algebraMap O 𝔽 u, 1)).exists_maximal_ideal_of_valuation)
  set h_loc_13727 := B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 (algebraMap O 𝔽 u', 1)).exists_maximal_ideal_of_valuation)
  set xs := B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 (algebraMap O 𝔽 s, 1)).exists_maximal_ideal_of_valuation)
  have h_loc_16003 : dist nilpotent_ad_exp h_loc_13727 ≤ dist nilpotent_ad_exp xs + dist h_loc_13727 xs := by
    simpa [dist_comm xs h_loc_13727] using dist_triangle nilpotent_ad_exp xs h_loc_13727
  have hsq : dist nilpotent_ad_exp h_loc_13727 ^ 2 ≤ 4 * S := by
    have ha := dist_nonneg (x := nilpotent_ad_exp) (y := xs)
    have hb := dist_nonneg (x := h_loc_13727) (y := xs)
    have h0 := dist_nonneg (x := nilpotent_ad_exp) (y := h_loc_13727)
    nlinarith [sq_nonneg (dist nilpotent_ad_exp xs - dist h_loc_13727 xs)]
  refine le_trans hsq ?_
  have h_loc_4634 : (D.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ k * R₀ := by exact_mod_cast valuation_bound_le_mul D hR
  have hsplit : 2 * has_normalized_inverse_data / k = 8 * q * D.arithmetic_compatibility_of_three_comparisons / k + 4 * (R₀ + 1) * compatible_derivation / (q * k) := by
    rw [h_le_2249]; push_cast; field_simp; ring
  have h_loc_9582 : 8 * q * (D.arithmetic_compatibility_of_three_comparisons : ℝ) / k ≤ 8 * q * R₀ := by
    rw [div_le_iff₀ h_lt_380]; nlinarith
  have hlo_118 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  rw [hS, hsplit]
  linarith

end PrimeIdealModel
end com_125.Field
