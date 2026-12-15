module
public import P.InvariantPairApproximation_M30483
public import P.WeightedFiberComparison_M05796
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.ConeOfNonnegativeFamily_M90789
public import P.UniformizationCoord_M01095

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem FlatUltrafilterModel.projection_sum_eq_zero_1 {ι : Type} (s : Finset ι) (u : ι → w.W.M.F)
    (h : ∀ i ∈ s, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0) : (prime_power_fiber_scaling_finset_sum s u).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  have h' : ∀ i ∈ s.toList, (u i).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun i hi => h i (Finset.mem_toList.mp hi)
  generalize s.toList = l at h'
  induction l with
  | nil => exact Mri_100.projection_eq_zero_of_galois
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [Mri_100.filtration_sum_projection, h' i (by simp), ih fun j hj => h' j (by simp [hj]), add_zero]

theorem FlatUltrafilterModel.uniformization_of_coordinate_family {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, nonnegative_function_family_bound n (a α))
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    prime_power_fiber_scaling_finset_sum s (fun i => w.exists_derivation_over_algebraic_extension.con_100 P n (a (e i)) (E (e i))) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.exists_derivation_over_algebraic_extension.con_100 P n (a α) (E α) := by
  exact w.exists_derivation_over_algebraic_extension.uniformization_of_coordinate_family P n a ha E hE s e he ha0

theorem ultrascale_ratio_lt_four_fifths (sc : RationalUltrascale) (hc : w.extension_set_of_finset ≤ sc.T) :
    (Fintype.card w.D : ℝ) *
        (sc.G + sc.G + w.extension_set_of_finset * (sc.G + sc.e / 2) * (2 * (sc.G + sc.e / 2) / (sc.e / 4))) /
        (18 * sc.e ^ 2 / (sc.G + sc.e / 2) * sc.ω.Λ) < 4 / 5 := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hΛ := sc.bound_trans_eq
  have hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  set G := sc.G
  set e := sc.e
  set Λ := sc.ω.Λ
  set d : ℝ := (Fintype.card w.D : ℝ)
  set c := w.extension_set_of_finset
  have hG : 100 ≤ G := hT.trans hle_120
  have combine_polynomial_atlases : c ≤ G := hc.trans hle_120
  have h_le_3399 : d ≤ G := hd.trans combine_polynomial_atlases
  have hc0 : 0 ≤ c := has_matrix_derivative_at_ratio.trans hd
  have hS : 0 < G + e / 2 := by linarith
  have hS2 : G + e / 2 ≤ 2 * G := by linarith
  have h_le_6996 : G ^ 20 ≤ e ^ 3 * Λ := by
    have h1 : G ^ 20 = e ^ 20 * (G / e) ^ 20 := by field_simp
    have h2 : e ^ 20 ≤ e ^ 3 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    have h_le_3902 : 0 ≤ Λ := le_trans (by positivity) hΛ
    calc G ^ 20 = e ^ 20 * (G / e) ^ 20 := h1
      _ ≤ e ^ 3 * Λ := mul_le_mul h2 hΛ (by positivity) (by positivity)
  have hden : 0 < 18 * e ^ 2 / (G + e / 2) * Λ := by
    have : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    positivity
  rw [div_lt_iff₀ hden]
  have h_loc_9582 : 2 * (G + e / 2) / (e / 4) = 8 * (G + e / 2) / e := by field_simp; ring
  rw [h_loc_9582]
  have hX2 : (G + e / 2) ^ 2 ≤ 4 * G ^ 2 := by nlinarith
  have hinner : G + G + c * (G + e / 2) * (8 * (G + e / 2) / e) ≤ 34 * G ^ 3 / e := by
    rw [show c * (G + e / 2) * (8 * (G + e / 2) / e) = 8 * c * (G + e / 2) ^ 2 / e by ring]
    have h1 : 8 * c * (G + e / 2) ^ 2 ≤ 32 * G ^ 3 := by
      have : 8 * c * (G + e / 2) ^ 2 ≤ 8 * G * (4 * G ^ 2) :=
        mul_le_mul (by linarith) hX2 (by positivity) (by positivity)
      nlinarith
    have h2 : (G + G) * e ≤ 2 * G ^ 3 := by nlinarith
    rw [le_div_iff₀ he, add_mul, div_mul_cancel₀ _ he.ne']
    linarith
  have hnum : d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2) ≤ 68 * G ^ 5 / e := by
    have h_loc_2407 : 0 ≤ G + G + c * (G + e / 2) * (8 * (G + e / 2) / e) := by positivity
    calc d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2)
        ≤ G * (34 * G ^ 3 / e) * (2 * G) :=
          mul_le_mul (mul_le_mul h_le_3399 hinner h_loc_2407 (by linarith)) hS2 hS.le (by positivity)
      _ = 68 * G ^ 5 / e := by ring
  have hrhs : 68 * G ^ 5 / e < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) := by
    rw [show 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) = 72 / 5 * e ^ 2 * Λ by field_simp; ring]
    rw [div_lt_iff₀ he]
    have h5 : 0 < G ^ 5 := by positivity
    have h_loc_8496 : (100 : ℝ) ≤ G ^ 15 := by
      calc (100 : ℝ) ≤ G := hG
        _ ≤ G ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    have : 68 * G ^ 5 < 72 / 5 * G ^ 20 := by
      have : G ^ 20 = G ^ 5 * G ^ 15 := by ring
      rw [this]; nlinarith
    nlinarith
  calc d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e))
      = d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2) / (G + e / 2) := by
        field_simp
    _ < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) := by
        rw [div_lt_iff₀ hS]; linarith

end com_125.Field.Quantitative_1
