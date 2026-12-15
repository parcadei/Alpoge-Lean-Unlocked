module
public import P.FiniteBallBoundMono_M92117
import P.ScaleSeparationEstimates_M45132
import P.ExistsMaximalIdealOfValuation_M25131
import P.SevenLeScale_M02033

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.LatticeVolume
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {c c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA is_term_binary_apply : κ → ℕ} {S : κ → ValuativeRankOneBounds g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)}
  {V : ∀ α, characteristic_locus → Θ α} {Ps : Finset (PadicComplexValuation L)}

open Classical in
theorem valuation_derivation_change_le : ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, letI := U.lv.h_arg_7989; ∀ p (hp : p ∈ Ps),
      sc.T * √(2 * ((sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
          2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * isi_100 (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq))) +
          U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) ≤
        sc.T ^ (-10 : ℤ) := by
  intro c₂ cF hc₂
  obtain ⟨c₀, hc₀⟩ := rank_one_family_bound (L := L) c₂ cF hc₂
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s H U p hp => ?_⟩
  letI := U.lv.h_arg_7989
  have hN2 := hc₀ c hc w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s H U
  have polynomial_relation_iff : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  set T := sc.T with h_arg_14208
  set N := isi_100 (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)) with h_loc_22791
  set k : ℝ := (Fintype.card κ : ℝ) with h_arg_1200
  have h_loc_22210 : (100 : ℝ) ≤ T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < T := by linarith
  have hk : k ≤ T := H.card
  have matrix_comparison_of_local_data : 0 ≤ k := by positivity
  have hn : (sc.n : ℝ) ≤ T := sc.scale_index_le
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by positivity
  have hNe : N = isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) := (com_125.Field.MaskedCoefficientBounds.residue_map_preserves_invariants (h := w.toMaskedCoefficientBounds) p _).2
  have lie_103 : 0 ≤ N := by rw [hNe]; exact dist_nonneg
  have hN : N ≤ T ^ 3 := by
    rw [hNe]
    have h0 : 0 ≤ isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) := dist_nonneg
    by_contra hlt
    push_neg at hlt
    have : (T ^ 3) ^ 2 < isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) ^ 2 := by
      have h3 : 0 ≤ T ^ 3 := by positivity
      nlinarith
    have abv_100 : (T ^ 3) ^ 2 = T ^ 6 := by ring
    linarith
  set a : ℝ := T⁻¹ with h_loc_17518
  have ha0 : 0 < a := inv_pos.mpr adj_101
  have h_le_4924 : T * a = 1 := mul_inv_cancel₀ adj_101.ne'
  have harnack_imaginary_part : a ≤ 1 / 100 := by
    rw [h_loc_17518, one_div]; exact inv_anti₀ (by norm_num) h_loc_22210
  have h_le_3927 : a ≤ 1 := by linarith
  have hz : ∀ m : ℕ, (T ^ 30) ^ (-(m : ℤ)) = a ^ (30 * m) := by
    intro m
    rw [zpow_neg, zpow_natCast, ← pow_mul, h_loc_17518, inv_pow]
  have field_condition_of_matrix_valuation : U.sc₂.T ^ (-9 : ℤ) = a ^ 270 := by rw [polynomial_relation_iff]; exact hz 9
  have frame_sub_ne_zero : U.sc₂.T ^ (-10 : ℤ) = a ^ 300 := by rw [polynomial_relation_iff]; exact hz 10
  have finite_prime_condition_of_max_valuation_diff : U.sc₂.T ^ (-4 : ℤ) = a ^ 120 := by rw [polynomial_relation_iff]; exact hz 4
  have h_loc_6294 : (T ^ 30)⁻¹ = a ^ 30 := by rw [h_loc_17518, inv_pow]
  have projection_relations_vanish : T ^ (-10 : ℤ) = a ^ 10 := by
    rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, h_loc_17518, inv_pow]
  rw [field_condition_of_matrix_valuation, frame_sub_ne_zero, finite_prime_condition_of_max_valuation_diff, h_loc_6294, projection_relations_vanish]
  have hle : ∀ i j : ℕ, i ≤ j → a ^ j ≤ a ^ i := fun i j hij => pow_le_pow_of_le_one ha0.le h_le_3927 hij
  have h1 : ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ 2 * a ^ 28 := by
    calc ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ (2 * T) * T * a ^ 30 := by
          gcongr
          linarith
      _ = 2 * (T * a) ^ 2 * a ^ 28 := by ring
      _ = 2 * a ^ 28 := by rw [h_le_4924]; ring
  have h2 : 2 * k * (4 * a ^ 270) * N ≤ a ^ 28 := by
    calc 2 * k * (4 * a ^ 270) * N ≤ 2 * T * (4 * a ^ 270) * T ^ 3 := by gcongr
      _ = 8 * (T * a) ^ 4 * (a ^ 28 * a ^ 238) := by ring
      _ ≤ 8 * 1 * (a ^ 28 * a ^ 1) := by
          rw [h_le_4924, one_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle 1 238 (by norm_num)) (by positivity))
            (by norm_num)
      _ ≤ a ^ 28 := by
          have : 0 ≤ a ^ 28 := by positivity
          rw [pow_one]; nlinarith
  have h3 : a ^ 300 ≤ a ^ 28 := hle 28 300 (by norm_num)
  have hA : 2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300 ≤ (3 * a ^ 14) ^ 2 := by
    have : (3 * a ^ 14) ^ 2 = 9 * a ^ 28 := by ring
    have : 0 ≤ a ^ 28 := by positivity
    nlinarith
  have hS : √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 14 :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hTS : T * √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 13 := by
    calc _ ≤ T * (3 * a ^ 14) := by gcongr
      _ = 3 * (T * a) * a ^ 13 := by ring
      _ = 3 * a ^ 13 := by rw [h_le_4924]; ring
  have h4 : a ^ 300 ≤ a ^ 13 := hle 13 300 (by norm_num)
  have h5 : k * a ^ 120 ≤ a ^ 13 := by
    calc k * a ^ 120 ≤ T * a ^ 120 := by gcongr
      _ = (T * a) * a ^ 119 := by ring
      _ = a ^ 119 := by rw [h_le_4924]; ring
      _ ≤ a ^ 13 := hle 13 119 (by norm_num)
  have abv_100 : 5 * a ^ 13 ≤ a ^ 10 := by
    have e : a ^ 13 = a ^ 10 * a ^ 3 := by ring
    have : a ^ 3 ≤ a ^ 1 := hle 1 3 (by norm_num)
    have : 0 ≤ a ^ 10 := by positivity
    rw [e, pow_one] at *
    nlinarith
  linarith

end com_125.Field.Quantitative_1.subspace_bound_condition.LatticeVolume
