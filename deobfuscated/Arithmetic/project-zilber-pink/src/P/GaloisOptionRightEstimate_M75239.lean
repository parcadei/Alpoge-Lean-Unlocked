module
public import P.PeriodUniformization_M74610
public import P.ExistsAlgClosedValuationExtension_M10891
import P.FiniteModificationOfImage_M24890
import P.ExistsWeightApproximation_M98102
import P.ExistsDerivationOverAlgebraicExtension_M42796
import P.PrimePowerSumEqSumComponents_M87564
import P.WeightedFiberComparison_M05796
import P.ExistsMaximalIdealOfValuation_M25131
import P.EventuallyAndOfFieldExtensions_M51302
import P.FinitePointModificationCongr_M12300
import P.DistNormalizedEqAbsShift_M03228
import P.DistNormalizeLeOfZero_M88122
import P.WeightedValueEqProjection_M05780
public import P.ScaledRatioLeOneEighth_M07769

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem galois_option_right_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix h_le_7469 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (scaled_pair_sum : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, nonnegative_function_family_bound n (b i)) (h_loc_391 : 1 ≤ pair_indexed_matrix)
    (weight_le : ∀ i m μ, (b i m μ : ℝ) ≤ pair_indexed_matrix) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < h_le_7469)
    (prime_lower_bound : ∀ P ∈ ω.S, h_le_7469 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j), scaled_pair_sum) m μ ≤ b (none, scaled_pair_sum) m μ ∧
      b (none, scaled_pair_sum) (m + 1) μ ≤ b (some (.inr j), scaled_pair_sum) m μ) {k : ℕ} (hk : 3 ≤ k)
    (weight_difference_bound : ∀ m μ, (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ≠ 0 → μ ≤ pair_indexed_matrix ∧
      2 * μ / k ≤ (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ∧
      (b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ ≤ μ)
    (heq : ∀ τ', τ' ≠ scaled_pair_sum → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L) (hV : ∀ α, Loc (V α)) (hω : w.GeneratedFunctionAlgebra ω) (extension_size_le : w.extension_set_of_finset ≤ T)
    (exists_residue_coordinates : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_approximation_1 P n τ E V)
    (cN : Fin k → ℤ) (hc : Function.Injective cN) (exh_100 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T)
    (residue_injective_outside_exception : ω.hol_101 ε fun P => Function.Injective (fun v => (cN v : ZMod P)))
    (D : weighted_atlas_transform.Data_1 w.W.M k) (hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.type_a_weight_parity_condition (D.z v)) (hD : ∀ v, w.height_1 (D.z v) ≤ B)
    (outside_exceptional_primes : ∀ v, ω.hol_101 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n τ E V → dist (w.dist_le_of_rare_residue_error P (D.z v)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b
        (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {h_arg_7965 : ℝ} {x : w.W.M.F} (hx₀ : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hxA : w.WeightedFiberEstimate x R B e)
    (hx : ω.hol_101 h_arg_7965 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n τ E' V →
      dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (b ∘ Equiv.swap (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum)) E') ≤ e)
    (hε : h_arg_7965 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (h_loc_6168 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 (1, 0)).exists_maximal_ideal_of_valuation) x ≤ 3 * (e₁ + e) + 2 * pair_indexed_matrix * T / k + 10 := by
  classical
  have h_loc_7766 : PLift ((((k : ℝ) + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) := ⟨hΛ⟩
  clear hΛ
  have matrix_comparison_of_local_data : 0 < k := by omega
  have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast matrix_comparison_of_local_data
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.lie_word_height_nonneg (hfin ⟨0, matrix_comparison_of_local_data⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have hlo_118 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, matrix_comparison_of_local_data⟩)
  have adj_101 : 0 ≤ T := by linarith only [hT]
  have h_le_8598 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    rw [Fintype.card_option]; push_cast; linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (σ₀ ⊕ σ₁))]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have h_le_5569 : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hcard, h_le_8598, hD1]
  have h_ne_85 : 1 ≤ w.extension_set_of_finset := hD1.trans w.card_domain_le_bound
  have h_loc_11165 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hG : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
      rw [w.card_eq_finrank_1]
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod]
    push_cast
    rw [hG]
    linarith only [hcard]
  set exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => weighted_incidence_operator (((cN v : ℤ)) : 𝓞 L) with h_ne_zero_105
  set GradedDomain : ℕ := Finset.univ.sup D.R with h_loc_5131
  have h_le_6836 : ∀ v, D.R v ≤ GradedDomain := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => (((cN v : ℤ) : L) : OnePoint L) with hnd
  have h_inj_82 : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set pairing_condition_of_abs_det_le : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_arg_12727
  have h_loc_22856 : ∀ v, pairing_condition_of_abs_det_le (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_arg_12727, dif_pos hex]
    rw [h_inj_82 hex.choose_spec]
  have dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1 := by
    intro v
    simp [h_ne_zero_105, weighted_incidence_operator, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0 := by
    intro v v' h_loc_23247
    simp only [h_ne_zero_105]
    rw [incidence_minor_eq_sub]
    intro h
    apply h_loc_23247
    apply hc
    have h' : ((cN v - cN v' : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by simpa using h
    have := Int.cast_injective h'
    omega
  set Hn : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with h_le_6175
  have h_loc_5617 : 1 ≤ Hn := by omega
  have h_loc_10672 : ∀ v, |((cN v : ℤ) : ℝ)| + 1 ≤ Hn := by
    intro v
    have hle : (cN v).natAbs ≤ Finset.univ.sup (fun v => (cN v).natAbs) :=
      Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)
    rw [h_le_6175]
    push_cast
    rw [← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)]
    have : ((cN v).natAbs : ℝ) ≤ (Finset.univ.sup (fun v => (cN v).natAbs) : ℕ) := by exact_mod_cast hle
    linarith
  have hH : ∀ v i i', NumberField.house ((exists_factorial_unit_threshold_of_std v i i' : 𝓞 L) : L) ≤ Hn := fun v i i' =>
    (incidence_entry_norm_le (cN v) i i').trans (h_loc_10672 v)
  have h_loc_216 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_loc_5617
  have hp₁ : NumberField.house (((1 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact h_loc_216
  have hp₂ : NumberField.house (((0 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + exists_factorial_unit_threshold_of_std v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2 ≠ 0 := by
    intro v
    simp [h_ne_zero_105, weighted_incidence_operator]
  have h_loc_8874 : ∀ v, matrix_pair_value (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := by
    intro v
    simp [matrix_pair_value, h_ne_zero_105, weighted_incidence_operator, hnd, weighted_atlas_transform.field_range_le_of_ratios_generate]
  have h_loc_11918 : ∀ v, w.type_a_weight_parity_condition (pairing_condition_of_abs_det_le (nd v)) := fun v => by rw [h_loc_22856]; exact hfin v
  have h_loc_6706 : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (pairing_condition_of_abs_det_le (nd v)) GradedDomain := fun v => by rw [h_loc_22856]; exact (D.int v).mono (h_le_6836 v)
  obtain ⟨hFf, h_le_5518, h_monic_9, eventually_common_zero_condition, h_arg_2681, h_arg_5012, h_arg_8948⟩ := uniform_box_estimate w exists_factorial_unit_threshold_of_std dif_105 hap h_loc_5617 hH (p := (1, 0))
    isCoprime_one_left hp₁ hp₂ hoff nd h_loc_8874 pairing_condition_of_abs_det_le h_loc_11918 h_loc_6706 OnePoint.infty (by simp [weighted_atlas_transform.field_range_le_of_ratios_generate])
  have h_finite_24 := uniform_box_matrix_estimate w exists_factorial_unit_threshold_of_std dif_105 hap h_loc_5617 hH (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left
    (by simpa using hoff) nd h_loc_8874 pairing_condition_of_abs_det_le h_loc_11918 h_loc_6706 OnePoint.infty (by simp [weighted_atlas_transform.field_range_le_of_ratios_generate])
  set F := projective_interpolant nd pairing_condition_of_abs_det_le GradedDomain OnePoint.infty with h_loc_13165
  have h_loc_15704 : D.exi_107.exi_113 (1, 0) = F := by
    rw [h_loc_13165]
    unfold projective_interpolant
    rw [interpolation_data_estimate D (Finset.univ.image nd) pairing_condition_of_abs_det_le GradedDomain nd (by simp)
      (fun v => by rw [generators_eq_homogeneous_polynomial D (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std := exists_factorial_unit_threshold_of_std) (fun v => hg v) v]; exact h_loc_8874 v)
      (fun v => (h_loc_22856 v).symm) h_le_6836]
    rfl
  rw [h_loc_15704]
  have h_loc_5714 : (GradedDomain : ℝ) ≤ R := by
    obtain ⟨v, -, wed_100⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, matrix_comparison_of_local_data⟩, Finset.mem_univ _⟩ D.R
    have e : (GradedDomain : ℝ) = D.R v := by rw [h_loc_5131, wed_100]
    rw [e]
    exact hR v
  have h_le_7429 : Real.log Hn ≤ T := by
    obtain ⟨v, -, wed_100⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, matrix_comparison_of_local_data⟩, Finset.mem_univ _⟩ (fun v => (cN v).natAbs)
    have e : (Hn : ℝ) = 1 + |(cN v : ℝ)| := by
      rw [h_le_6175, wed_100]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact exh_100 v
  set Adj_101 : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with h_mem_2392
  have h_loc_20888 : PLift (Adj_101 ^ 10 ≤ ω.Λ) := h_loc_7766
  have h_loc_9034 : (0 : ℝ) ≤ GradedDomain := Nat.cast_nonneg _
  obtain ⟨h_le_1862, coefficient_linear_map_3, hBS, h_le_706, h_loc_3341⟩ : 300 ≤ Adj_101 ∧ (k : ℝ) + T + R + B + 1 ≤ Adj_101 ∧ (k : ℝ) * B ≤ Adj_101 ∧
      (k : ℝ) * GradedDomain ≤ Adj_101 ∧ 2 * R + 1 ≤ Adj_101 := common_parameter_bounds (by exact_mod_cast hk) hlo_118 hB0 hT h_loc_5714
  clear_value Adj_101
  clear h_mem_2392
  have h_lt_1189 : 0 < Adj_101 := lt_of_lt_of_le (by norm_num) h_le_1862
  have hS1 : (1 : ℝ) ≤ Adj_101 := by linarith only [h_le_1862]
  have hTS : T ≤ Adj_101 := by linarith only [coefficient_linear_map_3, val_151, hlo_118, hB0]
  have h_le_5340 : w.extension_set_of_finset ≤ Adj_101 := extension_size_le.trans hTS
  have h_loc_3902 : (Fintype.card w.D : ℝ) ≤ Adj_101 := h_le_5569.trans hTS
  have h_loc_22266 : ∑ v, w.height_1 (pairing_condition_of_abs_det_le (nd v)) ≤ k * B := by
    calc ∑ v, w.height_1 (pairing_condition_of_abs_det_le (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_loc_22856]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_lt_1015 : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos h_loc_216
  obtain ⟨hL, hL2⟩ := adjoint_dimension_estimate h_lt_1015 h_loc_23798 h_lt_1189 h_le_7429 h_loc_5714 coefficient_linear_map_3 hB0 h_le_706 val_151 hlo_118
  have h_loc_19600 : ht ((1, 0) : ℤ × ℤ) = 0 := by simp [ht]
  have hsq : ((k : ℝ) * GradedDomain) ^ 2 ≤ Adj_101 ^ 2 := pow_le_pow_left₀ (mul_nonneg h_loc_23798.le h_loc_9034) h_le_706 2
  have root_relations : Adj_101 ≤ Adj_101 ^ 4 := le_self_pow₀ hS1 (by norm_num)
  have hDF : w.height_1 F ≤ 4 * Adj_101 ^ 4 := by
    have h1 : w.extension_set_of_finset * ((k : ℝ) * GradedDomain) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * GradedDomain + 1)) + ht ((1, 0) : ℤ × ℤ)) ≤
        Adj_101 * Adj_101 ^ 2 * (2 * Adj_101) := by
      rw [h_loc_19600, add_zero]
      have hle_124 : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * GradedDomain + 1)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith only [h_loc_216])
          (by linarith only [mul_nonneg h_loc_23798.le h_loc_9034]))
      have ha : w.extension_set_of_finset * ((k : ℝ) * GradedDomain) ^ 2 ≤ Adj_101 * Adj_101 ^ 2 :=
        mul_le_mul h_le_5340 hsq (sq_nonneg _) h_lt_1189.le
      exact mul_le_mul ha hL2 hle_124 (by positivity)
    have e : Adj_101 * Adj_101 ^ 2 * (2 * Adj_101) = 2 * Adj_101 ^ 4 := by ring
    have h4 : 0 ≤ Adj_101 ^ 4 := by positivity
    have hF' := h_finite_24
    linarith only [hF', h_loc_22266, hBS, h1, e, root_relations, h4]
  have h_le_1814 : paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := by
    rw [Fin_101.weight_integral_eq_double_sum]
    exact w.W.mass
  have h_loc_4914 : |F.mul_volume_ball_le_lintegral_of_circle_average| ≤ k * GradedDomain := (h_le_5518.exists_uniform_weight_power_bound h_le_1814).2
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_loc_12557 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_loc_5162 : w.IsRat (κ • F.exists_maximal_ideal_of_valuation) (2 * GradedDomain) (4 * Adj_101 ^ 4) := by
    have h := (Ext.IsRat.exists_maximal_ideal_of_valuation hFf h_le_5518).smul κ
    refine h.mono ?_ ?_
    · rw [h_loc_12557, inv_mul_le_iff₀ h_loc_23798]
      linarith only [h_loc_4914]
    · rw [h_loc_12557]
      have h_loc_20869 : 0 ≤ w.height_1 F := w.lie_word_height_nonneg hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ val_151) h_loc_20869
      linarith only [this, hDF]
  have h_loc_16798 : w.WeightedFiberEstimate (κ • F.exists_maximal_ideal_of_valuation) (2 * GradedDomain) (4 * Adj_101 ^ 4) 0 := ⟨_, h_loc_5162, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * Adj_101) with hK
  have h_loc_13761 : 0 < K := by positivity
  have h_loc_18299 := w.exceptional_prime_card_bound hω eventually_common_zero_condition h_arg_2681 h_arg_5012 h_loc_13761
  have uniform_intermediate_valuation_condition_1 : ω.hol_101 (1 / 8) fun P => ∀ hP : P ∈ w.GermExpressionBound, eventually_common_zero_condition (w.pair_of_node_eq_some P hP) < K := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := ω) h_loc_18299 ?_ (fun P _ h => h)
    refine scaled_ratio_le_one_eighth h_le_1862 h_loc_20888.down ?_
    have hs0 : 0 ≤ ∑ v, w.height_1 (pairing_condition_of_abs_det_le (nd v)) := Finset.sum_nonneg fun v _ => w.lie_word_height_nonneg (h_loc_11918 v)
    have hlo_200 : 0 ≤ w.extension_set_of_finset * ((k : ℝ) * GradedDomain) ^ 2 * Real.log (2 * Hn * k * GradedDomain) := by
      rcases Nat.eq_zero_or_pos GradedDomain with h0 | hpos
      · rw [h0]; simp
      · have h_loc_15998 : (1 : ℝ) ≤ GradedDomain := by exact_mod_cast hpos
        refine mul_nonneg (mul_nonneg (by       linarith only [h_ne_85]) (sq_nonneg _)) (Real.log_nonneg ?_)
        exact one_le_mul_of_one_le_of_one_le    (one_le_mul_of_one_le_of_one_le
          (by linarith only [h_loc_216]) val_151) h_loc_15998
    have hX : 2 * (k : ℝ) * GradedDomain * (∑ v, w.height_1 (pairing_condition_of_abs_det_le (nd v)) + w.extension_set_of_finset * ((k : ℝ) * GradedDomain) ^ 2 *
        Real.log (2 * Hn * k * GradedDomain)) ≤ 2 * Adj_101 * (Adj_101 + Adj_101 ^ 4) :=
      quadratic_scale_estimate h_le_5340 hsq h_lt_1189 h_ne_85 hL h_loc_22266 hBS h_le_706 hs0 hlo_200
    have h_le_3011 : Adj_101 ^ 3 ≤ Adj_101 ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_loc_24386 : 0 ≤ 2 * (k : ℝ) * GradedDomain * (∑ v, w.height_1 (pairing_condition_of_abs_det_le (nd v)) + w.extension_set_of_finset * ((k : ℝ) * GradedDomain) ^ 2 *
        Real.log (2 * Hn * k * GradedDomain)) := by
      have := h_arg_5012 ∅
      rw [Finset.sum_empty] at this
      exact this
    calc (Fintype.card w.D : ℝ) * (2 * (k : ℝ) * GradedDomain * (∑ v, w.height_1 (pairing_condition_of_abs_det_le (nd v)) + w.extension_set_of_finset * ((k : ℝ) * GradedDomain) ^ 2 *
          Real.log (2 * Hn * k * GradedDomain))) ≤ Adj_101 * (2 * Adj_101 * (Adj_101 + Adj_101 ^ 4)) :=
          mul_le_mul h_loc_3902 hX h_loc_24386 h_lt_1189.le
      _ = 2 * Adj_101 ^ 3 + 2 * Adj_101 ^ 6 := by ring
      _ ≤ 20000 * Adj_101 ^ 6 := by linarith only [h_le_3011, pow_nonneg h_lt_1189.le 6]
  have h_loc_9061 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_approximation_1 P n τ E V →
      dist (w.dist_le_of_rare_residue_error P (D.z v)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b
        (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => outside_exceptional_primes v)
  have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := ω) hx h_loc_9061) residue_injective_outside_exception) uniform_intermediate_valuation_condition_1
  have h_loc_10644 : ω.hol_101 (h_arg_7965 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P (κ • F.exists_maximal_ideal_of_valuation)) ≤ e₁ + e + 2 * pair_indexed_matrix * T / k + 1 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := ω) szp_100 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_arg_8653⟩, h_loc_21733⟩, h_loc_19757⟩
    have h_loc_14536 : P ∈ w.GermExpressionBound := hω hP
    have h7 := ω.seven_le_mem P hP
    obtain ⟨E, hE⟩ := exists_residue_coordinates P hP
    have h_exists_44 : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun i m μ h =>
      ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (prime_lower_bound P hP)⟩
    have h_loc_14647 : ∀ v, dist (w.dist_le_of_rare_residue_error P (D.z v)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b
        (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
      fun v => h_arg_8653 v (Finset.mem_univ v) E hE
    have h_lt_1102 : dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (b ∘ Equiv.swap (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum)) E) ≤ e :=
      hxP E hE
    have h_loc_22855 : siegel_uniformization_1 fun o i => E i o := by convert hE.1
    have hpr := GaloisInvariants.galois_prime_family_estimate w P h_loc_14536 h7 hT (hn P hP) j scaled_pair_sum h_loc_11165 b hb h_loc_391 weight_le
      h_exists_44 hint hk weight_difference_bound E h_loc_22855 cN h_loc_21733 D.z h_loc_14647 x h_lt_1102
    have h_loc_11078 : ∀ a : ℤ, w.ι P h_loc_14536 (a : 𝓞 L) = (a : prime_field_alg_closure P) := fun a => map_intCast _ a
    have h_inj_110 : Function.Injective fun v => ((cN v : ℤ) : prime_field_alg_closure P) := by
      intro a a' h
      apply h_loc_21733
      apply (algebraMap (ZMod P) (prime_field_alg_closure P)).injective
      simpa [map_intCast] using h
    set eq_zero_of_pairing_vanishes_1 : Fin k → OnePoint (prime_field_alg_closure P) := fun v => (((cN v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) with h_loc_135
    have h_inj_159 : Function.Injective eq_zero_of_pairing_vanishes_1 := fun a a' h => h_inj_110 (OnePoint.coe_injective h)
    set z' : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, (((cN v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = s then w.dist_le_of_rare_residue_error P (D.z h.choose) else 0
      with h_loc_15669
    have h_loc_15615 : ∀ v, z' (eq_zero_of_pairing_vanishes_1 v) = w.dist_le_of_rare_residue_error P (D.z v) := by
      intro v
      have hex : ∃ v', (((cN v' : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = eq_zero_of_pairing_vanishes_1 v := ⟨v, rfl⟩
      simp only [h_loc_15669, dif_pos hex]
      rw [h_inj_159 hex.choose_spec]
    have hz' : ∀ v, z' (eq_zero_of_pairing_vanishes_1 v) = w.map_105 (w.pair_of_node_eq_some P h_loc_14536) (pairing_condition_of_abs_det_le (nd v)) := by
      intro v
      rw [h_loc_15615, h_loc_22856, w.residue_map_eq_of_prime h_loc_14536]
    have h_loc_3705 : Pairwise fun v v' => (w.pair_of_node_eq_some P h_loc_14536).1.ι (exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0) ≠ 0 := by
      intro v v' h_loc_23247
      show w.ι P h_loc_14536 (exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0) ≠ 0
      simp only [h_ne_zero_105]
      rw [incidence_minor_eq_sub, h_loc_11078]
      intro h
      apply h_loc_23247
      apply h_inj_110
      have h2 : ((cN v : ℤ) : prime_field_alg_closure P) - ((cN v' : ℤ) : prime_field_alg_closure P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h2
    have h_le_3344 : ∀ v, (w.pair_of_node_eq_some P h_loc_14536).1.ι (exists_factorial_unit_threshold_of_std v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 +
        exists_factorial_unit_threshold_of_std v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0 := by
      intro v
      show w.ι P h_loc_14536 (exists_factorial_unit_threshold_of_std v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + exists_factorial_unit_threshold_of_std v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0
      simp [h_ne_zero_105, weighted_incidence_operator]
    have h_loc_11334 : ∀ v, matrix_pair_value (w.pair_of_node_eq_some P h_loc_14536).1.ι (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (eq_zero_of_pairing_vanishes_1 v)) = 0 := by
      intro v
      have e0 : exists_factorial_unit_threshold_of_std v 0 0 = 1 := by simp [h_ne_zero_105, weighted_incidence_operator]
      have e1 : exists_factorial_unit_threshold_of_std v 0 1 = -((cN v : ℤ) : 𝓞 L) := by simp [h_ne_zero_105, weighted_incidence_operator]
      show w.ι P h_loc_14536 (exists_factorial_unit_threshold_of_std v 0 0) * ((cN v : ℤ) : prime_field_alg_closure P) + w.ι P h_loc_14536 (exists_factorial_unit_threshold_of_std v 0 1) * 1 = 0
      rw [e0, e1, map_one, map_neg, h_loc_11078]
      ring
    have h_loc_7282 : dist (w.map_105 (w.pair_of_node_eq_some P h_loc_14536) F) (projective_interpolant eq_zero_of_pairing_vanishes_1 z' GradedDomain OnePoint.infty) ^ 2 ≤
        4 * k * GradedDomain * eventually_common_zero_condition (w.pair_of_node_eq_some P h_loc_14536) :=
      h_arg_8948 (w.pair_of_node_eq_some P h_loc_14536) h_loc_3705 h_le_3344 eq_zero_of_pairing_vanishes_1 h_loc_11334 z' hz' OnePoint.infty
        (by show (weighted_atlas_transform.field_range_le_of_ratios_generate (OnePoint.infty : OnePoint (prime_field_alg_closure P))).1 * w.ι P h_loc_14536 0 =
          (weighted_atlas_transform.field_range_le_of_ratios_generate (OnePoint.infty : OnePoint (prime_field_alg_closure P))).2 * w.ι P h_loc_14536 1; simp [weighted_atlas_transform.field_range_le_of_ratios_generate])
    have hint' : ∀ s ∈ Finset.univ.image eq_zero_of_pairing_vanishes_1, weighted_atlas_transform.is_bounded_integral_filtration (z' s) GradedDomain := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [h_loc_15615]
      exact w.residue_error_mem_filtration h_loc_14536 ((D.int v).mono (h_le_6836 v))
    have hfz : projective_interpolant eq_zero_of_pairing_vanishes_1 z' GradedDomain OnePoint.infty = finite_point_modification (P : ℕ) (Finset.univ.image eq_zero_of_pairing_vanishes_1) z' OnePoint.infty := by
      unfold projective_interpolant
      rw [← modification_eq_interpolant (P : ℕ) _ z' _ hint']
    have exists_normalized_moment_derivative : dist (w.dist_le_of_rare_residue_error P F) (finite_point_modification (P : ℕ) (Finset.univ.image eq_zero_of_pairing_vanishes_1) z' OnePoint.infty) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * GradedDomain * eventually_common_zero_condition (w.pair_of_node_eq_some P h_loc_14536) ≤ 1 / 2 := by
        have h1 := mul_le_mul h_le_706 (h_loc_19757 h_loc_14536).le (h_arg_2681 (w.pair_of_node_eq_some P h_loc_14536)) h_lt_1189.le
        have e : Adj_101 * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * GradedDomain * eventually_common_zero_condition (w.pair_of_node_eq_some P h_loc_14536) = 4 * ((k : ℝ) * GradedDomain * eventually_common_zero_condition (w.pair_of_node_eq_some P h_loc_14536)) := by ring
        linarith only [h1, e, e2]
      have h_loc_21462 := le_one_of_sq_le_half_1 h_loc_7282 h4 dist_nonneg
      rw [w.residue_map_eq_of_prime h_loc_14536, ← hfz]
      exact h_loc_21462
    have h_loc_16236 : dist (w.dist_le_of_rare_residue_error P F) (w.dist_le_of_rare_residue_error P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * pair_indexed_matrix * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add exists_normalized_moment_derivative hpr)
    have h_le_5222 : paired_integrals_eq_diagonal ((w.A.res P).M.Sub Unit) = 1 := by simpa using paired_diagonal_sub_eq (ρ := Unit) (w.A.res P).mass
    have h_loc_1387 : ((k : ℝ≥0) • x).exists_maximal_ideal_of_valuation = (k : ℝ≥0) • x := by
      unfold Mri_100.exists_maximal_ideal_of_valuation
      rw [Mri_100.residue_weight_eq_succ, hx₀, mul_zero, neg_zero, Mri_100.scalar_action_zero]
    have hc1 : dist (w.dist_le_of_rare_residue_error P ((k : ℝ≥0) • x)) (w.dist_le_of_rare_residue_error P F).exists_maximal_ideal_of_valuation ≤ 1 + (k * e₁ + 2 * pair_indexed_matrix * T + k * e) := by
      rw [← h_loc_1387, w.residue_error_projection_eq]
      exact (Mri_100.dist_normalize_le_of_zero h_le_5222 _ _).trans (by rw [dist_comm]; exact h_loc_16236)
    have hxk : w.dist_le_of_rare_residue_error P x = κ • w.dist_le_of_rare_residue_error P ((k : ℝ≥0) • x) := by
      rw [w.residue_algebra_map_mul, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast matrix_comparison_of_local_data.ne'), one_smul]
    rw [w.residue_algebra_map_mul, w.residue_error_projection_eq, hxk, MetricCone.dist_smul_smul, h_loc_12557]
    have h_loc_15953 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ val_151
    calc (k : ℝ)⁻¹ * dist (w.dist_le_of_rare_residue_error P ((k : ℝ≥0) • x)) (w.dist_le_of_rare_residue_error P F).exists_maximal_ideal_of_valuation
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * pair_indexed_matrix * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * pair_indexed_matrix * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * pair_indexed_matrix * T / k + 1 := by linarith only [h_loc_15953]
  have h_le_2955 : 0 ≤ h_arg_7965 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) residue_injective_outside_exception
  have h_integrable_29 : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
  have h_le_8451 : (k : ℝ) * ε + ε ≤ 1 / 2 := by linarith only [hε, h_le_2955, h_integrable_29]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_le_8451, hε0, h_loc_23798]
    obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists (ω := ω) (outside_exceptional_primes ⟨0, matrix_comparison_of_local_data⟩) hlt
    obtain ⟨E, hE⟩ := exists_residue_coordinates P hP
    exact dist_nonneg.trans (hQ E hE)
  have hSK : Adj_101 * K = 1 / 8 := by rw [hK]; field_simp
  have h_loc_5487 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_le_3520 : (Fintype.card w.D : ℝ) * (B + 4 * Adj_101 ^ 4 + w.extension_set_of_finset * Adj_101 * (2 * Adj_101 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 :=
    adjoint_scale_estimate hK h_le_1862 h_loc_20888.down h_le_5340 coefficient_linear_map_3 val_151 hlo_118 adj_101 hS1 root_relations h_loc_5487 h_loc_3902 h_lt_1189
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : h_arg_7965 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 4 * Adj_101 ^ 4 + w.extension_set_of_finset * Adj_101 * (2 * Adj_101 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_le_3520, hε, h_integrable_29]
  have h_loc_8553 := w.weighted_fiber_comparison (S := Adj_101) (K := K) (δ := 1 / 4) hxA h_loc_16798 (by norm_num)
    (by linarith only [h_loc_3341, hlo_118]) (by linarith only [h_loc_3341, h_loc_5714, hlo_118]) h_loc_13761 ω hω h_loc_10644 hε'
  have h_le_7972 : Real.sqrt (8 * Adj_101 * K) = 1 := by
    have e : 8 * Adj_101 * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [h_le_7972] at h_loc_8553
  rw [dist_comm]
  linarith only [h_loc_8553, he₁, he0]

end com_125.Field.Quantitative_1
