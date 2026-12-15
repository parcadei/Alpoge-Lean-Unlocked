module
public import P.PeriodUniformization_M74610
public import P.ExistsAlgClosedValuationExtension_M10891
import P.PrimePowerScaleEstimate_M97506
import P.GaloisCoordinateUpdateApply_M41732
public import P.ExistsWeightApproximation_M98102
import P.LargeDegreePowerBounds_M58106
import P.WeightedFiberComparison_M05796
import P.ExistsDerivationOverAlgebraicExtension_M42796
import P.PrimePowerSumEqSumComponents_M87564
import P.ExistsMaximalIdealOfValuation_M25131
import P.ExistsMaximalIdealOfValuation_M27479
import P.HouseGaloisSmul_M34954
import P.FinitePointModificationCongr_M12300
import P.ExistsRelationWithNonzeroConstant_M30952
import P.DistNormalizeLeOfZero_M88122
import P.EventuallyAndOfFieldExtensions_M51302
import P.WeightedValueEqProjection_M05780
import P.DistNormalizedEqAbsShift_M03228

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem galois_option_left_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix h_le_7469 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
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
    (u : 𝓞 L) (hu : ∀ v, scaled_pair_sum • u ≠ ((cN v : ℤ) : 𝓞 L)) (h_loc_5751 : Real.log (1 + NumberField.house (u : L)) ≤ T)
    (residue_injective_outside_exception : ω.hol_101 ε fun P => Function.Injective (fun v => (cN v : ZMod P)) ∧
      ∀ v, w.pow_100 P 1 (scaled_pair_sum • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)))
    (D : weighted_atlas_transform.Data_1 w.W.M k) (hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.type_a_weight_parity_condition (D.z v)) (hD : ∀ v, w.height_1 (D.z v) ≤ B)
    (outside_exceptional_primes : ∀ v, ω.hol_101 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n τ E V → dist (w.dist_le_of_rare_residue_error P (D.z v)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b
        (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : characteristic_locus → 𝓞 L} {τ₀ τ' h_arg_7965 : ℝ} (h_ne_zero_1096 : Loc V₀)
    (h_arg_528 : thi_100 (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.W.M.F} (hx₀ : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hxA : w.WeightedFiberEstimate x R B e)
    (hx : ω.hol_101 h_arg_7965 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_approximation_1 P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) →
      dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E') ≤ e)
    (hε : h_arg_7965 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (h_loc_6168 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 (((scaled_pair_sum • u : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation) x ≤ 3 * (e₁ + e) + 2 * pair_indexed_matrix * T / k + 10 := by
  classical
  have matrix_comparison_of_local_data : 0 < k := by omega
  have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast matrix_comparison_of_local_data
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.lie_word_height_nonneg (hfin ⟨0, matrix_comparison_of_local_data⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have hlo_118 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, matrix_comparison_of_local_data⟩)
  have adj_101 : 0 ≤ T := by linarith only [hT]
  set a : 𝓞 L := scaled_pair_sum • u with ha
  set exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => weighted_incidence_operator ((cN v : ℤ) : 𝓞 L) with h_ne_zero_105
  have h_loc_576 : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 = 1 ∧ exists_factorial_unit_threshold_of_std v 0 1 = -((cN v : ℤ) : 𝓞 L) ∧ exists_factorial_unit_threshold_of_std v 1 0 = 0 ∧ exists_factorial_unit_threshold_of_std v 1 1 = 1 :=
    fun v => ArithmeticCharacteristicLocus.matrix_one_diag (cN v)
  set GradedDomain : ℕ := Finset.univ.sup D.R with h_loc_5131
  have h_le_6836 : ∀ v, D.R v ≤ GradedDomain := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => ((((cN v : ℤ) : 𝓞 L) : L) : OnePoint L) with hnd
  have h_mem_1318 : Function.Injective fun v => (((cN v : ℤ) : 𝓞 L) : L) := by
    intro v v' h
    apply hc
    have h' : ((cN v : ℤ) : L) = ((cN v' : ℤ) : L) := by simpa using h
    exact_mod_cast h'
  have h_inj_82 : Function.Injective nd := fun v v' h => h_mem_1318 (OnePoint.coe_injective h)
  set pairing_condition_of_abs_det_le : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_arg_12727
  have h_loc_22856 : ∀ v, pairing_condition_of_abs_det_le (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_arg_12727, dif_pos hex]
    rw [h_inj_82 hex.choose_spec]
  have h_loc_15704 : D.exi_107.exi_113 (((a : 𝓞 L) : L), 1) = projective_interpolant nd pairing_condition_of_abs_det_le GradedDomain (((a : 𝓞 L) : L) : OnePoint L) := by
    unfold projective_interpolant
    rw [interpolation_data_estimate D (Finset.univ.image nd) pairing_condition_of_abs_det_le GradedDomain nd (by simp) (fun v => by
      simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg, toF, weighted_incidence_operator, hnd, weighted_atlas_transform.field_range_le_of_ratios_generate]) (fun v => (h_loc_22856 v).symm) h_le_6836]
    rfl
  have dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1 := by
    intro v
    rw [Matrix.det_fin_two, (h_loc_576 v).1, (h_loc_576 v).2.1, (h_loc_576 v).2.2.1, (h_loc_576 v).2.2.2]
    ring
  have hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0 := by
    intro v v' h_loc_23247 h
    rw [(h_loc_576 v).1, (h_loc_576 v').2.1, (h_loc_576 v).2.1, (h_loc_576 v').1] at h
    apply h_loc_23247
    apply h_mem_1318
    have h2 : ((cN v : ℤ) : 𝓞 L) = ((cN v' : ℤ) : 𝓞 L) := by linear_combination h
    simp only [h2]
  set Hc : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with h_loc_1738
  set HomogeneousPowerLift : ℕ := ⌈NumberField.house ((a : 𝓞 L) : L)⌉₊ + 1 with h_loc_19585
  set Hn : ℕ := Hc * HomogeneousPowerLift with h_arg_6317
  have h_loc_11594 : 1 ≤ Hc := by omega
  have h_loc_12835 : 1 ≤ HomogeneousPowerLift := by omega
  have h_loc_5617 : 1 ≤ Hn := one_le_mul h_loc_11594 h_loc_12835
  have h_loc_4757 : (Hc : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_right Hc h_loc_12835
  have h_loc_17625 : (HomogeneousPowerLift : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_left HomogeneousPowerLift h_loc_11594
  have hH : ∀ v i l, NumberField.house ((exists_factorial_unit_threshold_of_std v i l : 𝓞 L) : L) ≤ Hn := by
    intro v i l
    obtain ⟨x, hx, hxc⟩ := ArithmeticCharacteristicLocus.exists_incidence_integer (L := L) (cN v) i l
    change NumberField.house ((weighted_incidence_operator ((cN v : ℤ) : 𝓞 L) i l : 𝓞 L) : L) ≤ Hn
    rw [hx, ArithmeticCharacteristicLocus.house_int_cast_2]
    have h1 : x.natAbs ≤ Hc := hxc.trans (by
      rw [h_loc_1738]
      exact Nat.add_le_add_right (Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)) 1)
    exact le_trans (by exact_mod_cast h1) h_loc_4757
  have h_loc_3137 : 0 ≤ NumberField.house ((a : 𝓞 L) : L) := NumberField.house_nonneg _
  have hp₁ : NumberField.house ((a : 𝓞 L) : L) ≤ Hn := by
    refine le_trans ?_ h_loc_17625
    rw [h_loc_19585]
    push_cast
    linarith [Nat.le_ceil (NumberField.house ((a : 𝓞 L) : L))]
  have hp₂ : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast h_loc_5617
  have hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * a + exists_factorial_unit_threshold_of_std v 0 1 * 1 ≠ 0 := by
    intro v h
    rw [(h_loc_576 v).1, (h_loc_576 v).2.1] at h
    exact hu v (by linear_combination h)
  have h_loc_8874 : ∀ v, matrix_pair_value (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := by
    intro v
    simp [matrix_pair_value, (h_loc_576 v).1, (h_loc_576 v).2.1, hnd, weighted_atlas_transform.field_range_le_of_ratios_generate]
  have h_loc_11918 : ∀ v, w.type_a_weight_parity_condition (pairing_condition_of_abs_det_le (nd v)) := fun v => by rw [h_loc_22856]; exact hfin v
  have h_loc_6706 : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (pairing_condition_of_abs_det_le (nd v)) GradedDomain := fun v => by rw [h_loc_22856]; exact (D.int v).mono (h_le_6836 v)
  obtain ⟨hFf, h_le_5518, h_monic_9, eventually_common_zero_condition, h_arg_2681, h_arg_5012, h_arg_8948⟩ := uniform_box_estimate w exists_factorial_unit_threshold_of_std dif_105 hap h_loc_5617 hH (p := (a, 1))
    isCoprime_one_right hp₁ hp₂ hoff nd h_loc_8874 pairing_condition_of_abs_det_le h_loc_11918 h_loc_6706 (((a : 𝓞 L) : L) : OnePoint L) (by simp [weighted_atlas_transform.field_range_le_of_ratios_generate])
  have h_finite_24 := distinct_rows_estimate w exists_factorial_unit_threshold_of_std dif_105 hap h_loc_5617 hH a (fun v => by simpa using hoff v) nd h_loc_8874 pairing_condition_of_abs_det_le h_loc_11918
    h_loc_6706 (((a : 𝓞 L) : L) : OnePoint L) (by simp [weighted_atlas_transform.field_range_le_of_ratios_generate])
  set F := projective_interpolant nd pairing_condition_of_abs_det_le GradedDomain (((a : 𝓞 L) : L) : OnePoint L) with h_loc_13165
  rw [h_loc_15704]
  have h_loc_5714 : (GradedDomain : ℝ) ≤ R := by
    obtain ⟨v, -, wed_100⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, matrix_comparison_of_local_data⟩, Finset.mem_univ _⟩ D.R
    have e : (GradedDomain : ℝ) = D.R v := by rw [h_loc_5131, wed_100]
    rw [e]
    exact hR v
  have h_le_5826 : Real.log Hc ≤ T := ArithmeticCharacteristicLocus.log_sup_nat_abs_le matrix_comparison_of_local_data cN exh_100
  have h_le_3400 : NumberField.house ((a : 𝓞 L) : L) = NumberField.house (u : L) := GaloisDistributions.house_galois_smul scaled_pair_sum u
  have h_le_1340 : Real.log HomogeneousPowerLift ≤ T + 1 := ArithmeticCharacteristicLocus.log_ceil_pow_le h_loc_3137 (by rw [h_le_3400]; exact h_loc_5751)
  have h_le_4751 : (0 : ℝ) < Hc := by exact_mod_cast h_loc_11594
  have h_loc_3019 : (0 : ℝ) < HomogeneousPowerLift := by exact_mod_cast h_loc_12835
  have h_le_7429 : Real.log Hn ≤ 2 * T + 1 := by
    have e : (Hn : ℝ) = Hc * HomogeneousPowerLift := by rw [h_arg_6317]; push_cast; ring
    rw [e, Real.log_mul h_le_4751.ne' h_loc_3019.ne']
    linarith only [h_le_5826, h_le_1340]
  have h_loc_216 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_loc_5617
  have h_lt_1015 : (0 : ℝ) < Hn := by linarith only [h_loc_216]
  obtain ⟨Adj_101, h_mem_2392⟩ : ∃ Adj_101 : ℝ, Adj_101 = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  have h_loc_20888 : Adj_101 ^ 10 ≤ ω.Λ := by rw [h_mem_2392]; exact hΛ
  have h_loc_6847 : (GradedDomain : ℝ) = 0 ∨ 1 ≤ (GradedDomain : ℝ) := by
    rcases Nat.eq_zero_or_pos GradedDomain with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have h_loc_20420 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
  have h_loc_5487 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  obtain ⟨h_le_1862, h_arg_10566, h_arg_11236, h_le_4526, h_le_5340, hRS, h_loc_3902, hL, h_le_4169, hL2, h_le_6729⟩ :=
    ArithmeticCharacteristicLocus.large_degree_power_bounds (by exact_mod_cast hk) h_loc_6847 h_loc_5714 hB0 hT extension_size_le h_loc_5487 h_loc_20420 hcard h_loc_216 h_le_7429 h_loc_3137 hp₁ h_mem_2392
  have h_lt_1189 : 0 < Adj_101 := by linarith only [h_le_1862]
  have h_loc_22266 : ∑ v, w.height_1 (pairing_condition_of_abs_det_le (nd v)) ≤ k * B := by
    calc ∑ v, w.height_1 (pairing_condition_of_abs_det_le (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_loc_22856]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_loc_9034 : (0 : ℝ) ≤ GradedDomain := Nat.cast_nonneg _
  have h_loc_7656 : (0 : ℝ) ≤ k * GradedDomain := mul_nonneg h_loc_23798.le h_loc_9034
  have integral_polynomial_data_1 : Adj_101 ≤ Adj_101 ^ 4 := le_self_pow₀ (by linarith only [h_le_1862]) (by norm_num)
  have hDF : w.height_1 F ≤ 2 * Adj_101 ^ 4 := by
    have h := ArithmeticCharacteristicLocus.mul_sq_mul_le_fourth_pow h_le_5340 h_loc_7656 h_arg_10566 h_le_6729 hL2
    linarith only [h_finite_24, h_loc_22266, h, h_arg_11236, integral_polynomial_data_1]
  have hm : paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := ArithmeticMeasure_6.pairing_singleton_eq_integral _
  have h_loc_4914 : |F.mul_volume_ball_le_lintegral_of_circle_average| ≤ k * GradedDomain := (h_le_5518.exists_uniform_weight_power_bound hm).2
  have h_le_5018 : 0 ≤ w.height_1 F := w.lie_word_height_nonneg hFf
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_loc_12557 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_le_1469 : (κ : ℝ) ≤ 1 := by rw [h_loc_12557]; exact inv_le_one_of_one_le₀ val_151
  have h_loc_5162 : w.IsRat (κ • F.exists_maximal_ideal_of_valuation) (2 * GradedDomain) (2 * Adj_101 ^ 4) := by
    refine ((Ext.IsRat.exists_maximal_ideal_of_valuation hFf h_le_5518).smul κ).mono ?_ ?_
    · rw [h_loc_12557, inv_mul_le_iff₀ h_loc_23798]
      linarith only [h_loc_4914]
    · have := mul_le_mul_of_nonneg_right h_le_1469 h_le_5018
      linarith only [this, hDF]
  have h_loc_16798 : w.WeightedFiberEstimate (κ • F.exists_maximal_ideal_of_valuation) (2 * GradedDomain) (2 * Adj_101 ^ 4) 0 := ⟨_, h_loc_5162, (dist_self _).le⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (8 * Adj_101) := ⟨_, rfl⟩
  have h_loc_13761 : 0 < K := by rw [hK]; positivity
  have hSK : Adj_101 * K = 1 / 8 := by rw [hK]; field_simp
  obtain ⟨block_fractional_action, h_loc_7283⟩ : ∃ block_fractional_action : ℝ, block_fractional_action = 2 * Adj_101 * (Adj_101 + Adj_101 ^ 4) := ⟨_, rfl⟩
  have h_loc_17509 : ∀ T' : Finset (PadicComplexValuation L), ∑ q ∈ T', eventually_common_zero_condition q * w.log_place_weight q ≤ block_fractional_action := by
    intro T'
    refine (h_arg_5012 T').trans ?_
    have h1 := ArithmeticCharacteristicLocus.mul_sq_mul_le_fourth_pow h_le_5340 h_loc_7656 h_arg_10566 h_le_4169 hL
    have h2 : ∑ v, w.height_1 (pairing_condition_of_abs_det_le (nd v)) + w.extension_set_of_finset * ((k : ℝ) * GradedDomain) ^ 2 * Real.log (2 * Hn * k * GradedDomain) ≤
        Adj_101 + Adj_101 ^ 4 := by linarith only [h1, h_loc_22266, h_arg_11236]
    have h3 : 2 * (k : ℝ) * GradedDomain ≤ 2 * Adj_101 := by linarith only [h_arg_10566]
    rw [h_loc_7283]
    calc 2 * (k : ℝ) * GradedDomain * (∑ v, w.height_1 (pairing_condition_of_abs_det_le (nd v)) + w.extension_set_of_finset * ((k : ℝ) * GradedDomain) ^ 2 * Real.log (2 * Hn * k * GradedDomain))
        ≤ 2 * (k : ℝ) * GradedDomain * (Adj_101 + Adj_101 ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * Adj_101 * (Adj_101 + Adj_101 ^ 4) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h_le_1860 : ∀ i : ℕ, i ≤ 6 → Adj_101 ^ i ≤ Adj_101 ^ 6 := fun i hi => pow_le_pow_right₀ (by linarith only [h_le_1862]) hi
  have h_loc_18299 := w.exceptional_prime_card_bound hω eventually_common_zero_condition h_arg_2681 h_loc_17509 h_loc_13761
  have uniform_intermediate_valuation_condition_1 : ω.hol_101 (1 / 8) fun P => ∀ hP : P ∈ w.GermExpressionBound, eventually_common_zero_condition (w.pair_of_node_eq_some P hP) < K := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := ω) h_loc_18299 ?_ (fun P _ h => h)
    rw [hK]
    refine ArithmeticCharacteristicLocus.subgradient_estimate_of_antitone h_le_1862 h_loc_20888 ?_
    have h1 : (Fintype.card w.D : ℝ) * block_fractional_action ≤ Adj_101 * block_fractional_action := mul_le_mul_of_nonneg_right h_loc_3902 (by rw [h_loc_7283]; positivity)
    have e : Adj_101 * (2 * Adj_101 * (Adj_101 + Adj_101 ^ 4)) = 2 * Adj_101 ^ 3 + 2 * Adj_101 ^ 6 := by ring
    rw [h_loc_7283] at h1 ⊢
    linarith only [h1, e, h_le_1860 3 (by norm_num), pow_nonneg h_lt_1189.le 6]
  have h_loc_9061 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_approximation_1 P n τ E V →
      dist (w.dist_le_of_rare_residue_error P (D.z v)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum)
        (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => outside_exceptional_primes v)
  have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := ω) hx h_loc_9061) residue_injective_outside_exception) uniform_intermediate_valuation_condition_1
  have h_mem_1581 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hg : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      first
        | exact IsGalois.card_aut_eq_finrank ℚ L
        | (rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L)
    rw [Fintype.card_prod, hg, ← w.card_eq_finrank_1]
    push_cast
    linarith only [hcard]
  have h_loc_10644 : ω.hol_101 (h_arg_7965 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P (κ • F.exists_maximal_ideal_of_valuation)) ≤ e₁ + e + 2 * pair_indexed_matrix * T / k + 1 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := ω) szp_100 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_arg_8653⟩, h_loc_21733⟩, h_loc_19757⟩
    have h_loc_14536 : P ∈ w.GermExpressionBound := hω hP
    have h7 := ω.seven_le_mem P hP
    obtain ⟨E, hE⟩ := exists_residue_coordinates P hP
    obtain ⟨E', h_arg_10497, h_arg_5971⟩ := ArithmeticCharacteristicLocus.prime_galois_coordinate_update w P h_loc_14536 h7 j scaled_pair_sum b hb heq V E hE u h_arg_528 hτ' hτ
    obtain ⟨s, hsn, hsK⟩ := ArithmeticCharacteristicLocus.exists_bounded_integer_lift w h_loc_14536 n a
    have h_inj_110 : Function.Injective fun v => ((cN v : ℤ) : prime_field_alg_closure P) := by
      intro v v' h
      apply h_loc_21733.1
      apply (algebraMap (ZMod P) (prime_field_alg_closure P)).injective
      simpa [map_intCast] using h
    set eq_zero_of_pairing_vanishes_1 : Fin k → OnePoint (prime_field_alg_closure P) := fun v => (((cN v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) with h_loc_135
    have h_inj_159 : Function.Injective eq_zero_of_pairing_vanishes_1 := fun v v' h => h_inj_110 (OnePoint.coe_injective h)
    set z' : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F :=
      fun t => if h : ∃ v, eq_zero_of_pairing_vanishes_1 v = t then w.dist_le_of_rare_residue_error P (D.z h.choose) else 0 with h_loc_15669
    have h_loc_12379 : ∀ v, z' (eq_zero_of_pairing_vanishes_1 v) = w.dist_le_of_rare_residue_error P (D.z v) := by
      intro v
      have hex : ∃ v', eq_zero_of_pairing_vanishes_1 v' = eq_zero_of_pairing_vanishes_1 v := ⟨v, rfl⟩
      simp only [h_loc_15669, dif_pos hex]
      rw [h_inj_159 hex.choose_spec]
    have hz' : ∀ v, z' (eq_zero_of_pairing_vanishes_1 v) = w.map_105 (w.pair_of_node_eq_some P h_loc_14536) (pairing_condition_of_abs_det_le (nd v)) := by
      intro v
      rw [h_loc_12379, h_loc_22856, w.residue_map_eq_of_prime h_loc_14536]
    have h_loc_3705 : Pairwise fun v v' => (w.pair_of_node_eq_some P h_loc_14536).1.ι (exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0) ≠ 0 := by
      intro v v' h_loc_23247 h
      have e : exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 = ((cN v - cN v' : ℤ) : 𝓞 L) := by
        rw [(h_loc_576 v).1, (h_loc_576 v').2.1, (h_loc_576 v).2.1, (h_loc_576 v').1]
        push_cast
        ring
      rw [e, map_intCast] at h
      apply h_loc_23247
      apply h_inj_110
      have h' : ((cN v : ℤ) : prime_field_alg_closure P) - ((cN v' : ℤ) : prime_field_alg_closure P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h'
    have h_le_3344 : ∀ v, (w.pair_of_node_eq_some P h_loc_14536).1.ι (exists_factorial_unit_threshold_of_std v 0 0 * (a, (1 : 𝓞 L)).1 + exists_factorial_unit_threshold_of_std v 0 1 * (a, (1 : 𝓞 L)).2) ≠ 0 := by
      intro v h
      have e : exists_factorial_unit_threshold_of_std v 0 0 * (a, (1 : 𝓞 L)).1 + exists_factorial_unit_threshold_of_std v 0 1 * (a, (1 : 𝓞 L)).2 = a - ((cN v : ℤ) : 𝓞 L) := by
        rw [(h_loc_576 v).1, (h_loc_576 v).2.1]
        ring
      rw [e] at h
      have h0 : w.pow_100 P 1 (a - ((cN v : ℤ) : 𝓞 L)) = 0 := (w.iota_eq_zero_iff_power_basis_different_bound h_loc_14536 _).1 h
      rw [map_sub, w.residue_map_int_cast h_loc_14536] at h0
      exact h_loc_21733.2 v (sub_eq_zero.1 h0)
    have h_loc_11334 : ∀ v, matrix_pair_value (w.pair_of_node_eq_some P h_loc_14536).1.ι (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (eq_zero_of_pairing_vanishes_1 v)) = 0 := by
      intro v
      exact ArithmeticCharacteristicLocus.incidence_at_point_eq_zero _ (cN v)
    have hs' : (weighted_atlas_transform.field_range_le_of_ratios_generate ((((s : ℤ) : prime_field_alg_closure P)) : OnePoint (prime_field_alg_closure P))).1 * w.ι P h_loc_14536 (a, (1 : 𝓞 L)).2 =
        (weighted_atlas_transform.field_range_le_of_ratios_generate ((((s : ℤ) : prime_field_alg_closure P)) : OnePoint (prime_field_alg_closure P))).2 * w.ι P h_loc_14536 (a, (1 : 𝓞 L)).1 := by
      change ((s : ℤ) : prime_field_alg_closure P) * w.ι P h_loc_14536 1 = 1 * w.ι P h_loc_14536 a
      rw [map_one, mul_one, one_mul]
      exact hsK
    have h_loc_9143 := h_arg_8948 (w.pair_of_node_eq_some P h_loc_14536) h_loc_3705 h_le_3344 eq_zero_of_pairing_vanishes_1 h_loc_11334 z' hz' _ hs'
    have hint' : ∀ t ∈ Finset.univ.image eq_zero_of_pairing_vanishes_1, weighted_atlas_transform.is_bounded_integral_filtration (z' t) GradedDomain := by
      intro t ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
      rw [h_loc_12379]
      exact w.residue_error_mem_filtration h_loc_14536 ((D.int v).mono (h_le_6836 v))
    have hfz : projective_interpolant eq_zero_of_pairing_vanishes_1 z' GradedDomain ((((s : ℤ) : prime_field_alg_closure P)) : OnePoint (prime_field_alg_closure P)) =
        int_109 (P : ℕ) cN (fun v => w.dist_le_of_rare_residue_error P (D.z v)) s := by
      unfold projective_interpolant
      rw [← modification_eq_interpolant (P : ℕ) _ z' _ hint']
      unfold int_109
      rfl
    have h_le_7116 : dist (w.dist_le_of_rare_residue_error P F) (int_109 (P : ℕ) cN (fun v => w.dist_le_of_rare_residue_error P (D.z v)) s) ^ 2 ≤
        4 * k * GradedDomain * eventually_common_zero_condition (w.pair_of_node_eq_some P h_loc_14536) := by
      rw [w.residue_map_eq_of_prime h_loc_14536, ← hfz]
      exact h_loc_9143
    have hxs : dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum)
        ((s : ℤ) : ZMod ((P : ℕ) ^ n)))) ≤ e := by
      rw [hsn, ← h_arg_5971]
      exact hxP E' h_arg_10497
    have hpr := prime_power_scale_estimate_1 w P h_loc_14536 h7 hT (hn P hP) j scaled_pair_sum h_mem_1581 b hb h_loc_391 weight_le
      (fun i m μ h => ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (prime_lower_bound P hP)⟩) hint hk weight_difference_bound
      E (by convert hE.1) cN h_loc_21733.1 (fun v => D.z v) (fun v => h_arg_8653 v (Finset.mem_univ v) E hE) s x hxs
    have exists_normalized_moment_derivative : dist (w.dist_le_of_rare_residue_error P F) (int_109 (P : ℕ) cN (fun v => w.dist_le_of_rare_residue_error P (D.z v)) s) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * GradedDomain * eventually_common_zero_condition (w.pair_of_node_eq_some P h_loc_14536) ≤ 1 / 2 := by
        have h1 := mul_le_mul h_arg_10566 (h_loc_19757 h_loc_14536).le (h_arg_2681 _) h_lt_1189.le
        have e2 : 4 * (k : ℝ) * GradedDomain * eventually_common_zero_condition (w.pair_of_node_eq_some P h_loc_14536) = 4 * ((k : ℝ) * GradedDomain * eventually_common_zero_condition (w.pair_of_node_eq_some P h_loc_14536)) := by ring
        linarith only [h1, hSK, e2]
      exact ArithmeticCharacteristicLocus.le_one_of_sq_le_half h_le_7116 h4 dist_nonneg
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
  have h_le_8451 : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, h_le_2955, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_le_8451, hε0, h_loc_23798]
    obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists (ω := ω) (outside_exceptional_primes ⟨0, matrix_comparison_of_local_data⟩) hlt
    obtain ⟨E, hE⟩ := exists_residue_coordinates P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_le_3520 : (Fintype.card w.D : ℝ) * (B + 2 * Adj_101 ^ 4 + w.extension_set_of_finset * Adj_101 * (2 * Adj_101 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    rw [hK]
    refine ArithmeticCharacteristicLocus.subgradient_estimate_of_antitone h_le_1862 h_loc_20888 ?_
    have e : w.extension_set_of_finset * Adj_101 * (2 * Adj_101 / (1 / 4)) = w.extension_set_of_finset * (8 * Adj_101 ^ 2) := by field_simp; ring
    have h_loc_9582 : w.extension_set_of_finset * (8 * Adj_101 ^ 2) ≤ Adj_101 * (8 * Adj_101 ^ 2) := mul_le_mul_of_nonneg_right h_le_5340 (by positivity)
    have combine_arithmetic_bounds : B + 2 * Adj_101 ^ 4 + w.extension_set_of_finset * Adj_101 * (2 * Adj_101 / (1 / 4)) ≤ 11 * Adj_101 ^ 4 := by
      have spe_100 : Adj_101 * (8 * Adj_101 ^ 2) = 8 * Adj_101 ^ 3 := by ring
      have neg_three_quarters_lt_im : Adj_101 ^ 3 ≤ Adj_101 ^ 4 := pow_le_pow_right₀ (by linarith only [h_le_1862]) (by norm_num)
      linarith only [e, h_loc_9582, spe_100, neg_three_quarters_lt_im, h_le_4526, integral_polynomial_data_1]
    have h1 := mul_le_mul_of_nonneg_left combine_arithmetic_bounds h_loc_5487
    have h2 : (Fintype.card w.D : ℝ) * (11 * Adj_101 ^ 4) ≤ Adj_101 * (11 * Adj_101 ^ 4) :=
      mul_le_mul_of_nonneg_right h_loc_3902 (by positivity)
    have integral_polynomial_hypothesis_of_aux_conditions : Adj_101 * (11 * Adj_101 ^ 4) = 11 * Adj_101 ^ 5 := by ring
    linarith only [h1, h2, integral_polynomial_hypothesis_of_aux_conditions, h_le_1860 5 (by norm_num), pow_nonneg h_lt_1189.le 6]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : h_arg_7965 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 2 * Adj_101 ^ 4 + w.extension_set_of_finset * Adj_101 * (2 * Adj_101 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_le_3520, h_le_8451, hε]
  have hfin := w.weighted_fiber_comparison (S := Adj_101) (K := K) (δ := 1 / 4) hxA h_loc_16798 (by norm_num)
    (by linarith only [hRS, hlo_118]) (by linarith only [hRS, h_loc_5714]) h_loc_13761 ω hω h_loc_10644 hε'
  have h_le_7972 : Real.sqrt (8 * Adj_101 * K) = 1 := by
    have e : 8 * Adj_101 * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [h_le_7972] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end com_125.Field.Quantitative_1
