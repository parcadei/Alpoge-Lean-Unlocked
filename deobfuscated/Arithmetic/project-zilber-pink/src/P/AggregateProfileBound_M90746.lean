module
public import P.ProjectiveScalarExtension_M37276
public import P.PolynomialPairIndexOneX_M45975
public import P.SumProdLeCardMul_M05955
public import P.PosOfMemParameterSet_M95172

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform PrimeLevelMeasure

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

def combined_scale_bound (k : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => if a m μ = c m μ then 0 else μ.toNNReal / k

private theorem symbol_coefficient_bound {a₀ c₀ : ℕ → ℝ → ℝ≥0} (hk : 3 ≤ N.card) (m : ℕ) {μ : ℝ} (h0 : 0 < μ)
    (hcle : c₀ m μ ≤ a₀ m μ)
    (hd : a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    c₀ m μ + combined_scale_bound N.card a₀ c₀ m μ + combined_scale_bound N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (combined_scale_bound N.card a₀ c₀ m μ : ℝ) ≤ μ := by
  have matrix_comparison_of_local_data : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have val_151 : (1 : ℝ) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  unfold combined_scale_bound
  split_ifs with he
  · simp only [add_zero, NNReal.coe_zero]; exact ⟨hcle, h0.le⟩
  · obtain ⟨exists_normalized_moment_derivative, -⟩ := hd.resolve_left he
    have h_loc_20222 : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ h0.le]
      have : μ / N.card + μ / N.card = 2 * μ / N.card := by ring
      linarith
    · rw [h_loc_20222]; exact div_le_self h0.le val_151

theorem nonnegative_bound_combine (hW : pri_102) (ha : ∀ v, nonnegative_function_family_bound n (a v)) (hc : ∀ v, nonnegative_function_family_bound n (c v))
    (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : nonnegative_function_family_bound n (combine_point_weights N a c) := by
  have h_loc_18809 : MeasurableSet (ima_100 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose Dua_101 h_le_6021 using fun v => (ha v).2.1
  choose Int_101 hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * Dua_101 v + Int_101 v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).add
      (measurable_projective_family_weight ha hc m)).div_const 2) h_loc_18809
  · by_cases hμ : μ ∈ ima_100 p
    · simp only [combine_point_weights, com_125.mat_100, Set.indicator_of_mem hμ]
      have hg := projective_family_weight_le_sum (N := N) (a - c) m (pos_of_mem_parameter_set hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ Dua_101 v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (h_le_6021 v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have det_eq_weight_two_minor : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ Dua_101 v + Int_101 v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (h_le_6021 v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have h_le_7763 := Finset.sum_le_sum det_eq_weight_two_minor
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ Dua_101 v := fun v _ => NNReal.coe_nonneg _
      have h_le_1065 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      have spe_100 : ∑ v ∈ N, (2 * (Dua_101 v : ℝ) + Int_101 v) = 2 * ∑ v ∈ N, (Dua_101 v : ℝ) + ∑ v ∈ N, (Int_101 v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have finite_prime_condition_of_max_valuation_diff : ∑ v ∈ N, ((Dua_101 v : ℝ) + Int_101 v) = ∑ v ∈ N, (Dua_101 v : ℝ) + ∑ v ∈ N, (Int_101 v : ℝ) :=
        Finset.sum_add_distrib
      have h_le_6222 := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (Int_101 v)
      linarith
    · simp [combine_point_weights, com_125.mat_100, hμ]
  · by_cases hμ : μ ∈ ima_100 p
    · simp only [combine_point_weights, com_125.mat_100, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have h_loc_14014 := projective_weight_variation_le (N := N) ha hc m μ
      have h1 := le_abs_self ((projective_family_weight N (a - c) (m + 1) μ : ℝ) - projective_family_weight N (a - c) m μ)
      have h2 := neg_abs_le ((projective_family_weight N (a - c) (m + 1) μ : ℝ) - projective_family_weight N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    · simp [combine_point_weights, com_125.mat_100, hμ]
  · funext μ
    by_cases hμ : μ ∈ ima_100 p
    · obtain ⟨hg, hz⟩ := projective_weight_and_profiles_vanish (N := N) ha hc hm hμ
      simp [combine_point_weights, com_125.mat_100, hμ, hg, hz]
    · simp [combine_point_weights, com_125.mat_100, hμ]

theorem aggregate_profile_bound (hW : pri_102) (ha : ∀ v, nonnegative_function_family_bound n (a v)) (hc : ∀ v, nonnegative_function_family_bound n (c v))
    (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : nonnegative_function_family_bound n (aggregate_projective_profiles N a c) := by
  have h_loc_18809 : MeasurableSet (ima_100 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose Dua_101 h_le_6021 using fun v => (ha v).2.1
  choose Int_101 hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * Dua_101 v + Int_101 v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).sub
      (measurable_projective_family_weight ha hc m)).div_const 2) h_loc_18809
  · by_cases hμ : μ ∈ ima_100 p
    · simp only [aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_mem hμ]
      have hg := projective_family_weight_le_sum (N := N) (a - c) m (pos_of_mem_parameter_set hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ Dua_101 v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (h_le_6021 v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have det_eq_weight_two_minor : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ Dua_101 v + Int_101 v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (h_le_6021 v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have h_le_7763 := Finset.sum_le_sum det_eq_weight_two_minor
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ Dua_101 v := fun v _ => NNReal.coe_nonneg _
      have h_le_1065 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [NNReal.coe_sub_def]
      push_cast
      have spe_100 : ∑ v ∈ N, (2 * (Dua_101 v : ℝ) + Int_101 v) = 2 * ∑ v ∈ N, (Dua_101 v : ℝ) + ∑ v ∈ N, (Int_101 v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have finite_prime_condition_of_max_valuation_diff : ∑ v ∈ N, ((Dua_101 v : ℝ) + Int_101 v) = ∑ v ∈ N, (Dua_101 v : ℝ) + ∑ v ∈ N, (Int_101 v : ℝ) :=
        Finset.sum_add_distrib
      have h_le_6222 := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (Int_101 v)
      have hS := Finset.sum_nonneg fun v (_ : v ∈ N) => add_nonneg (NNReal.coe_nonneg (a v m μ)) (NNReal.coe_nonneg (c v m μ))
      have hmax : max (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) - projective_family_weight N (a - c) m μ) 0 ≤
          ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) :=
        max_le (by linarith [NNReal.coe_nonneg (projective_family_weight N (a - c) m μ)]) hS
      linarith
    · simp [aggregate_projective_profiles, com_125.mat_100, hμ]
  · by_cases hμ : μ ∈ ima_100 p
    · simp only [aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have h_loc_14014 := projective_weight_variation_le (N := N) ha hc m μ
      have h1 := le_abs_self ((projective_family_weight N (a - c) (m + 1) μ : ℝ) - projective_family_weight N (a - c) m μ)
      have h2 := neg_abs_le ((projective_family_weight N (a - c) (m + 1) μ : ℝ) - projective_family_weight N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
      push_cast
      exact max_le_max (by linarith) le_rfl
    · simp [aggregate_projective_profiles, com_125.mat_100, hμ]
  · funext μ
    by_cases hμ : μ ∈ ima_100 p
    · obtain ⟨hg, hz⟩ := projective_weight_and_profiles_vanish (N := N) ha hc hm hμ
      simp [aggregate_projective_profiles, com_125.mat_100, hμ, hg, hz]
    · simp [aggregate_projective_profiles, com_125.mat_100, hμ]

theorem aggregate_le_combined_weights (hW : pri_102) (ha : ∀ v, nonnegative_function_family_bound n (a v)) (hc : ∀ v, nonnegative_function_family_bound n (c v))
    (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ ima_100 p, aggregate_projective_profiles N a c m μ ≤ combine_point_weights N a c m μ ∧ combine_point_weights N a c (m + 1) μ ≤ aggregate_projective_profiles N a c m μ := by
  intro m μ hμ
  have hμ0 := (pos_of_mem_parameter_set hμ).le
  have key : ∀ v ∈ N, ((a v (m + 1) μ : ℝ) + c v (m + 1) μ) + ((a - c) v (m + 1) μ : ℝ) +
      ((a - c) v m μ : ℝ) ≤ (a v m μ : ℝ) + c v m μ := by
    intro v _
    obtain ⟨h1, h2⟩ := hac v m μ hμ
    obtain ⟨h3, -⟩ := hac v (m + 1) μ hμ
    simp only [Pi.sub_apply, NNReal.coe_sub h1, NNReal.coe_sub h3]
    have : (a v (m + 1) μ : ℝ) ≤ c v m μ := by exact_mod_cast h2
    linarith
  have g1 := projective_family_weight_le_sum (N := N) (a - c) m hμ0
  have g2 := projective_family_weight_le_sum (N := N) (a - c) (m + 1) hμ0
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  simp only [combine_point_weights, aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_mem hμ]
  constructor
  · exact div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  · refine div_le_div_of_nonneg_right ?_ (by norm_num)
    apply le_tsub_of_add_le_right
    rw [← NNReal.coe_le_coe]
    push_cast
    simp only [Finset.sum_add_distrib]
    linarith

theorem projective_aggregates_add (ha : ∀ v, nonnegative_function_family_bound n (a v)) (hc : ∀ v, nonnegative_function_family_bound n (c v))
    (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ ima_100 p, combine_point_weights N a c m μ + aggregate_projective_profiles N a c m μ = ∑ v ∈ N, (a v m μ + c v m μ) := by
  intro m μ hμ
  have hg := projective_family_weight_le_sum_1 (N := N) (a := a) (c := c) m (pos_of_mem_parameter_set hμ).le
  simp only [combine_point_weights, aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_mem hμ]
  rw [← add_div, add_assoc, add_tsub_cancel_of_le hg, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

theorem point_weight_aggregation_error (ha : ∀ v, nonnegative_function_family_bound n (a v)) (hc : ∀ v, nonnegative_function_family_bound n (c v))
    (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ ima_100 p, combine_point_weights N a c m μ - aggregate_projective_profiles N a c m μ = projective_family_weight N (a - c) m μ := by
  intro m μ hμ
  have hg := projective_family_weight_le_sum_1 (N := N) (a := a) (c := c) m (pos_of_mem_parameter_set hμ).le
  simp only [combine_point_weights, aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_mem hμ]
  have hle : (∑ v ∈ N, (a v m μ + c v m μ) - projective_family_weight N (a - c) m μ) / 2 ≤
      (∑ v ∈ N, (a v m μ + c v m μ) + projective_family_weight N (a - c) m μ) / 2 :=
    div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  rw [← NNReal.coe_inj, NNReal.coe_sub hle, NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub hg]
  push_cast; ring

theorem projective_family_weight_le (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    projective_family_weight N d m μ ≤ fin_112 N d m μ := by
  have h0 := pos_of_mem_parameter_set hμ
  rw [← NNReal.coe_le_coe, projective_weight_normalization d m h0, fin_112, NNReal.coe_mul, Real.coe_toNNReal _ h0.le]
  exact mul_le_mul_of_nonneg_left (com_125.polynomial_map_family_condition.positive_weight_le_sum N _) h0.le

theorem projective_family_weight_difference_le (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(projective_family_weight N d m μ : ℝ) - projective_family_weight N d' m μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m μ| := by
  rw [projective_family_weight, projective_family_weight, Real.coe_toNNReal', Real.coe_toNNReal']
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) - 2 * μ) -
      (∑ v ∈ N, (2 * min (d' v m μ : ℝ) μ - d' v m μ) - 2 * μ) =
      ∑ v ∈ N, ((2 * min (d v m μ : ℝ) μ - d v m μ) - (2 * min (d' v m μ : ℝ) μ - d' v m μ)) by
    simp only [Finset.sum_sub_distrib]; ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => abs_tent_sub_le _ _ _)

theorem exists_projective_perturbation_constant (hW : pri_102) (ha : ∀ v, nonnegative_function_family_bound n (a v)) (hc : ∀ v, nonnegative_function_family_bound n (c v))
    (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, nonnegative_function_family_bound n (a' v)) →
      (∀ v, nonnegative_function_family_bound n (c' v)) → (∀ v i, ∀ μ ∈ ima_100 p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ ima_100 p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |projective_pair_sum p n N a' c' - projective_pair_sum p n N a c| ≤ K * δ ∧
        subspace_comparison p n (combine_point_weights N a' c') (combine_point_weights N a c) ≤ K * δ ∧ subspace_comparison p n (aggregate_projective_profiles N a' c') (aggregate_projective_profiles N a c) ≤ K * δ := by
  exact MeasureContinuity_2.exists_projective_perturbation_constant hW ha hc hac

theorem aggregate_profile_inner_bound (hW : pri_102) (ha : ∀ v, nonnegative_function_family_bound n (a v)) (hc : ∀ v, nonnegative_function_family_bound n (c v))
    (hac : ∀ v i, ∀ μ ∈ ima_100 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    sum_100 p n (combine_point_weights N a c) (combine_point_weights N a c) + sum_100 p n (aggregate_projective_profiles N a c) (aggregate_projective_profiles N a c) + projective_pair_sum p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (fin_112 N (a - c) m μ : ℝ) ^ 2) ∂rea_101 p := by
  exact MeasureContinuity_2.aggregate_profile_inner_bound hW ha hc hac

theorem prime_measure_profile_comparison (hW : pri_102) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a₀) (hc : nonnegative_function_family_bound n c₀)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ ima_100 p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    projective_pair_sum p n N (fun _ => a₀) (fun _ => c₀) = 0 ∧
      ∀ m, ∀ μ ∈ ima_100 p, combine_point_weights N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (a₀ m μ - combined_scale_bound N.card a₀ c₀ m μ) ∧
        aggregate_projective_profiles N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (c₀ m μ + combined_scale_bound N.card a₀ c₀ m μ) := by
  have matrix_comparison_of_local_data : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  refine ⟨?_, fun m μ hμ => ?_⟩
  · rw [projective_pair_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => setIntegral_eq_zero_of_forall_eq_zero fun μ hμ => ?_)
    obtain ⟨h1, h2⟩ := constant_projective_family_bounds (N := N) hk m (pos_of_mem_parameter_set hμ) (hac m μ hμ).1 (hd m μ hμ)
    rw [h1, h2, sub_self]
  · have h0 := pos_of_mem_parameter_set hμ
    obtain ⟨h1, -⟩ := constant_projective_family_bounds (N := N) hk m h0 (hac m μ hμ).1 (hd m μ hμ)
    have hcle : (c₀ m μ : ℝ) ≤ a₀ m μ := by exact_mod_cast (hac m μ hμ).1
    simp only [combine_point_weights, aggregate_projective_profiles, com_125.mat_100, Set.indicator_of_mem hμ, combined_scale_bound]
    split_ifs at h1 ⊢ with he
    · have hg : projective_family_weight N ((fun _ => a₀) - fun _ => c₀) m μ = 0 := by exact_mod_cast h1
      rw [hg, he]
      simp only [Finset.sum_const, nsmul_eq_mul, add_zero, tsub_zero]
      constructor <;> (rw [← NNReal.coe_inj]; push_cast; ring)
    · obtain ⟨exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := (hd m μ hμ).resolve_left he
      have entry_bound_and_exists_pullback : 2 * μ ≤ N.card * ((a₀ m μ : ℝ) - c₀ m μ) := by
        have := (div_le_iff₀ matrix_comparison_of_local_data).mp exists_normalized_moment_derivative; linarith
      have h_loc_20222 : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
        rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
      have hle : μ.toNNReal / N.card ≤ a₀ m μ := by
        rw [← NNReal.coe_le_coe, h_loc_20222, div_le_iff₀ matrix_comparison_of_local_data]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      have hg : projective_family_weight N ((fun _ => a₀) - fun _ => c₀) m μ ≤ ∑ v ∈ N, (a₀ m μ + c₀ m μ) := by
        rw [← NNReal.coe_le_coe, h1]; push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      constructor
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_add, h1, NNReal.coe_mul, NNReal.coe_sub hle, h_loc_20222]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_sub hg, h1, NNReal.coe_mul, NNReal.coe_add, h_loc_20222]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring

theorem integral_comparison_of_local_alternatives (hW : pri_102) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a₀) (hc : nonnegative_function_family_bound n c₀)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ ima_100 p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    nonnegative_function_family_bound n (fun m => com_125.mat_100 p (a₀ m - combined_scale_bound N.card a₀ c₀ m)) ∧
      nonnegative_function_family_bound n (fun m => com_125.mat_100 p (c₀ m + combined_scale_bound N.card a₀ c₀ m)) ∧
      ∀ m, ∀ μ ∈ ima_100 p, com_125.mat_100 p (c₀ m + combined_scale_bound N.card a₀ c₀ m) μ ≤ com_125.mat_100 p (a₀ m - combined_scale_bound N.card a₀ c₀ m) μ ∧
        com_125.mat_100 p (a₀ (m + 1) - combined_scale_bound N.card a₀ c₀ (m + 1)) μ ≤ com_125.mat_100 p (c₀ m + combined_scale_bound N.card a₀ c₀ m) μ := by
  have h_loc_18809 : MeasurableSet (ima_100 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have eval2_smul_of_is_homogeneous : ∀ m, Measurable (combined_scale_bound N.card a₀ c₀ m) := by
    intro m
    have hE : MeasurableSet {x | a₀ m x = c₀ m x} := by
      have : {x | a₀ m x = c₀ m x} = {x | a₀ m x ≤ c₀ m x} ∩ {x | c₀ m x ≤ a₀ m x} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; exact le_antisymm_iff
      rw [this]
      exact (measurableSet_le (ha.1 m) (hc.1 m)).inter (measurableSet_le (hc.1 m) (ha.1 m))
    exact Measurable.ite hE measurable_const (measurable_real_toNNReal.div_const _)
  have facts : ∀ m, ∀ μ ∈ ima_100 p, c₀ m μ + combined_scale_bound N.card a₀ c₀ m μ + combined_scale_bound N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (combined_scale_bound N.card a₀ c₀ m μ : ℝ) ≤ μ := fun m μ hμ =>
    symbol_coefficient_bound (N := N) hk m (pos_of_mem_parameter_set hμ) (hac m μ hμ).1 (hd m μ hμ)
  have hsa : ∀ m, ∀ μ ∈ ima_100 p, combined_scale_bound N.card a₀ c₀ m μ ≤ a₀ m μ := fun m μ hμ =>
    le_trans (by simp only [add_assoc]; exact le_add_self.trans (add_le_add_right le_add_self _)) (facts m μ hμ).1
  have h_loc_19963 : ∀ m μ, combined_scale_bound N.card a₀ c₀ (m + 1) μ = 0 ∨
      combined_scale_bound N.card a₀ c₀ (m + 1) μ = μ.toNNReal / N.card := by
    intro m μ; unfold combined_scale_bound; split_ifs <;> simp
  have h_iff_21 : ∀ m μ, combined_scale_bound N.card a₀ c₀ m μ = 0 ∨ combined_scale_bound N.card a₀ c₀ m μ = μ.toNNReal / N.card := by
    intro m μ; unfold combined_scale_bound; split_ifs <;> simp
  obtain ⟨Dua_101, h_le_6021⟩ := ha.2.1
  obtain ⟨Int_101, hBc⟩ := hc.2.1
  refine ⟨⟨fun m => ((ha.1 m).sub (eval2_smul_of_is_homogeneous m)).indicator h_loc_18809, ⟨Dua_101, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => ((hc.1 m).add (eval2_smul_of_is_homogeneous m)).indicator h_loc_18809, ⟨Int_101 + p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun m μ hμ => ?_⟩
  · by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]; exact tsub_le_self.trans (h_le_6021 m μ)
    · simp [com_125.mat_100, hμ]
  · by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have h1 := hsa m μ hμ
      have h2 := hsa (m + 1) μ hμ
      have hf := (facts m μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := ha.2.2.1 m μ
      rw [← NNReal.coe_le_coe, NNReal.coe_sub h1, NNReal.coe_sub h2]
      rw [← NNReal.coe_le_coe] at hf hi hst
      push_cast at hf hi hst
      rcases h_loc_19963 m μ with hs | hs <;> rcases h_iff_21 m μ with hs' | hs' <;> rw [hs] <;> rw [hs'] at hf ⊢ <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [com_125.mat_100, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [com_125.mat_100, combined_scale_bound, h1, h2]
  · by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hs := (facts m μ hμ).2
      have hp : μ < p := by have := hμ; rw [hW.1 p] at this; exact this.2
      rw [← NNReal.coe_le_coe]; push_cast
      have := NNReal.coe_le_coe.mpr (hBc m μ)
      linarith
    · simp [com_125.mat_100, hμ]
  · by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hf := (facts (m + 1) μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := hc.2.2.1 m μ
      rw [← NNReal.coe_le_coe] at hf hi hst ⊢
      push_cast at hf hi hst ⊢
      rcases h_loc_19963 m μ with hs | hs <;> rcases h_iff_21 m μ with hs' | hs' <;> rw [hs] at hf ⊢ <;> rw [hs'] <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [com_125.mat_100, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [com_125.mat_100, combined_scale_bound, h1, h2]
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    have h1 := hsa m μ hμ
    have h2 := hsa (m + 1) μ hμ
    have hf := (facts m μ hμ).1
    have hi := (hac m μ hμ).2
    refine ⟨le_tsub_of_add_le_right hf, ?_⟩
    exact tsub_le_self.trans (hi.trans le_self_add)

end com_125.Cone
