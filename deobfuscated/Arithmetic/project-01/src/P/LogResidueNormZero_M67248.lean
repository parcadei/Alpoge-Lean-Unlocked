import P.IntegerLogSizeInfinitePlaceLaws_M20832

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (trace_projected_ad_mul_ad diagonal_homeomorph transform_filtered_polynomial)

namespace IntegralGenerators_3

variable {F : Type} [Field F] [NumberField F]

theorem log_residue_norm_zero (hH : integer_log_size_infinite_place_laws) : log_residue_norm (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by simp [w_arith.translated_modular_norm.lie_hom_of_commutator, NumberField.house]
  linarith

theorem log_residue_norm_prod_le (hH : integer_log_size_infinite_place_laws) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    log_residue_norm (M * ∏ i ∈ Finset.range t, f i) ≤ log_residue_norm M + ∑ i ∈ Finset.range t, log_residue_norm (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end IntegralGenerators_3

open IntegralGenerators_3 in
theorem number_field_coefficient_estimate : filtration_condition_2 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M blo_104 hz hg hM h_loc_9014
  have matrix_comparison_of_local_data : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast matrix_comparison_of_local_data
  have h_lt_380 : (0 : ℝ) < k := by linarith
  have h_ne_210 : (k : ℝ) ≠ 0 := ne_of_gt h_lt_380
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr h_lt_380
  have hL : ∀ j, 0 ≤ log_residue_norm (z (u j)) ∧ log_residue_norm (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have eva_108 : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, log_residue_norm_zero hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : indexed_integral_expression s z u M ≠ 0 := by
    unfold indexed_integral_expression
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact eva_108 j j.isLt
  have aev_102 : ((diagonal_homeomorph k : ℕ) : ℝ) = 4 * k := by simp [diagonal_homeomorph]
  have h_loc_3057 : ((trace_projected_ad_mul_ad k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [trace_projected_ad_mul_ad]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨h_ne_zero_181, h_ne_zero_669, hγ'⟩ := hg j hj
    have h_loc_20522 : (0 : ℝ) < 4 * k := by linarith
    have e1 : transform_filtered_polynomial k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [transform_filtered_polynomial, aev_102]
    refine ⟨?_, eva_108 j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans h_ne_zero_181 (le_trans (Nat.le_self_pow (by norm_num) k) (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold indexed_integral_expression
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i)) (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [aev_102]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) h_loc_20522.le
    · have e2 : (g j : ℝ) * (log_residue_norm (z (u j)) / ((diagonal_homeomorph k : ℕ) * J)) = (g j * (log_residue_norm (z (u j)) / J)) / (4 * k) := by
        rw [aev_102]; field_simp
      rw [e1, e2, h_loc_3057]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) = (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have valuation_condition_of_analytic_hypotheses : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have h_loc_18716 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have height_ratio_le : (γ j + 1 / k) / (4 * k) ≤ (g j * (log_residue_norm (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have h_loc_1625 : log_residue_norm (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ blo_104]; linarith [(hL j).2]
      have h_le_6069 : 0 ≤ log_residue_norm (z (u j)) / J := div_nonneg (hL j).1 blo_104.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast h_ne_zero_181
      have := mul_le_mul hgk h_loc_1625 h_le_6069 (by linarith)
      nlinarith
  · have h_loc_12207 : log_residue_norm (indexed_integral_expression s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold indexed_integral_expression
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (log_residue_norm_prod_le hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, log_residue_norm (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [h_loc_3057, aev_102]
    have h_loc_4624 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right h_loc_4624 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
