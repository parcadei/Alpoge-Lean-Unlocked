import P.FiniteSetLogBound_M62387
import P.ExistsHomogeneousSubstitution_M92695

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.Tow_100
open E Ari_102 MvPolynomial
open E.finsupp_integer_weight_compatibility

theorem card_augmented_index_le {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n) (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (augmented_variable_index ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (base_or_paired_fiber_index κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ trace_projected_ad_mul_ad k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have h_loc_20446 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have idempotent_1 : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have h_le_5842 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have h_le_8543 : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have h_loc_4624 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [trace_projected_ad_mul_ad, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem polynomial_witness_condition_holds : polynomial_witness_condition :=
  polynomial_witness_of_evaluation_and_height (polynomial_specialization_holds_3 polynomial_relation_property_holds polynomial_presentation_2 (algebraic_dependence_condition_holds polynomial_relation_property_holds polynomial_presentation_2 polynomial_conversion_condition_holds_1 finite_prime_polynomial_bound_3 polynomial_matrix_condition_holds polynomial_elimination_condition_holds_13)
    (extension_height_bound polynomial_relation_property_holds polynomial_presentation_2 polynomial_degree_condition_holds_10) polynomial_criterion_holds_2 polynomial_degree_condition_holds_10 proof_of_polynomial_substitution_condition) polynomial_height_condition_holds_8

theorem weighted_order_bound_holds : finite_log_condition_1 := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  show DifferentialHypotheses ι κ φ n s k (constantH_1 (F (6 * a ^ 2)) k) (constantH_1 (F (6 * a ^ 2)) k)
  set GroupActions : ℕ → ℕ := F (6 * a ^ 2)
  have h_loc_18046 := hι.trans hak
  have h_loc_22636 := hκ.trans hak
  have h_loc_3979 := hφ.trans hak
  have hnk := hna.trans hak
  have hsk := hs.trans hak
  obtain ⟨hι', hκ', hφ', hn', hs', h_le_5654⟩ := card_augmented_index_le (κ := κ) hι hκ hφ hn hna hs hak
  obtain ⟨-, -, -, -, -, h_le_515, val_151⟩ := polynomial_support_condition_holds_4 ι κ φ n s k h_loc_18046 h_loc_22636 h_loc_3979 hn hnk hsk
  intro J z ρ u g τ γ M blo_104 hz hρ hu hM h_loc_9014
  have hH : ConstantTuple_1.packing_polynomial_bounds s k (constantH_1 GroupActions k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by have := Nat.one_le_pow 8 k val_151; omega)
  have one_sub_commutes_ad : GroupActions (trace_projected_ad_mul_ad k) + 1 ≤ constantH_1 GroupActions k := by
    unfold constantH_1 trace_projected_ad_mul_ad
    calc GroupActions (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (GroupActions (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (GroupActions (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (GroupActions (trace_projected_ad_mul_ad k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := blo_104
  have h_loc_7132 : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le one_sub_commutes_ad) blo_104
  have h_loc_16021 : ((GroupActions (trace_projected_ad_mul_ad k) : ℕ) : ℝ) ≤ diagonal_homeomorph k * J := by
    have h1 : ((GroupActions (trace_projected_ad_mul_ad k) : ℕ) : ℝ) ≤ (constantH_1 GroupActions k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans one_sub_commutes_ad
    have h2 : (1 : ℝ) ≤ diagonal_homeomorph k := by exact_mod_cast (show 1 ≤ diagonal_homeomorph k by unfold diagonal_homeomorph; omega)
    exact h1.trans (blo_104.trans (le_mul_of_one_le_left h_loc_7132.le h2))
  obtain ⟨hτ', mat_106, first_period_eq, h_loc_3483⟩ :=
    polynomial_product_bound_holds ι κ φ n s k h_loc_18046 h_loc_22636 h_loc_3979 hn hnk hsk (constantH_1 GroupActions k) J z ρ u g τ γ M h_loc_7132 hH hM h_loc_9014
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, szp_100⟩ := hF (augmented_variable_index ι φ s) (base_or_paired_fiber_index κ φ s) φ n s (6 * a ^ 2) (trace_projected_ad_mul_ad k) hι' hκ' hφ' hn hn' hs'
    h_le_5654 (diagonal_homeomorph k * J) (determinant_equations_of_special_linear s) (fun j f => eval z (u j f)) g (augmented_variable_weight n k τ u) (transform_filtered_polynomial k γ) (M' s z u M) h_loc_16021 hτ' mat_106 first_period_eq h_loc_3483
  obtain ⟨hrel, h_arg_2752⟩ := polynomial_specialization_result ι κ φ n s k h_loc_18046 h_loc_22636 h_loc_3979 hn hnk hsk (constantH_1 GroupActions k) (GroupActions (trace_projected_ad_mul_ad k)) J z ρ
    u g τ γ q hJ' one_sub_commutes_ad hH hq rat_norm_inv_two_le_one
  obtain ⟨p, hp, h_arg_894, hkp, h_loc_5765⟩ := szp_100 (y' n k q J z u) (e' n k q J τ z u) (augmented_polynomial_family n k τ ρ u)
    (polynomial_degree_condition_holds_11 ι κ φ n s k h_loc_18046 h_loc_22636 h_loc_3979 hn hnk hsk (constantH_1 GroupActions k) (GroupActions (trace_projected_ad_mul_ad k)) J z ρ u g τ γ q hJ' one_sub_commutes_ad hH hq rat_norm_inv_two_le_one) hrel h_arg_2752
  refine ⟨p, hp, fun hd => h_arg_894 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans h_le_515 hkp, ?_⟩
  exact polynomial_witness_condition_holds ι κ φ n s k h_loc_18046 h_loc_22636 h_loc_3979 hn hnk hsk (constantH_1 GroupActions k) J z ρ u g τ γ q h_loc_7132 hH p
    (fun h => h_arg_894 (Dvd.dvd.mul_right h _)) h_loc_5765

end w_arith.Tow_100
