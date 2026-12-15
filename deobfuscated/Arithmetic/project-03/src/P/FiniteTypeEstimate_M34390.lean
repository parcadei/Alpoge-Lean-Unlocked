import P.FinsumOverFiberEqBaseAddIte_M63732
import P.FilteredLiftPow_M58054

noncomputable section
namespace w_arith.polynomial_jet_compatibility
open D E E.finsupp_integer_weight_compatibility MvPolynomial

theorem finite_type_estimate : number_field_polynomial_condition_107 := by
  intro ι κ φ _ _ _ n s k J₀ Q hι hκ hφ hn hnk hs hC
  obtain ⟨-, -, -, -, -, h_le_515, val_151⟩ := polynomial_support_condition_holds_4 ι κ φ n s k hι hκ hφ hn hnk hs
  intro J z ρ u g τ γ M blo_104 hz hρ hu hM h_loc_9014
  have hH : ConstantTuple_1.packing_polynomial_bounds s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hX : 0 < (10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 :=
    pow_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos val_151 8)) (Nat.succ_pos Q)) 2
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_right J₀ _)).trans blo_104
  have h_loc_7132 : (0 : ℝ) < J := (Nat.cast_pos.mpr hX).trans_le hJ'
  have h_loc_16021 : ((J₀ : ℕ) : ℝ) ≤ diagonal_homeomorph k * J := by
    have h1 : ((J₀ : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_left J₀ _)).trans blo_104
    have h2 : (1 : ℝ) ≤ diagonal_homeomorph k := by exact_mod_cast (show 1 ≤ diagonal_homeomorph k by unfold diagonal_homeomorph; omega)
    exact h1.trans (le_mul_of_one_le_left h_loc_7132.le h2)
  obtain ⟨hτ', mat_106, first_period_eq, h_loc_3483⟩ := polynomial_product_bound_holds ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ M h_loc_7132 hH hM h_loc_9014
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, szp_100⟩ := hC (diagonal_homeomorph k * J) (determinant_equations_of_special_linear s) (fun j f => eval z (u j f)) g (augmented_variable_weight n k τ u) (transform_filtered_polynomial k γ)
    (M' s z u M) h_loc_16021 hτ' mat_106 first_period_eq h_loc_3483
  obtain ⟨hrel, h_arg_2752⟩ := polynomial_specialization_result ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ'
    le_rfl hH hq rat_norm_inv_two_le_one
  obtain ⟨p, hp, h_arg_894, hkp, h_loc_5765⟩ := szp_100 (y' n k q J z u) (e' n k q J τ z u) (augmented_polynomial_family n k τ ρ u)
    (polynomial_degree_condition_holds_11 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ' le_rfl hH hq rat_norm_inv_two_le_one) hrel h_arg_2752
  refine ⟨p, hp, fun hd => h_arg_894 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans h_le_515 hkp, ?_⟩
  exact Tow_100.polynomial_witness_condition_holds ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ q h_loc_7132 hH p
    (fun h => h_arg_894 (Dvd.dvd.mul_right h _)) h_loc_5765

end w_arith.polynomial_jet_compatibility
