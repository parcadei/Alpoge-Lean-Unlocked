import P.ExistsNonnegErrorBound_M72632
import P.PolynomialWitnessCondition_M55637
import P.SmallIntegralBasis_M83699
import P.PolynomialSupportConditionHolds_M84299

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

theorem field_condition_of_linear_independence (h : integral_basis_independence_condition) : arithmetic_polynomial_condition_79 :=
  fun F _ _ a u hu => h F a u hu

theorem number_field_polynomial_estimate (hT : dedekind_factorial_bound_context_condition) (hR : integral_basis_independence_condition) (hP : polynomial_product_bound) (hV : number_field_polynomial_condition_34) (h_loc_10868 : lattice_period_condition)
    (h_arg_6218 : exponent_encoding_condition) (hK : polynomial_witness_condition) (hU : multivariate_polynomial_hypothesis_5) : arithmetic_polynomial_condition_15 := by
  intro B hA F _ _ ι κ _ _ n s k J hι hκ hn hnk hs blo_104 z ρ u g τ γ M hz hρ hu first_period_eq h_loc_9014
  classical
  obtain ⟨-, hmono, has_independent_restrictions, -, -⟩ := hT F
  obtain ⟨hι', hκ', -, hn', hs', h_le_515, val_151⟩ :=
    w_arith.E.finsupp_integer_weight_compatibility.polynomial_support_condition_holds_4 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have h_loc_22652 : B (trace_projected_ad_mul_ad k) + 1 ≤ E.constantH_1 B k := by
    unfold E.constantH_1 trace_projected_ad_mul_ad
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_loc_7132 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le h_loc_22652) ((has_independent_restrictions _).trans blo_104)
  have aev_102 : (1 : ℝ) ≤ diagonal_homeomorph k := by exact_mod_cast (show 1 ≤ diagonal_homeomorph k by unfold diagonal_homeomorph; omega)
  have hJ' : recursive_complexity_bound (B (trace_projected_ad_mul_ad k)) F ≤ diagonal_homeomorph k * J :=
    ((hmono _ _ (Nat.le_of_succ_le h_loc_22652)).trans blo_104).trans (le_mul_of_one_le_left h_loc_7132.le aev_102)
  obtain ⟨h_le_4907, hτ', mat_106, h_ne_zero_979, h_arg_9578⟩ := hP F ι n s k hι hn hnk hs J z u g τ γ M h_loc_7132 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) first_period_eq h_loc_9014
  obtain ⟨q, hq, rat_norm_inv_two_le_one, szp_100⟩ := hA F (augmented_variable_index ι Unit s) (base_or_paired_fiber_index κ Unit s) n s (trace_projected_ad_mul_ad k) (diagonal_homeomorph k * J) hι' hκ' hn hn' hs' hJ'
    (block_coordinate_index_1 s) (fun j => z (u j)) g (augmented_variable_weight_1 n k τ u) (transform_filtered_polynomial k γ) (indexed_integral_expression s z u M) hτ'
    (fun j hj => ⟨(mat_106 j hj).1, (mat_106 j hj).2.2.1, (mat_106 j hj).2.2.2.1, (mat_106 j hj).2.2.2.2.1, (mat_106 j hj).2.2.2.2.2.1⟩)
    h_ne_zero_979 h_arg_9578
  have hDiv := field_condition_of_linear_independence hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + exists_polynomial_gl_curve_of_nilpotent q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + exists_polynomial_gl_curve_of_nilpotent q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ exists_nonneg_error_bound F * w (z (u j) : F) := by
    intro j hj w
    have h := (mat_106 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have h_le_2507 : recursive_complexity_bound ((10 ^ 4 * k ^ 8 * (B (trace_projected_ad_mul_ad k) + 1)) ^ 2) F ≤ J := blo_104
  obtain ⟨hadm, -⟩ := hV hT F ι n s k hι hn hnk hs (B (trace_projected_ad_mul_ad k)) J z u τ q c h_le_2507 hz
    (fun j hj => ⟨(mat_106 j hj).2.1, (hu j hj).2.1⟩) hq rat_norm_inv_two_le_one hc
  have h_loc_21296 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨h_le_4907 l, (hz l).2⟩
  obtain ⟨hrel, h_arg_2752⟩ := h_loc_10868 F ι κ n s k hι hκ hn hnk hs (E.constantH_1 B k) (B (trace_projected_ad_mul_ad k)) J z ρ u τ q c h_loc_7132 h_loc_22652 h_loc_21296 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, h_loc_5765⟩ := szp_100 (augmented_coordinates n k q J z u c) (augmented_exponents n k q J τ z u)
    (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u) hadm hrel h_arg_2752
  obtain ⟨le_pow_of_exponent_le, h_loc_10071⟩ := hU p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : augmented_variable_index ι Unit s → witt_vector_ring p := fun l => (↑le_pow_of_exponent_le⁻¹ : witt_vector_ring p) ^ augmented_exponents n k q J τ z u l * σ (augmented_coordinates n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : witt_vector_ring p) ^ augmented_exponents n k q J τ z u l * z' l = σ (augmented_coordinates n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← h_loc_10071, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have is_unit_of_matrix_base_change := h_arg_6218 F ι κ n s k τ ρ u (witt_vector_ring p) σ h_loc_21296 (fun i => (hρ i).1.1)
  have hK2 : witt_polynomial_weight_condition p n s (trace_projected_ad_mul_ad k) z' (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (block_coordinate_index_1 s) g (augmented_variable_weight_1 n k τ u) (transform_filtered_polynomial k γ) := by
    have e : (fun i => MvPolynomial.map σ (relativeLogHeight_1 (s := s) n k τ (weighted_polynomial_index n k τ ρ) ρ u i)) =
        relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext is_unit_of_matrix_base_change.1
    rw [← e]
    exact h_loc_5765 z' hz'
  have hmt : ((q : ℕ) : witt_vector_ring p) ^ polynomial_size_bound_of_real_parameter n k q J * z' aeval_sum_eq_zero_iff = 1 := (hz' aeval_sum_eq_zero_iff).trans (map_one σ)
  have h_loc_1336 := hK ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (weighted_polynomial_index n k τ ρ) h_loc_21296
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (mat_106 j hj).2.2.2.2.2.2⟩) is_unit_of_matrix_base_change.2 _ z' hmt hK2
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun l => (((q : ℕ) : witt_vector_ring p) ^ polynomial_size_bound_of_real_parameter n k q J) ^ exists_integral_lift_of_integer n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at h_loc_1336
  refine ⟨p, hp, σ, ?_, h_le_515.trans hkp, h_loc_1336⟩
  have e : σ (indexed_integral_expression s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [indexed_integral_expression, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
