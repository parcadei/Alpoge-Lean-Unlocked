import P.PolynomialWitnessConditionHolds_M87593
import P.HomCongruenceOfTraceNondegenerate_M55066
import P.FilteredLiftPow_M58054

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.LieFactorIsomorphism
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)
open w_arith.E.finsupp_integer_weight_compatibility (inv_forty_mul_sixth_power)
open Module finsupp_integer_weight_compatibility
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open PrimeSpecialization in
theorem prime_log_pos_and_trace_bound : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  hom_congruence_of_trace_nondegenerate e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (diagonal_homeomorph k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (trace_projected_ad_mul_ad k : ℝ) * (Q' + 1) * Real.log q ≤ diagonal_homeomorph k * J ∧ Real.log q ≤ inv_forty_mul_sixth_power k * J ∧
    Q' * Real.log q ≤ diagonal_homeomorph k * J ∧ Q' * Real.log (3 + exists_nonneg_error_bound F) ≤ diagonal_homeomorph k * J := by
  intro F _ _ k Q' q J hk blo_104 hq h_le_6852
  obtain ⟨h_lt_325, -, hB, hBc, -⟩ := discriminant_and_growth_bounds e₀ F
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_4624 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ val_151
  have h_ne_zero_368 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have h_le_6021 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have harnack_imaginary_part : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have h_loc_2793 : a ^ 2 ≤ J := h_le_6021 ▸ (hB _).trans blo_104
  have h_loc_16021 : 0 < J := by nlinarith
  have aev_102 : ((diagonal_homeomorph k : ℕ) : ℝ) = 4 * k := by simp [diagonal_homeomorph]
  have h_loc_3057 : ((trace_projected_ad_mul_ad k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [trace_projected_ad_mul_ad]
  have h_loc_3096 : (diagonal_homeomorph k : ℝ) * J = 4 * k * J := by rw [aev_102]
  have h_le_3757 : J ≤ (diagonal_homeomorph k : ℝ) * J := by rw [h_loc_3096]; nlinarith
  have h_loc_7209 : 4 * a ^ 2 ≤ (diagonal_homeomorph k : ℝ) * J := by rw [h_loc_3096]; nlinarith
  have tangent_size_one_of_height_axioms : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h_loc_3471 := mul_log_prime_le a ((diagonal_homeomorph k : ℝ) * J) q (by nlinarith) h_loc_7209 hq h_le_6852
  have h_loc_11486 : (trace_projected_ad_mul_ad k : ℝ) * (Q' + 1) = a / 10 := by rw [h_loc_3057, ha]; ring
  refine ⟨h_loc_16021, tangent_size_one_of_height_axioms, by rw [h_loc_11486]; exact h_loc_3471, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle tangent_size_one_of_height_axioms.le
        _ ≤ (diagonal_homeomorph k : ℝ) * J := h_loc_3471
        _ = 4 * k * J := h_loc_3096
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [inv_forty_mul_sixth_power, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle tangent_size_one_of_height_axioms.le
      _ ≤ (diagonal_homeomorph k : ℝ) * J := h_loc_3471
  · have hr := log_bound_le_degree_discriminant F h_lt_325
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [h_le_6021, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have exh_100 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have height_bound_prod : 1 + Real.log (finrank ℚ F) + log_discriminant F ≤
        (1 + Real.log (finrank ℚ F) + log_discriminant F) := by nlinarith
    have h_loc_20253 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + log_discriminant F := by linarith
    calc (Q' : ℝ) * Real.log (3 + exists_nonneg_error_bound F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + log_discriminant F)) :=
          mul_le_mul_of_nonneg_left hr h_ne_zero_368
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + log_discriminant F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + log_discriminant F) :=
          mul_le_mul h_loc_20253 height_bound_prod hS (by positivity)
      _ ≤ hom_congruence_of_trace_nondegenerate e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := blo_104
      _ ≤ (diagonal_homeomorph k : ℝ) * J := h_le_3757

omit he in
private theorem weight_nonneg_of_depth_bound {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (blo_104 : 0 < J)
    (h : lie_hom_of_commutator x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ lie_hom_of_commutator x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 blo_104
  linarith

theorem uniform_number_field_tuple_estimate : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    hom_congruence_of_trace_nondegenerate e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (diagonal_homeomorph k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (polynomial_size_bound_of_real_parameter n k q J + exists_polynomial_gl_curve_of_nilpotent q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ exists_nonneg_error_bound F * w (z (u j) : F)) →
  (∀ l : augmented_variable_index ι Unit s, augmented_exponents n k q J τ z u l * Real.log q ≤ augmented_variable_weight_1 n k τ u l * (diagonal_homeomorph k * J) ∧
    Q' * (lie_hom_of_commutator (augmented_coordinates n k q J z u c l) - augmented_exponents n k q J τ z u l * Real.log q) ≤ diagonal_homeomorph k * J) ∧
  (trace_projected_ad_mul_ad k : ℝ) * (Q' + 1) * Real.log q ≤ diagonal_homeomorph k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c blo_104 hz h_loc_19390 hq rat_norm_inv_two_le_one hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h_loc_16021, -, hlo_102, h_le_8739, hQq, h_loc_16921⟩ := prime_log_pos_and_trace_bound he F k Q' q J hk blo_104 hq rat_norm_inv_two_le_one
  have hz' : ∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, weight_nonneg_of_depth_bound h_loc_16021 (hz l).1, (hz l).2⟩
  have h_loc_12522 := augmented_coordinate_log_bounds F ι n s k hn hnk Q' J z u τ q c h_loc_16021 hq h_le_8739 hz'
  have h_loc_5112 := first_pair_augmented_bounds_hold number_field_polynomial_bound_holds_6 F ι n s k hn hnk Q' J z u τ q c h_loc_16021 hq h_le_8739 hQq hz' (fun j => (h_loc_19390 j j.2).1)
  have h_loc_13714 := gap_number_field_polynomial_condition number_field_polynomial_bound_holds_6 F ι n s k hn hnk Q' J z u τ q c h_loc_16021 hq h_le_8739 hQq h_loc_16921 hz' (fun j => h_loc_19390 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, hlo_102⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact h_loc_12522.1 l
  · exact h_loc_12522.2
  · fin_cases a
    · exact h_loc_5112 j 0 (Or.inl rfl)
    · exact h_loc_5112 j 1 (Or.inr rfl)
    · exact h_loc_13714 j 2 (Or.inl rfl)
    · exact h_loc_13714 j 3 (Or.inr rfl)

theorem house_bound_of_field_data (hR : integral_basis_independence_condition) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : uniform_number_field_estimate (fun F _ _ ι κ _ _ => exists_witt_specialization_at_large_prime F ι κ) e₀ n (6 * a ^ 2) B) :
    uniform_number_field_estimate (fun F _ _ ι κ _ _ => house_le_three_mul_embedding_norm_condition F ι κ) e₀ n a (E.constantH_1 B) := by
  intro F _ _ ι κ _ _ s k J h_le_3730 h_loc_9485 hsa hak blo_104 z ρ u g τ γ M hz hρ hu first_period_eq h_loc_9014
  have hι := h_le_3730.trans hak
  have hκ := h_loc_9485.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', h_le_5654⟩ := Tow_100.card_augmented_index_le (φ := Unit) h_le_3730 h_loc_9485 (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, has_independent_restrictions, -, -⟩ := discriminant_and_growth_bounds e₀ F
  obtain ⟨-, -, -, -, -, h_le_515, val_151⟩ :=
    w_arith.E.finsupp_integer_weight_compatibility.polynomial_support_condition_holds_4 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have h_loc_22652 : B (trace_projected_ad_mul_ad k) + 1 ≤ E.constantH_1 B k := by
    unfold E.constantH_1 trace_projected_ad_mul_ad
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_loc_7132 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le h_loc_22652) ((has_independent_restrictions _).trans blo_104)
  have aev_102 : (1 : ℝ) ≤ diagonal_homeomorph k := by exact_mod_cast (show 1 ≤ diagonal_homeomorph k by unfold diagonal_homeomorph; omega)
  have hJ' : hom_congruence_of_trace_nondegenerate e₀ (B (trace_projected_ad_mul_ad k)) F ≤ diagonal_homeomorph k * J :=
    ((hmono _ _ (Nat.le_of_succ_le h_loc_22652)).trans blo_104).trans (le_mul_of_one_le_left h_loc_7132.le aev_102)
  obtain ⟨h_le_4907, hτ', mat_106, h_ne_zero_979, h_arg_9578⟩ := polynomial_product_bound_holds F ι n s k hι hn hnk hs J z u g τ γ M h_loc_7132 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) first_period_eq h_loc_9014
  obtain ⟨q, hq, rat_norm_inv_two_le_one, szp_100⟩ := hA F (augmented_variable_index ι Unit s) (base_or_paired_fiber_index κ Unit s) s (trace_projected_ad_mul_ad k) (diagonal_homeomorph k * J) hι' hκ' hs' h_le_5654 hJ'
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
  have h_le_2507 : hom_congruence_of_trace_nondegenerate e₀ ((10 ^ 4 * k ^ 8 * (B (trace_projected_ad_mul_ad k) + 1)) ^ 2) F ≤ J := blo_104
  obtain ⟨hadm, -⟩ := uniform_number_field_tuple_estimate he F ι n s k hι hn hnk hs (B (trace_projected_ad_mul_ad k)) J z u τ q c h_le_2507 hz
    (fun j hj => ⟨(mat_106 j hj).2.1, (hu j hj).2.1⟩) hq rat_norm_inv_two_le_one hc
  have h_loc_21296 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨h_le_4907 l, (hz l).2⟩
  obtain ⟨hrel, h_arg_2752⟩ := lattice_period_condition_holds F ι κ n s k hι hκ hn hnk hs (E.constantH_1 B k) (B (trace_projected_ad_mul_ad k)) J z ρ u τ q c h_loc_7132 h_loc_22652 h_loc_21296 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, h_loc_5765⟩ := szp_100 (augmented_coordinates n k q J z u c) (augmented_exponents n k q J τ z u)
    (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) ρ u) hadm hrel h_arg_2752
  obtain ⟨le_pow_of_exponent_le, h_loc_10071⟩ := prime_number_criterion p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : augmented_variable_index ι Unit s → witt_vector_ring p := fun l => (↑le_pow_of_exponent_le⁻¹ : witt_vector_ring p) ^ augmented_exponents n k q J τ z u l * σ (augmented_coordinates n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : witt_vector_ring p) ^ augmented_exponents n k q J τ z u l * z' l = σ (augmented_coordinates n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← h_loc_10071, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have is_unit_of_matrix_base_change := exponent_encoding_condition_holds F ι κ n s k τ ρ u (witt_vector_ring p) σ h_loc_21296 (fun i => (hρ i).1.1)
  have hK2 : witt_polynomial_weight_condition p n s (trace_projected_ad_mul_ad k) z' (relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (block_coordinate_index_1 s) g (augmented_variable_weight_1 n k τ u) (transform_filtered_polynomial k γ) := by
    have e : (fun i => MvPolynomial.map σ (relativeLogHeight_1 (s := s) n k τ (weighted_polynomial_index n k τ ρ) ρ u i)) =
        relativeLogHeight_1 n k τ (weighted_polynomial_index n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext is_unit_of_matrix_base_change.1
    rw [← e]
    exact h_loc_5765 z' hz'
  have hmt : ((q : ℕ) : witt_vector_ring p) ^ polynomial_size_bound_of_real_parameter n k q J * z' aeval_sum_eq_zero_iff = 1 := (hz' aeval_sum_eq_zero_iff).trans (map_one σ)
  have h_loc_1336 := polynomial_witness_condition_holds ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (weighted_polynomial_index n k τ ρ) h_loc_21296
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

end w_arith.AllDegreesForm_1.LieFactorIsomorphism
