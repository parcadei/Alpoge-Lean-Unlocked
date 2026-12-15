import P.RationalCoordinatesOfBihomogeneous_M04913
import P.PrimePowerWindowIterateBound_M75430

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open NumberField Module w_arith.V
open w_arith.V.EffectiveForm_1 (Num_100 Lift)
open w_arith.V.is_adapted_family (TwistedHolomorphicRepresentation)
open w_arith.V.EffectiveForm_1.FiniteIndexData.AuxiliaryPolynomialBounds_1 (multiindex_of_degree card_polynomial_index_space_le)
open w_arith.Variants_1.residue_model_polynomial_vector_condition.FiniteIndexData.multivariate_field_equation (prime_power_window_iterate_bound prime_power_window_iterate_bound_1 add_le_iterate_of_max_le iterate_bound_of_succ_le iterate_window_comparison le_prime_power_window_iterate)
open w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1.ArithmeticSpecialization (rational_coordinates_of_bihomogeneous)
open Fintype (card)

set_option maxHeartbeats 800000 in
theorem finite_support_polynomial_bound : polynomial_criterion_of_finite_index_lift := by
  intro exists_bihomogeneous_coordinates cancel G G' hL wide algebra short bound γ α β σ _ _ _ _ den num e u n k a a' κ E g r hn hsize hden hnum
    hgr
  classical
  have hG : Num_100 G := hL.1
  have hg : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h
      norm_num at hgr
    · exact h
  have h_loc_23712 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  set μ := multiindex_of_degree σ κ with hμ
  obtain ⟨c₀, h_le_5016, hc₀⟩ := algebra g n k a a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  have h_lt_1086 : 0 < k' := by
    have := hG.add_two_le_majorant_1 (g + n + k + a + a' + κ + E + Γ)
    omega
  obtain ⟨ρ', h_arg_9856, h_loc_17569⟩ := wide (parameter_index_type α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn h_lt_1086
  set N := card (parameter_index_type α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k' with hN
  have eta_100 : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have transcendence_basis_specialization_step : k ≤ G^[0] g := by show k ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have h_le_710 : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have h_loc_24667 : card β ≤ G^[0] g := by show card β ≤ g; omega
  have h_le_7245 : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have exists_square_decomposition_of_quartic : 2 ≤ G^[2] g := le_prime_power_window_iterate hG 2
  have exi_119 : 3 ≤ G^[3] g := le_prime_power_window_iterate hG 3
  have exists_affine_fourth_power_repr : 4 ≤ G^[4] g := le_prime_power_window_iterate hG 4
  have lm : m ≤ G^[2] g := (card_polynomial_index_space_le σ κ).trans (add_le_iterate_of_max_le hG (prime_power_window_iterate_bound (l := 1) hG h_le_710 l1) h_le_7245)
  have lcs : cs ≤ G^[3] g := iterate_bound_of_succ_le hG lm
  have h_le_5787 : g + n + k + a + a' + κ + E ≤ G^[6] g :=
    prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 5) hG (prime_power_window_iterate_bound (l := 4) hG (prime_power_window_iterate_bound (l := 3) hG (prime_power_window_iterate_bound (l := 2) hG
      (prime_power_window_iterate_bound (l := 1) hG eta_100 ln) transcendence_basis_specialization_step) la) la') h_le_710) lE
  have h_le_5440 : c₀ ≤ G^[7] g := h_le_5016.trans (iterate_bound_of_succ_le hG h_le_5787)
  have h_le_4653 : c₀ * k ≤ G^[8] g := prime_power_window_iterate_bound_1 hG h_le_5440 transcendence_basis_specialization_step
  have has_lift : W ≤ G^[5] g := prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 4) hG (prime_power_window_iterate_bound_1 (l := 1) hG h_le_710 transcendence_basis_specialization_step) lcs) exists_square_decomposition_of_quartic
  have h_loc_15189 : Γ ≤ G^[11] g :=
    prime_power_window_iterate_bound_1 hG (prime_power_window_iterate_bound_1 (l := 3) hG exists_square_decomposition_of_quartic eta_100) (prime_power_window_iterate_bound (l := 10) hG (prime_power_window_iterate_bound (l := 9) hG h_le_4653
      (prime_power_window_iterate_bound_1 (l := 7) hG la' (prime_power_window_iterate_bound (l := 6) hG has_lift l1))) l1)
  have h_le_1399 : G g ≤ G^[1] g := iterate_bound_of_succ_le hG eta_100
  have matrix_power_complexity_eq : k + 1 ≤ G^[1] g := prime_power_window_iterate_bound hG transcendence_basis_specialization_step l1
  have h_le_1345 : G g * (k + 1) ≤ G^[2] g := prime_power_window_iterate_bound_1 hG h_le_1399 matrix_power_complexity_eq
  have lie_hom_of_commutator : h ≤ G^[5] g := prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 2) hG (prime_power_window_iterate_bound_1 (l := 1) hG eta_100 eta_100) eta_100) exists_affine_fourth_power_repr
  have h_le_3613 : W + cs ≤ G^[6] g := prime_power_window_iterate_bound hG has_lift lcs
  have h_loc_24946 : c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k + G g * (k + 1) + m * (W + cs) + m.factorial + h ≤
      G^[17] g :=
    prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 16) hG (prime_power_window_iterate_bound (l := 15) hG (prime_power_window_iterate_bound (l := 14) hG (prime_power_window_iterate_bound (l := 13) hG
      (prime_power_window_iterate_bound (l := 12) hG (prime_power_window_iterate_bound (l := 11) hG (prime_power_window_iterate_bound (l := 10) hG (prime_power_window_iterate_bound (l := 9) hG h_le_4653 exists_affine_fourth_power_repr)
        (prime_power_window_iterate_bound_1 (l := 3) hG lE h_le_1345)) (prime_power_window_iterate_bound_1 (l := 6) hG exists_square_decomposition_of_quartic has_lift)) lcs) transcendence_basis_specialization_step) h_le_1345)
      (prime_power_window_iterate_bound_1 (l := 7) hG lm h_le_3613)) (iterate_window_comparison (l := 3) hG lm)) lie_hom_of_commutator
  have h_loc_10834 : k' ≤ G^[18] g :=
    prime_power_window_iterate_bound hG (iterate_bound_of_succ_le (l := 13) hG (prime_power_window_iterate_bound (l := 12) hG h_le_5787 h_loc_15189)) h_loc_24946
  have h_le_7038 : card (parameter_index_type α β μ) = card α + card β + (3 + (m + m * (m * 2))) := by
    simp only [parameter_index_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]
  have h_mem_738 : card (β ⊕ Unit ⊕ μ × μ) = card β + (1 + m * m) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, hm]
  have h_le_392 : card (parameter_index_type α β μ) ≤ G^[7] g := by
    rw [h_le_7038]
    exact prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 1) hG lα h_loc_24667) (prime_power_window_iterate_bound (l := 6) hG exi_119 (prime_power_window_iterate_bound (l := 5) hG lm
      (prime_power_window_iterate_bound_1 (l := 4) hG lm (prime_power_window_iterate_bound_1 (l := 3) hG lm exists_square_decomposition_of_quartic))))
  have h_le_8435 : card (β ⊕ Unit ⊕ μ × μ) ≤ G^[5] g := by
    rw [h_mem_738]
    exact prime_power_window_iterate_bound hG h_loc_24667 (prime_power_window_iterate_bound (l := 4) hG l1 (prime_power_window_iterate_bound_1 (l := 3) hG lm lm))
  have height_one_prime_weight : N ≤ G^[19] g :=
    prime_power_window_iterate_bound hG (prime_power_window_iterate_bound (l := 10) hG (prime_power_window_iterate_bound (l := 9) hG (prime_power_window_iterate_bound (l := 8) hG h_le_392 h_le_8435) ln) exi_119) h_loc_10834
  have h_le_3540 : G N ≤ G^[20] g := iterate_bound_of_succ_le hG height_one_prime_weight
  have h_le_8186 : G h ≤ G^[6] g := iterate_bound_of_succ_le hG lie_hom_of_commutator
  have coefficient_norm_4 : 2 * g * (cs + 1) ≤ G' g := hL.le (prime_power_window_iterate_bound_1 (l := 5) hG (prime_power_window_iterate_bound_1 (l := 3) hG exists_square_decomposition_of_quartic eta_100) (prime_power_window_iterate_bound (l := 4) hG lcs l1))
    (by norm_num)
  have hL2 : G h * G N ≤ G' g := hL.le (prime_power_window_iterate_bound_1 (l := 21) hG h_le_8186 h_le_3540) (by norm_num)
  have h_le_2057 : 1 ≤ G h := (hG.add_two_le_majorant_1 h).trans' (by omega)
  have h_loc_20270 : (0 : ℝ) ≤ G N := Nat.cast_nonneg _
  have h_lt_1294 : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos h_loc_20270 (not_lt.1 hle)
    linarith
  have h_loc_8420 : (1 : ℝ) ≤ G h := by exact_mod_cast h_le_2057
  have h_loc_16084 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have h_lt_505 : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos h_lt_1294 (by linarith))
  have h_le_5827 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_le_2802 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤ 1 / (2 * g * (cs + 1)))
      h_loc_16084.le
    rwa [one_div_mul_cancel h_loc_16084.ne'] at this
  have h_le_1549 : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h) (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have h_le_462 : ρ ≤ ρ' := by nlinarith
  have h_le_6531 : (1 : ℝ) ≤ G' g := by
    have : (2 * g * (cs + 1) : ℕ) ≤ G' g := coefficient_norm_4
    have h2 : (1 : ℝ) ≤ ((2 * g * (cs + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (Nat.mul_pos two_pos hg) (Nat.succ_pos cs))
    exact h2.trans (by exact_mod_cast this)
  have contains_special_linear_2 : G N ≤ G' g := (Nat.le_mul_of_pos_left _ (by omega)).trans hL2
  refine ⟨ρ, ?_, ?_⟩
  ·
    have h_ne_zero_454 : (0 : ℝ) ≤ G' g := by linarith
    rw [hρ, mul_min_of_nonneg _ _ h_ne_zero_454, mul_min_of_nonneg _ _ h_ne_zero_454]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ h_loc_16084, one_mul]
      exact_mod_cast coefficient_norm_4
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * G N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left h_arg_9856 (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' h_loc_15676 h_loc_5765
  have h_loc_16021 : 0 ≤ J := by
    have h1 := ((exists_bihomogeneous_coordinates F).2 (G' g)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.local_log_height)) h_lt_505.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, co_mul_vec_eq_map_of_real_mul_vec, exi_115⟩ := rational_coordinates_of_bihomogeneous exists_bihomogeneous_coordinates cancel hG bound short den num e u n k a a' κ E g c₀ W Γ
    k' (G' g) (1 / g) ρ ρ' hn hg hden hnum (by omega) (by omega) hc₀ rfl rfl le_rfl h_loc_17569 (by exact_mod_cast h_le_6531)
    contains_special_linear_2 h_lt_505 h_le_5827 h_le_2802 h_le_1549 h_le_462 hr₀ F J γ' c z τ M hP hγ' h_loc_15676 h_loc_5765
  exact ⟨H, hH, hhom, fun i => (co_mul_vec_eq_map_of_real_mul_vec i).trans (mul_le_mul_of_nonneg_right hr₀r h_loc_16021), exi_115⟩

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
