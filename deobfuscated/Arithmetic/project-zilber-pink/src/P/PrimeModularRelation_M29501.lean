import P.PrimeResidueConditionHolds_M00409
import P.ExistsDiscriminantLogBound_M87647

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.FlatUltrafilterModel
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

theorem prime_reduction_condition_holds_1 : prime_reduction_condition_10 := by
  intro n σ _ _ α γ eva_108 a ha k p _ _ W η Λ 𝒥 l hK hη complex_coordinates hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, h_loc_18941, parts⟩ := ResidueIntegration_1.exists_equalized_weight_vectors eva_108 ha
  have dep : ∀ (l : Λ) m, norm_kronecker_eq_mul (fun j => ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a (α, l, j)) (m + 1) ≤
      norm_kronecker_eq_mul (fun j => ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a (γ, l, j)) m := fun l m => by
    rw [ResidueIntegration_1.kronecker_norm_low_eq_mul, ResidueIntegration_1.kronecker_norm_low_eq_mul]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, tendsto_centered_value_log 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (ResidueIntegration_1.exists_branched_fibers_and_pullback E α γ (reduce_mod_prime (N v))) (ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := ResidueIntegration_1.exists_residue_digit_decomposition_1 (N v)
    simpa only [one_mul, ResidueIntegration_1.exp_indicator_eq_sub_shift] using ResidueIntegration_1.combination_update_unit hE eva_108 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := ResidueIntegration_1.exists_common_number_field hs
  simp only [label]
  rw [ResidueIntegration_1.exp_indicator_eq_sub_shift, ResidueIntegration_1.exp_indicator_eq_sub_shift, ResidueIntegration_1.combination_update_unit hE eva_108 𝒥 hβ hχ dep, ResidueIntegration_1.square_comb_eq_gram 𝒥 hE, h_loc_18941,
    ResidueIntegration_1.second_coordinate_reindex hN fun t => 𝒥.comb (ResidueIntegration_1.exists_branched_fibers_and_pullback E α γ t) (ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := ResidueIntegration_1.moment_bound_of_distinct 𝒥 hE eva_108 hK hη complex_coordinates hl (b := ResidueIntegration_1.eventually_transfer_to_alg_closed_fields η Λ b)
    (fun l m => by simp only [ResidueIntegration_1.field_tower_derivation_property_of_uniformity, ResidueIntegration_1.kronecker_norm_low_eq_mul, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (ResidueIntegration_1.coordinate_cost_le_sum (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    ResidueIntegration_1.weighted_transfer_sum_bound 𝒥 (ResidueIntegration_1.uniformization_projective_transform hE eva_108 t) hη complex_coordinates hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, PrimeLocalAnalysis.lo η x ^ 2 * PrimeLocalAnalysis.det_scaled_evaluations_eq_smul η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (ResidueIntegration_1.linear_coeff_bound_nonneg hη complex_coordinates)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := ResidueIntegration_1.exists_discriminant_log_bound (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (ResidueIntegration_1.card_mul_bound_nonneg hη complex_coordinates hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

theorem quadratic_approximation_estimate (n k t J lam L exists_integral_lift_of_integer card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (blo_104 : 20 ≤ J)
    (h_le_3556 : t ^ 7 ≤ J) (hL : 0 ≤ L) (h_le_352 : L ≤ lam)
    (h_le_4696 : |exists_integral_lift_of_integer - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (matrix_comparison_of_local_data : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * exists_integral_lift_of_integer) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * exists_integral_lift_of_integer) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have complex_block_matrix : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have eta_pos : 0 ≤ t⁻¹ ^ 2 := by positivity
  have h_le_2666 : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL h_le_352 2
  rw [abs_le] at h_le_4696
  have h_le_7100 : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right h_le_2666 (sq_nonneg L)
  have derivation_compatibility_transform : 0 ≤ exists_integral_lift_of_integer := by nlinarith [sq_nonneg L]
  have h_le_6934 : exists_integral_lift_of_integer ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have first_variable_not_mem_ideal : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have integral_finset : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) integral_finset 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with h_loc_22225
  have entry_condition : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX first_variable_not_mem_ideal (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have h_loc_1075 : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) blo_104 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have spe_100 : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right h_le_3556 (sq_nonneg J)
      nlinarith
    have finite_prime_condition_of_max_valuation_diff : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have exists_preimage_of_mem_degree_zero : 0 ≤ n * lam ^ 2 := by positivity
  have h_loc_24719 : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [h_loc_22225]; ring
  have complex_growth_condition : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have adjoint_translation_formula : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left complex_growth_condition exists_preimage_of_mem_degree_zero
  have T1 : t⁻¹ ^ 2 * (n * exists_integral_lift_of_integer) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_6934 hn) eta_pos
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have h_le_8018 : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg exists_preimage_of_mem_degree_zero (div_nonneg entry_condition P0.le)
  rw [h_loc_24719]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * exists_integral_lift_of_integer) := mul_nonneg eta_pos (mul_nonneg hn derivation_compatibility_transform)
    linarith
  · linarith

theorem prime_modular_relation_1 : lattice_bound_of_prime_reduction := by
  intro h_le_3236 A d n W
  have hB := W.contains_special_linear_2
  have hT := W.residue_weight_bounds_2
  have blo_104 : (0 : ℝ) ≤ W.J := by linarith [hB.scale_power_mul_succ_le]
  have hη := weight_pairing_bounds hT.fil_101
  obtain ⟨𝒥, h_arg_1708, -⟩ := hT.exists_nonsingular_derivative_matrix
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter (weight_pairing_of_twisted_conjugacy W.J) x ≤ ((scale_index_1 W.b W.J : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast pow_le_majorant)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k eva_108 ha hk
    obtain ⟨hc, h1, h2⟩ := prime_window_bounds_1 blo_104 hP
    obtain ⟨h_le_1955, hζ⟩ := h_arg_1708 P h1 h2
    have ultrafilter_prime_weight : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := h_le_3236 eva_108 a ha k (P : ℕ) (A.res P) (weight_pairing_of_twisted_conjugacy W.J) W.Λ (𝒥 P h1 h2) ((scale_index_1 W.b W.J : ℕ) : ℝ) h_le_1955 hη.1 hη.2
      hl ultrafilter_prime_weight
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.scale_power_mul_succ_le; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((scale_index_1 W.b W.J : ℕ) : ℝ) ^ 2 := by positivity
    have height_ratio_le : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((scale_index_1 W.b W.J : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((scale_index_1 W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.ultrafilter_residue_scale k (∑ q, (a q : ℝ)) = weight_pairing_of_twisted_conjugacy W.J * (n * exists_integral_lift_of_integer W.J W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((scale_index_1 W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl height_ratio_le) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ Real.log W.J := hB.two_le_order.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h_loc_14708 : (20 : ℝ) ≤ Real.log W.J := by linarith
    have h_le_3556 : Real.log W.J ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.twenty_le_exponent; omega)) hB.parameter_pow_le
    have hL : 0 < Real.log W.J ^ W.b := by positivity
    have hsq := weighted_sum_error_le (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * Real.log W.J ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := quadratic_approximation_estimate n k (Real.log W.J) W.J ((scale_index_1 W.b W.J : ℕ) : ℝ) (Real.log W.J ^ W.b) (exists_integral_lift_of_integer W.J W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) h_loc_14708 hB.scale_power_mul_succ_le h_le_3556 hL.le pow_le_majorant hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end w_arith.E.FlatUltrafilterModel
