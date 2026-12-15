import P.FlatUltrafilterModel_M36416
import P.FiniteSumRealBound_M53846

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeSums.FlatUltrafilterModel
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

theorem prime_residue_condition_holds_16 : prime_residue_condition_3 := by
  intro A d n W j z hz hz'
  have hB := W.contains_special_linear_2
  have h_le_6587 : (20 : ℝ) ≤ W.t := by
    have := hB.parameter_bounds_1.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : W.t ^ 2 = W.t * W.t := sq _
  have h_le_350 := mul_le_mul_of_nonneg_right hB.parameter_bounds_1.1 (by linarith : (0 : ℝ) ≤ W.t)
  have hC : (W.C : ℝ) * W.t ≤ z := by linarith
  have h_loc_16021 : (0 : ℝ) ≤ W.J := by linarith [hB.twenty_le_index]
  have h_loc_8439 : 0 ≤ z := by nlinarith
  exact W.residue_weight_bounds_2.exists_bounded_filtration_of_box_bounds W.hA j hC hz' (PrimeLocalAnalysis.exp_satisfies_measure_bound h_loc_16021 h_loc_8439 0)

theorem sixteen_mul_pow_le {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have h_lt_382 : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right h_lt_382 (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb

theorem integral_lift_bounds {t : ℝ} {b : ℕ} {Λ : Finset ℝ} (ht : 0 ≤ t) (hη : 0 < weight_pairing_of_twisted_conjugacy t ∧ weight_pairing_of_twisted_conjugacy t < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter (weight_pairing_of_twisted_conjugacy t) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ exists_integral_lift_of_integer t Λ ∧ exists_integral_lift_of_integer t Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨hlt_103, h_le_3447⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l ∧ PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy t) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold PrimeLocalAnalysis.specialize_at_vanishing_parameter at h1
    unfold PrimeLocalAnalysis.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have h_loc_18223 : 0 ≤ PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy t) ∧ PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy t) ≤ 1 := by
    unfold PrimeLocalAnalysis.det_scaled_evaluations_eq_smul
    have hpos : 0 < 1 - weight_pairing_of_twisted_conjugacy t / 4 := by linarith
    have hr1 : 1 ≤ (1 + weight_pairing_of_twisted_conjugacy t / 2) / (1 - weight_pairing_of_twisted_conjugacy t / 4) := by
      rw [one_le_div hpos]; linarith
    have rea_104 : (1 + weight_pairing_of_twisted_conjugacy t / 2) / (1 - weight_pairing_of_twisted_conjugacy t / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + weight_pairing_of_twisted_conjugacy t / 2) / (1 - weight_pairing_of_twisted_conjugacy t / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) h_loc_18223.1, ?_⟩
  calc exists_integral_lift_of_integer t Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) h_loc_18223.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

theorem power_coefficient_estimate {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (blo_104 : 20 ≤ J) (h_loc_8439 : 0 ≤ z)
    (hz : z ≤ 2 * J) (h_loc_8506 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (h_lt_457 : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h_loc_102 : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h_loc_102
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ h_loc_8506 (by positivity)
  have spe_100 := mul_le_mul e2 hz h_loc_8439 (by positivity)
  have finite_prime_condition_of_max_valuation_diff : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left h_lt_457 (by positivity)
  have integral_polynomial_hypothesis_of_aux_conditions : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have eval_zero_combination_eq_sq : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions) (by positivity)
  have ist_101 : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have ite_101 : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_right (sixteen_mul_pow_le ht hpb (2 * b + 3) (by omega)) h_loc_16021
  have mul_106 := mul_le_mul_of_nonneg_right (sixteen_mul_pow_le ht hpb (b + 2) (by omega)) h_loc_16021
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := sixteen_mul_pow_le ht hpb (2 * b + 14) (by omega)
  have h_le_2654 : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith

theorem card_large_values_mul_le (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (prime_interval_estimate.half_le_log_prime P.2) (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h

theorem quartic_bound_of_inverse_sq {c J : ℝ} (blo_104 : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring

theorem prime_pow_div_exp_le_inverse_pow {J t z : ℝ} {n p : ℕ} (blo_104 : 20 ≤ J) (exh_100 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t)
    (hz : t ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have h_loc_16021 : 0 < J := by linarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_loc_23716 : Real.exp (Real.log J) = J := Real.exp_log h_loc_16021
  have h_mem_1963 : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have h_le_5821 : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) h_le_5821 n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, h_loc_23716]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ t * t :=
            mul_le_mul (by linarith) exh_100 (Real.log_nonneg (by linarith)) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)

theorem sqrt_power_sum_le {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have exc_101 : 0 < t := by linarith
  have h_le_8493 : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have scaled_product_le_scaled_sq := sixteen_mul_pow_le ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have blo_104 : 1 ≤ J := by linarith
  have h_le_2654 : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have h_le_7972 : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [h_le_8493]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

open Classical in
theorem prime_modular_bound : analytic_bound_of_prime_residue := by
  intro residue_constant_3 A d n W j z hz hz'
  obtain ⟨y, reduction_of_canonical_height_hypotheses, err, ⟨fin, scaled_pair_sum⟩, sl⟩ := residue_constant_3 W j z hz hz'
  have hB := W.contains_special_linear_2
  simp only [FlatUltrafilterModel.residue_constant_3, FlatUltrafilterModel.prime_residue_constant_1, FlatUltrafilterModel.residue_constant, FlatUltrafilterModel.prime_power_level]
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_loc_14708 : (20 : ℝ) ≤ W.t := by linarith [hB.parameter_bounds_1.2.1]
  have h_loc_16021 : 0 < W.J := by linarith [hB.twenty_le_index]
  have h_loc_8439 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ exists_integral_lift_of_integer W.t W.Λ ∧ exists_integral_lift_of_integer W.t W.Λ ≤ 2 * W.t ^ 2 * W.t ^ (2 * W.b) :=
    integral_lift_bounds (by linarith) (weight_pairing_bounds W.residue_weight_bounds_2.fil_101) W.residue_weight_bounds_2.mem W.residue_weight_bounds_2.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ W.t := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.parameter_bounds_1.2.1]
  have hH := power_coefficient_estimate h_loc_14708 hB.twenty_le_base hB.twenty_le_index h_loc_8439 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.parameter_bounds_1.2.2
    hB.pow_le_budget hB.scale_pow_le_3
  have hD := d.degree_nonneg_of_rank_zero fin
  have hsum : ∑ P ∈ ExplicitBounds_1.prime_window_1 W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (ExplicitBounds_1.prime_window_1 W.J)]
  have hM2 := quartic_bound_of_inverse_sq h_loc_16021 (card_large_values_mul_le (ExplicitBounds_1.prime_window_1 W.J) err sl.error_bound_nonneg (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((ExplicitBounds_1.prime_window_1 W.J).filter fun P : Nat.Primes => P.1 ∈ reduction_of_canonical_height_hypotheses).card : ℝ) ≤ reduction_of_canonical_height_hypotheses.card := by
    have hsub : ((ExplicitBounds_1.prime_window_1 W.J).filter fun P : Nat.Primes => P.1 ∈ reduction_of_canonical_height_hypotheses).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        reduction_of_canonical_height_hypotheses := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (ExplicitBounds_1.prime_window_1 W.J).filter fun P => P.1 ∈ reduction_of_canonical_height_hypotheses ∨ W.J⁻¹ ^ 2 < err P, fin, scaled_pair_sum, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have bracket_quadratic_form_le : W.t ^ W.b * W.t ^ W.C = W.t ^ (W.b + W.C) := by ring
    have definable_formula_exists_arrays : (W.t ^ (W.b + 5)) ^ 2 = W.t ^ (2 * W.b + 10) := by ring
    rw [bracket_quadratic_form_le, definable_formula_exists_arrays] at h0
    exact h0
  · have hsub : ((ExplicitBounds_1.prime_window_1 W.J).filter fun P => P.1 ∈ reduction_of_canonical_height_hypotheses ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((ExplicitBounds_1.prime_window_1 W.J).filter fun P : Nat.Primes => P.1 ∈ reduction_of_canonical_height_hypotheses) ∪ ((ExplicitBounds_1.prime_window_1 W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((ExplicitBounds_1.prime_window_1 W.J).filter fun P => P.1 ∈ reduction_of_canonical_height_hypotheses ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((ExplicitBounds_1.prime_window_1 W.J).filter fun P : Nat.Primes => P.1 ∈ reduction_of_canonical_height_hypotheses).card : ℝ) +
          (((ExplicitBounds_1.prime_window_1 W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.card_le_inverse_cube]
  · intro P hP h_loc_24806
    have hnot : ¬ (P.1 ∈ reduction_of_canonical_height_hypotheses ∨ W.J⁻¹ ^ 2 < err P) := fun h => h_loc_24806 (Finset.mem_filter.2 ⟨hP, h⟩)
    push_neg at hnot
    have h_mem_2304 := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
    have h1 : W.J ^ 10 ≤ ((P : ℕ) : ℝ) := Nat.ceil_le.1 h_mem_2304.1
    have h2 : ((P : ℕ) : ℝ) ≤ 2 * W.J ^ 10 := (Nat.le_floor_iff (by positivity)).1 h_mem_2304.2
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, h_loc_22855, h_loc_16582⟩ := residue_count_le_exp_div z ((P : ℕ) ^ n)
    have h_loc_11213 := (h_loc_16582 h_loc_8439).trans (prime_pow_div_exp_le_inverse_pow hB.twenty_le_index hB.derivation_bound_of_gauss_valuation hB.parameter_bounds_1.2.1 hz h2)
    refine ⟨E, by unfold ExplicitBounds_1.modular_event_bound; exact ⟨h_loc_22855, h_loc_11213⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E h_loc_22855 h_loc_11213).trans
      (sqrt_power_sum_le h_loc_14708 hB.twenty_le_base hB.scale_pow_le_3 (sl.error_bound_nonneg P) hnot.2)

end w_arith.E.PrimeSums.FlatUltrafilterModel
