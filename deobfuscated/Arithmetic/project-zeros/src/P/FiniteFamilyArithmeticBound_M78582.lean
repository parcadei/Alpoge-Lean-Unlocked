module

public import P.GaloisSupportBounds_M50414

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open com_125 com_125.Field.Quantitative_1

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem finite_family_arithmetic_bound {ι β : Type} [Fintype ι] [Fintype β]
    (a dot_product_ad_eq eval_eq_zero_of_aeval_eq_zero_of_indep signed_level_action_growth_bounds W n e c : ι → ℝ) (pf em ms : β → ℝ)
    {AuxiliaryHypotheses G T lq extension_set_of_finset hx CC finite_size_condition_1 β₀ indexed_substitution_condition h_arg_4500 Mf E finite_encoding_bound J : ℝ}
    (hFc : 0 < AuxiliaryHypotheses) (hG : 1 ≤ G) (hhx : 0 < hx) (h_loc_12429 : 0 ≤ CC) (hCB : 0 ≤ finite_size_condition_1)
    (h_ne_zero_1056 : 0 ≤ β₀) (h_le_1699 : β₀ ≤ 1)
    (ha : ∀ k, 0 ≤ a k) (h_cont_126 : ∀ k, 0 ≤ dot_product_ad_eq k) (hbc : ∀ k, 0 ≤ eval_eq_zero_of_aeval_eq_zero_of_indep k) (hn : ∀ k, 0 ≤ n k)
    (he : ∀ k, 0 ≤ e k) (hc : ∀ k, 0 ≤ c k)
    (h_arg_3206 : ∀ k, a k * dot_product_ad_eq k ≤ AuxiliaryHypotheses ^ 2) (h_arg_10517 : ∀ k, eval_eq_zero_of_aeval_eq_zero_of_indep k ≤ finite_size_condition_1 * dot_product_ad_eq k)
    (hML : ∀ k, signed_level_action_growth_bounds k ≤ hx * e k)
    (h_loc_24806 : ∑ b, pf b = AuxiliaryHypotheses ^ 2 * indexed_substitution_condition) (hS : ∑ k, a k * (signed_level_action_growth_bounds k * W k) = hx * ∑ b, em b)
    (h_arg_11389 : ∑ b, em b = AuxiliaryHypotheses ^ 2 * h_arg_4500 + E) (hE : E ≤ ∑ k, a k * eval_eq_zero_of_aeval_eq_zero_of_indep k * n k * β₀ * e k * G)
    (h_loc_9518 : ∑ b, em b * ms b ≤
      AuxiliaryHypotheses ^ 2 * (h_arg_4500 * Mf) + ∑ k, a k * (dot_product_ad_eq k + G ^ 2 * eval_eq_zero_of_aeval_eq_zero_of_indep k) * n k ^ 2 * β₀ ^ 2 * e k)
    (h_le_7064 : finite_encoding_bound = ∑ k, a k * (dot_product_ad_eq k + eval_eq_zero_of_aeval_eq_zero_of_indep k) * (n k ^ 2 * e k))
    (hle_105 : ∑ b, pf b ≤
      (∑ k, a k * (signed_level_action_growth_bounds k * W k * lq + dot_product_ad_eq k * signed_level_action_growth_bounds k * n k ^ 2 * c k) + extension_set_of_finset) / hx -
        lq * ∑ b, em b + ∑ b, (em b * ms b / G + T ^ 2 * em b) + CC * finite_encoding_bound + J) :
    indexed_substitution_condition ≤ h_arg_4500 * Mf / G + T ^ 2 * h_arg_4500 +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + finite_size_condition_1) * (CC + G ^ 2)) + G * finite_size_condition_1 * T ^ 2 * n k * e k) +
      (extension_set_of_finset / hx + J) / AuxiliaryHypotheses ^ 2 := by
  have hne_106 : 0 < G := by linarith
  have dimension_eq_1 : 0 < AuxiliaryHypotheses ^ 2 := by positivity
  have h_ne_zero_740 : hx ≠ 0 := hhx.ne'
  have hN : ∑ k, a k * (signed_level_action_growth_bounds k * W k * lq + dot_product_ad_eq k * signed_level_action_growth_bounds k * n k ^ 2 * c k) =
      lq * ∑ k, a k * (signed_level_action_growth_bounds k * W k) + ∑ k, a k * dot_product_ad_eq k * signed_level_action_growth_bounds k * n k ^ 2 * c k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h_loc_16477 : (∑ k, a k * (signed_level_action_growth_bounds k * W k * lq + dot_product_ad_eq k * signed_level_action_growth_bounds k * n k ^ 2 * c k) + extension_set_of_finset) / hx -
      lq * ∑ b, em b = (∑ k, a k * dot_product_ad_eq k * signed_level_action_growth_bounds k * n k ^ 2 * c k) / hx + extension_set_of_finset / hx := by
    rw [hN, hS]
    field_simp
    ring
  have hsplit : ∑ b, (em b * ms b / G + T ^ 2 * em b) =
      (∑ b, em b * ms b) / G + T ^ 2 * ∑ b, em b := by
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  have habc : ∀ k, a k * eval_eq_zero_of_aeval_eq_zero_of_indep k ≤ finite_size_condition_1 * AuxiliaryHypotheses ^ 2 := fun k => by
    linarith [mul_le_mul_of_nonneg_left (h_arg_10517 k) (ha k), mul_le_mul_of_nonneg_left (h_arg_3206 k) hCB]
  have hP : ∀ k, 0 ≤ n k ^ 2 * e k := fun k => mul_nonneg (pow_nonneg (hn k) 2) (he k)
  have hR : (∑ k, a k * dot_product_ad_eq k * signed_level_action_growth_bounds k * n k ^ 2 * c k) / hx ≤ AuxiliaryHypotheses ^ 2 * ∑ k, n k ^ 2 * e k * c k := by
    rw [div_le_iff₀ hhx, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : 0 ≤ a k * dot_product_ad_eq k := mul_nonneg (ha k) (h_cont_126 k)
    have h2 : 0 ≤ n k ^ 2 * c k := mul_nonneg (pow_nonneg (hn k) 2) (hc k)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hML k) h1) h2
    have h4 := mul_le_mul_of_nonneg_right (h_arg_3206 k) (mul_nonneg (mul_nonneg hhx.le (he k)) h2)
    linarith [h3, h4]
  have lift_compatibility_1 : 1 + G ^ 2 * finite_size_condition_1 ≤ (1 + finite_size_condition_1) * G ^ 2 * G := by
    have g2 : 1 ≤ G ^ 2 := by nlinarith
    have lift_compatibility_of_intertwining : G ^ 2 ≤ G ^ 2 * G := le_mul_of_one_le_right (by positivity) hG
    linarith [mul_le_mul_of_nonneg_left lift_compatibility_of_intertwining hCB]
  have h_le_991 : (∑ k, a k * (dot_product_ad_eq k + G ^ 2 * eval_eq_zero_of_aeval_eq_zero_of_indep k) * n k ^ 2 * β₀ ^ 2 * e k) / G ≤
      AuxiliaryHypotheses ^ 2 * ∑ k, (1 + finite_size_condition_1) * G ^ 2 * (n k ^ 2 * e k) := by
    rw [div_le_iff₀ hne_106, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hX : a k * (dot_product_ad_eq k + G ^ 2 * eval_eq_zero_of_aeval_eq_zero_of_indep k) ≤ AuxiliaryHypotheses ^ 2 * (1 + G ^ 2 * finite_size_condition_1) := by
      linarith [h_arg_3206 k, mul_le_mul_of_nonneg_left (habc k) (sq_nonneg G)]
    have h_loc_24386 : 0 ≤ a k * (dot_product_ad_eq k + G ^ 2 * eval_eq_zero_of_aeval_eq_zero_of_indep k) :=
      mul_nonneg (ha k) (add_nonneg (h_cont_126 k) (mul_nonneg (sq_nonneg G) (hbc k)))
    have h_loc_2926 : β₀ ^ 2 ≤ 1 := by nlinarith
    have s1 := mul_le_mul_of_nonneg_left h_loc_2926 (mul_nonneg h_loc_24386 (hP k))
    have s2 := mul_le_mul_of_nonneg_right hX (hP k)
    have mul_vec_eq_zero_of_det_ne_zero := mul_le_mul_of_nonneg_left lift_compatibility_1 (mul_nonneg dimension_eq_1.le (hP k))
    linarith [s1, s2, mul_vec_eq_zero_of_det_ne_zero]
  have hle_121 : T ^ 2 * E ≤ AuxiliaryHypotheses ^ 2 * ∑ k, G * finite_size_condition_1 * T ^ 2 * n k * e k := by
    refine (mul_le_mul_of_nonneg_left hE (sq_nonneg T)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQ : 0 ≤ T ^ 2 * n k * e k * G :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg T) (hn k)) (he k)) hne_106.le
    have q := mul_le_mul_of_nonneg_right (habc k) hQ
    have r := mul_le_mul_of_nonneg_left h_le_1699 (mul_nonneg (mul_nonneg (ha k) (hbc k)) hQ)
    linarith [q, r]
  have h_le_4238 : CC * finite_encoding_bound ≤ AuxiliaryHypotheses ^ 2 * ∑ k, CC * (1 + finite_size_condition_1) * (n k ^ 2 * e k) := by
    rw [h_le_7064, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hY : a k * (dot_product_ad_eq k + eval_eq_zero_of_aeval_eq_zero_of_indep k) ≤ AuxiliaryHypotheses ^ 2 * (1 + finite_size_condition_1) := by linarith [h_arg_3206 k, habc k]
    have := mul_le_mul_of_nonneg_right hY (mul_nonneg h_loc_12429 (hP k))
    linarith [this]
  have h_le_489 : (∑ b, em b * ms b) / G ≤ AuxiliaryHypotheses ^ 2 * (h_arg_4500 * Mf / G) +
      (∑ k, a k * (dot_product_ad_eq k + G ^ 2 * eval_eq_zero_of_aeval_eq_zero_of_indep k) * n k ^ 2 * β₀ ^ 2 * e k) / G := by
    calc (∑ b, em b * ms b) / G
        ≤ (AuxiliaryHypotheses ^ 2 * (h_arg_4500 * Mf) + ∑ k, a k * (dot_product_ad_eq k + G ^ 2 * eval_eq_zero_of_aeval_eq_zero_of_indep k) * n k ^ 2 * β₀ ^ 2 * e k) / G :=
          (div_le_div_iff_of_pos_right hne_106).mpr h_loc_9518
      _ = _ := by ring
  have hsum : ∑ k, n k ^ 2 * e k * c k + ∑ k, (1 + finite_size_condition_1) * G ^ 2 * (n k ^ 2 * e k) +
      ∑ k, G * finite_size_condition_1 * T ^ 2 * n k * e k + ∑ k, CC * (1 + finite_size_condition_1) * (n k ^ 2 * e k) =
      ∑ k, (n k ^ 2 * e k * (c k + (1 + finite_size_condition_1) * (CC + G ^ 2)) + G * finite_size_condition_1 * T ^ 2 * n k * e k) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h_loc_4651 := congrArg (fun s => AuxiliaryHypotheses ^ 2 * s) hsum
  have hl := hle_105
  rw [h_loc_16477, hsplit, h_arg_11389] at hl
  have h_loc_3471 : AuxiliaryHypotheses ^ 2 * indexed_substitution_condition ≤ AuxiliaryHypotheses ^ 2 * (h_arg_4500 * Mf / G + T ^ 2 * h_arg_4500 +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + finite_size_condition_1) * (CC + G ^ 2)) + G * finite_size_condition_1 * T ^ 2 * n k * e k)) +
      (extension_set_of_finset / hx + J) := by
    rw [← h_loc_24806]
    linarith [hl, hR, h_le_489, h_le_991, hle_121, h_le_4238, h_loc_4651]
  rw [← sub_le_iff_le_add', le_div_iff₀ dimension_eq_1]
  linarith [h_loc_3471]

theorem estimate_of_galois_support_bounds (D : IndexedGrowthParameters F) (e : ι → F) (he : Function.Injective e)
    (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {h_loc_4083 K0 K : ℕ} {η β₀ x h lq intermediate_field_matrix_condition_8 CC finite_size_condition_1 δ extension_set_of_finset : ℝ}
    (h_loc_2816 : GaloisSupportBounds D h_loc_4083 K0 η β₀) (hx : 1 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + h_loc_4083 ≤ K) (hh : 0 < h) (intermediate_field_matrix_2 : 0 ≤ intermediate_field_matrix_condition_8) (h_loc_12429 : 0 ≤ CC) (hCB : 0 ≤ finite_size_condition_1)
    (hδ : 0 ≤ δ) (hnum : ∀ k, 1 ≤ num k)
    (h_ne_zero_467 : ∀ k, D.Q (num k) * D.is_admissible_complex_vector (num k) ≤ Fintype.card F)
    (hB : ∀ k, (D.Int_101 (num k) : ℝ) ≤ finite_size_condition_1 * D.is_admissible_complex_vector (num k))
    (hle_105 : ∑ b, shifted_function_average (galois_prime_weight L) K0 (Real.log x)
             (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b) ≤
        (∑ k, (Fintype.card F * D.Q (num k) : ℕ) *
            (galois_scale_error h η K (start k) h_loc_4083 *
                (∑ ν : Fin (D.is_admissible_complex_vector (num k)) ⊕ Fin (D.Int_101 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
                  RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L (D.g (num k)) (D.g' (num k)) (scaled_pair_sum k) ν τ'))
                    η (num k) 0 h_loc_4083) * lq +
              D.is_admissible_complex_vector (num k) * galois_scale_error h η K (start k) h_loc_4083 * (num k : ℝ) ^ 2 *
                (intermediate_field_matrix_condition_8 * Real.log (num k) + δ * Real.log x)) + extension_set_of_finset) / (h * x) -
          lq * ∑ b, interval_log_integral (Real.log x)
            (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b) +
          ∑ b, (interval_log_integral (Real.log x)
              (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b) *
              paired_integrals_eq_diagonal (Real.log x)
                (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b) /
                Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * interval_log_integral (Real.log x)
              (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b)) +
          CC * ∑ n : growth_parameter_space D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) +
          Fintype.card (indexed_growth_space D num) / Real.sqrt x) :
    shifted_function_average (galois_prime_weight L) K0 (Real.log x) (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start) ≤
      interval_log_integral (Real.log x) (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start) *
          paired_integrals_eq_diagonal (Real.log x) (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start) / Fintype.card (L ≃ₐ[ℚ] L) +
        Real.log x ^ 2 * interval_log_integral (Real.log x) (galois_weight_function L D h_loc_4083 η scaled_pair_sum num start) +
        ∑ k, ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
            (intermediate_field_matrix_condition_8 * Real.log (num k) + δ * Real.log x +
              (1 + finite_size_condition_1) * (CC + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
          Fintype.card (L ≃ₐ[ℚ] L) * finite_size_condition_1 * Real.log x ^ 2 * num k *
            Real.exp (-((start k : ℝ) * η))) +
        (extension_set_of_finset / (h * x) + Fintype.card (indexed_growth_space D num) / Real.sqrt x) / (Fintype.card F : ℝ) ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hT : 0 ≤ Real.log x := (Real.log_pos hx).le
  have h_ne_zero_1056 : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h_loc_2816.inv_sq_pos.le) h_loc_2816.weight_sequence_bounds
  have hFc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hG : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨E, -, h_le_4664, h_loc_12885⟩ := exists_galois_error_bound L D e he scaled_pair_sum num start h_loc_2816 hT
  refine finite_family_arithmetic_bound
    (fun k => ((Fintype.card F * D.Q (num k) : ℕ) : ℝ)) (fun k => (D.is_admissible_complex_vector (num k) : ℝ))
    (fun k => (D.Int_101 (num k) : ℝ)) (fun k => galois_scale_error h η K (start k) h_loc_4083)
    (fun k => ∑ ν : Fin (D.is_admissible_complex_vector (num k)) ⊕ Fin (D.Int_101 (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
      RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L (D.g (num k)) (D.g' (num k)) (scaled_pair_sum k) ν τ')) η (num k) 0 h_loc_4083)
    (fun k => (num k : ℝ)) (fun k => Real.exp (-((start k : ℝ) * η)))
    (fun k => intermediate_field_matrix_condition_8 * Real.log (num k) + δ * Real.log x)
    (fun b => shifted_function_average (galois_prime_weight L) K0 (Real.log x) (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b))
    (fun b => interval_log_integral (Real.log x) (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b)) (fun b => paired_integrals_eq_diagonal (Real.log x) (galois_weight_function_1 L η (affine_difference_map D e num) (fun n => start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083) b))
    (E := E) hFc hG (mul_pos hh hxpos) h_loc_12429 hCB h_ne_zero_1056 h_loc_2816.beta_le_one
    (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _)
    (fun k => Nat.cast_nonneg _) (fun k => (Real.exp_pos _).le) ?_ ?_ hB ?_
    (sum_shifted_function_average L D e he scaled_pair_sum num start h_loc_2816 (galois_prime_weight L)) ?_ h_loc_12885 ?_ ?_ ?_ hle_105
  · intro k
    exact add_nonneg (mul_nonneg intermediate_field_matrix_2 (Real.log_nonneg (Nat.one_le_cast.mpr (hnum k))))
      (mul_nonneg hδ hT)
  · intro k
    have h1 : Fintype.card F * D.Q (num k) * D.is_admissible_complex_vector (num k) ≤ Fintype.card F ^ 2 := by
      rw [mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (h_ne_zero_467 k)
    exact_mod_cast h1
  · intro k
    unfold galois_scale_error
    have hxe : x = Real.exp ((K : ℝ) * η) := by rw [hK, Real.exp_log hxpos]
    rw [hxe, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hh.le
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h_loc_4083) h_loc_2816.inv_sq_pos.le]
  · rw [affine_difference_weight_estimate L D e scaled_pair_sum num start h_loc_2816 (T := Real.log x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw := fun (a : F) (r : Fin (D.Q (num k))) =>
      start_scale_bound L D scaled_pair_sum num start (h := h) h_loc_2816 hxpos hK hs k a r
    conv_rhs => rw [Finset.mul_sum]; enter [2, a]; rw [Finset.mul_sum]
    simp only [← hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · refine h_le_4664.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    push_cast
    ring
  · refine (sum_galois_log_integrals L D e he scaled_pair_sum num start h_loc_2816 hT).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · rw [centroid_index_bound D num start η]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition
