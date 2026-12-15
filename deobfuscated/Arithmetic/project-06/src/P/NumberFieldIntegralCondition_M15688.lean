import P.WeierstrassLevelStructure_M40062

namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement_1.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem number_field_integral_condition_1 : uniform_integrality_condition_1 := by
  intro B hT hD h_arg_14038 δ K _ _ i G H exists_weighted_homogeneous_monic_relation h_loc_13721 hH P hP j
  obtain ⟨h0, hmono, has_independent_restrictions, habs, hmul⟩ := hT K
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (δ + 2) ^ 216 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (δ + 2) ^ 6 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = q * (S + 1) := ⟨_, rfl⟩
  have h_loc_20923 : diagonal_growth_bound_3 B δ = 4 * C := by
    simp only [diagonal_growth_bound_3]
    rw [← hS, ← hq, hC, mul_assoc]
  have hpq : p ≤ q := by rw [hp, hq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have tangent_size_one_of_height_axioms : 1 ≤ q := by rw [hq]; exact Nat.one_le_pow _ _ (by omega)
  have integral_finset : 1 ≤ C := by rw [hC]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hpS : p * S ≤ C := by rw [hC]; exact Nat.mul_le_mul hpq (Nat.le_succ S)
  have hx : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
  have shifted_commutator_sandwich_eq_zero : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have mul_106 : ((δ : ℝ) + 2) ^ 210 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 6 := one_le_pow₀ hx
  have scaled_product_le_scaled_sq : ((δ : ℝ) + 2) ^ 6 * ((δ : ℝ) + 2) ^ 210 = ((δ : ℝ) + 2) ^ 216 := by rw [← pow_add]
  have connected_invariant_open_comparison : (q : ℝ) = ((δ : ℝ) + 2) ^ 216 := by rw [hq, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have card_orthogonal_set_le : (p : ℝ) = ((δ : ℝ) + 2) ^ 6 := by rw [hp, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  obtain ⟨N, hN, G', α, β, lam, hlo_122, h_diff_78, h_mem_1423⟩ := hD δ K i G H exists_weighted_homogeneous_monic_relation h_loc_13721 hH
  have exists_ad_nilpotent_eigenvector_of_row_pairings := h_mem_1423 P hP j
  rw [h_loc_20923]
  generalize ((δ : ℝ) + 2) ^ 6 = a at *
  generalize ((δ : ℝ) + 2) ^ 210 = c at *
  generalize ((δ : ℝ) + 2) ^ 216 = e at *
  clear hp hq
  have h_ne_zero_173 : 0 ≤ H := (ht_nonneg_of_number_field _).trans (hH 0)
  have hL : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_natCast_nonneg _
  have hE : 0 ≤ logarithmic_field_height K := add_nonneg (by linarith) (by linarith)
  have hCE : (C : ℝ) * logarithmic_field_height K ≤ recursive_complexity_bound C K := by simpa [logarithmic_field_height] using habs C 1 integral_finset
  have h_le_350 : (C : ℝ) ≤ recursive_complexity_bound C K := has_independent_restrictions C
  have h4 : (4 : ℝ) * recursive_complexity_bound C K ≤ recursive_complexity_bound (4 * C) K := by exact_mod_cast hmul C 4
  have h_loc_22351 : ((4 * C : ℕ) : ℝ) = 4 * (C : ℝ) := by push_cast; ring
  rw [h_loc_22351]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have projective_scalar_extension : (C : ℝ) = e * (S + 1) := by rw [hC, ← connected_invariant_open_comparison]; push_cast; ring
  have he1 : (1 : ℝ) ≤ e := by rw [← connected_invariant_open_comparison]; exact_mod_cast tangent_size_one_of_height_axioms
  have heC : e ≤ C := by rw [projective_scalar_extension]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h_loc_15655 : (C : ℝ) * H ≤ 4 * C * H := by
    have : 0 ≤ (C : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_173
    linarith
  rcases exists_ad_nilpotent_eigenvector_of_row_pairings with h_loc_18716 | ⟨s, t, hst, h_loc_11712⟩
  · have a1 : c * H ≤ C * H := mul_le_mul_of_nonneg_right (mul_106.trans heC) h_ne_zero_173
    have a2 : c * logarithmic_field_height K ≤ C * logarithmic_field_height K := mul_le_mul_of_nonneg_right (mul_106.trans heC) hE
    have a3 : c * (H + logarithmic_field_height K) = c * H + c * logarithmic_field_height K := by ring
    linarith
  have h_loc_16547 := h_arg_14038 (28 * δ ^ 9) N K G' α β lam hlo_122 s t hst
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = B (28 * δ ^ 9) N := ⟨_, rfl⟩
  rw [← hb] at h_loc_16547
  have h_le_3715 : b ≤ S := by
    rw [hb, hS]
    exact Finset.single_le_sum (f := fun N => B (28 * δ ^ 9) N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have h_loc_11154 : (b : ℝ) ≤ S := by exact_mod_cast h_le_3715
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have he0 : (0 : ℝ) ≤ e := by linarith
  have h_le_6266 : (b : ℝ) * local_polynomial_height G' α β lam ≤ b * (c * (H + logarithmic_field_height K)) := mul_le_mul_of_nonneg_left h_diff_78 analytic_polynomial_condition_of_special_linear
  have hP1 : a * (H + 1 + AbcStatement_1.ht t) ≤ a * (H + 1 + (b * (c * (H + logarithmic_field_height K)) + recursive_complexity_bound b K)) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : a * (H + 1 + (b * (c * (H + logarithmic_field_height K)) + recursive_complexity_bound b K)) =
      (a + e * b) * H + a + e * b * logarithmic_field_height K + a * recursive_complexity_bound b K := by rw [← scaled_product_le_scaled_sq]; ring
  have h_loc_19195 : e * b ≤ e * S := mul_le_mul_of_nonneg_left h_loc_11154 he0
  have bra_100 : e * S + e ≤ C := by rw [projective_scalar_extension]; linarith
  have packing_polynomial_bound : (a + e * b) * H ≤ C * H := mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_173
  have t1 : a ≤ recursive_complexity_bound C K := by linarith
  have matrix_submodule_bound_combined : e * b * logarithmic_field_height K ≤ recursive_complexity_bound C K :=
    (mul_le_mul_of_nonneg_right (by linarith : e * b ≤ C) hE).trans hCE
  have t2 : a * recursive_complexity_bound b K ≤ recursive_complexity_bound C K := by
    have e1 : a * recursive_complexity_bound b K ≤ a * recursive_complexity_bound S K := mul_le_mul_of_nonneg_left (hmono b S h_le_3715) ha0
    have e2 : (p : ℝ) * recursive_complexity_bound S K ≤ recursive_complexity_bound (p * S) K := hmul S p
    have spe_100 := hmono _ _ hpS
    rw [card_orthogonal_set_le] at e2
    linarith
  linarith

end w_arith.AllDegreesForm_1
