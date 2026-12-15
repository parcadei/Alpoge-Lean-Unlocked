import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace valuation_polynomial_condition_holds_3

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem compatible_correspondences_mul (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem lex_real_part_of_pair (x : ℝ) (k : ℤ) : eta_100 (mk x k) = x := by
  simp [eta_100, mk]

theorem mem_level_of_galois_compatibility (x : ℝ) (k : ℤ) : sum_109 (mk x k) = -k := by
  simp [sum_109, mk]

theorem mem_adjoin_root_of_map (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem exists_subobject_with_dyadic_bound (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem gauge_eq_exp_sq_dist : (1 : Γ) = mk 0 0 := rfl

theorem bounded_ratio_multiplier_one_eq_zero : eta_100 (1 : Γ) = 0 := by rw [gauge_eq_exp_sq_dist, lex_real_part_of_pair]

theorem val_131 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  obtain ⟨y, j, rfl⟩ := mem_adjoin_root_of_map b hb
  rw [compatible_correspondences_mul]; simp only [lex_real_part_of_pair]

theorem matrix_bounds_of_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [bounded_ratio_multiplier_one_eq_zero]
  | succ n ih => rw [pow_succ, val_131 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem log_multiplier_growth_bound {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  obtain ⟨y, j, rfl⟩ := mem_adjoin_root_of_map b hb
  rw [exists_subobject_with_dyadic_bound] at h; simp only [lex_real_part_of_pair]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem order_antitone_of_equal_weight_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : eta_100 a = eta_100 b) :
    sum_109 b ≤ sum_109 a := by
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  obtain ⟨y, j, rfl⟩ := mem_adjoin_root_of_map b hb
  rw [exists_subobject_with_dyadic_bound] at h; simp only [lex_real_part_of_pair, mem_level_of_galois_compatibility] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem lto_106 {a b : Γ} (hb : b ≠ 0) (h : eta_100 a < eta_100 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  obtain ⟨y, j, rfl⟩ := mem_adjoin_root_of_map b hb
  simp only [lex_real_part_of_pair] at h
  refine not_le.mp fun h' => ?_
  rw [exists_subobject_with_dyadic_bound] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem negative_of_coordinate_sum_zero {a : Γ} (ha : a ≠ 0) (h : a < 1) (finite_criterion_of_specialization : sum_109 a = 0) : eta_100 a < 0 := by
  obtain ⟨x, k, rfl⟩ := mem_adjoin_root_of_map a ha
  simp only [lex_real_part_of_pair]; simp only [mem_level_of_galois_compatibility] at finite_criterion_of_specialization
  have hk : k = 0 := by omega
  subst hk
  rw [gauge_eq_exp_sq_dist] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [exists_subobject_with_dyadic_bound] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem generic_fiber_relations_perm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Com_101 D u) (σ : Perm (Fin 4)) : Com_101 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_two_bounds {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) : S.wei_121 2 < 1 ∧ eta_100 (S.wei_121 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have eva_108 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.wei_121 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, negative_of_coordinate_sum_zero ((Valuation.ne_zero_iff _).mpr eva_108) h0 (S.sum_compl_eq_zero_1 2)⟩

theorem direction_weight_lt_one {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply lto_106 one_ne_zero
  rw [S.size, bounded_ratio_multiplier_one_eq_zero]; exact (valuation_two_bounds S).2

end valuation_polynomial_condition_holds_3

theorem valuation_polynomial_condition_holds_3 : valuation_polynomial_condition_21 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 h_diff_80 h_le_2504
  obtain ⟨_, h_loc_15387, h_arg_9446, h_arg_9993, h_arg_4667, _⟩ := hL
  simp only [wit_100, not_forall, not_lt, exists_prop] at h_le_2504
  obtain ⟨h_loc_2974, E, hE, hRE⟩ := h_le_2504
  have wed_100 : Com_101 D (u ∘ h_loc_2974) := valuation_polynomial_condition_holds_3.generic_fiber_relations_perm hu h_loc_2974
  obtain ⟨h0, exc_100⟩ := valuation_polynomial_condition_holds_3.valuation_two_bounds S
  have h_ne_zero_275 := h_loc_15387 K F D u hu S.wei_121 S.δ0 q0 h0 S.mul_vec_projection hF0
  have h_loc_15339 := ((h_arg_9993 K F D (u ∘ h_loc_2974) wed_100 S.wei_121 S.δ0 q0 h0 S.mul_vec_projection hF0).2 E hE).1
  have h_loc_16840 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (u ∘ h_loc_2974) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := h_ne_zero_275.2.1 h_loc_2974
  have h_loc_5482 : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ h_loc_2974) E = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := le_antisymm (h_loc_16840 ▸ h_loc_15339) hRE
  have hlo_118 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ≠ 0 := h_ne_zero_275.1
  have hy0 : S.wei_121 ((∏ i, (u ∘ h_loc_2974) i) ^ 2 * E ^ 7 / (u ∘ h_loc_2974) 0) ^ 7 = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := h_loc_5482
  have hy : (∏ i, (u ∘ h_loc_2974) i) ^ 2 * E ^ 7 / (u ∘ h_loc_2974) 0 ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hy0; exact hlo_118 hy0.symm
  have h_loc_1940 : E ≠ 0 := by rintro rfl; simp at hy
  unfold Sub
  refine ⟨fun d => sum_109 (S.w d (((∏ i, (u ∘ h_loc_2974) i) ^ 2 * E ^ 7 / (u ∘ h_loc_2974) 0) ^ 7)),
    S.fin _, fun d => ?_, (S.sum _).le⟩
  unfold finsum_over_fiber_eq_base_add_ite
  have hd := valuation_polynomial_condition_holds_3.direction_weight_lt_one S d
  have hSd := h_loc_15387 K F D u hu (S.w d) (S.δ d) (q d) hd (S.ap d) (h_diff_80 d)
  obtain ⟨σ', E', hσ', hle_121⟩ :=
    (h_arg_9993 K F D (u ∘ h_loc_2974) wed_100 (S.w d) (S.δ d) (q d) hd (S.ap d) (h_diff_80 d)).1 0
  have hN' := ((h_arg_9993 K F D ((u ∘ h_loc_2974) ∘ σ') (valuation_polynomial_condition_holds_3.generic_fiber_relations_perm wed_100 σ') (S.w d) (S.δ d)
    (q d) hd (S.ap d) (h_diff_80 d)).2 E' hle_121).1
  have h_loc_13445 : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) ((u ∘ h_loc_2974) ∘ σ') = arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
    have := hSd.2.1 (h_loc_2974 * σ')
    rwa [Equiv.Perm.coe_mul, ← Function.comp_assoc] at this
  have h_loc_20630 := h_arg_4667 K F D (u ∘ h_loc_2974) wed_100 S q0 q hB hF0 h_diff_80 d σ' E E' hσ' hE hle_121
  rw [h_loc_16840, ← h_loc_5482] at h_loc_20630
  simp only [exists_fixed_tripotent_of_idempotent, mul_div_right_comm _ (_ ^ 7), map_mul, map_pow] at h_loc_20630
  have h_le_923 : S.w d E' = S.w d E := by
    rcases eq_or_ne (E - E') 0 with h | h
    · rw [sub_eq_zero.mp h]
    have hc : S.wei_121 ((∏ i, (u ∘ h_loc_2974) i) ^ 2 / (u ∘ h_loc_2974) 0) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact div_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => wed_100.ne i))
        (wed_100.ne 0)
    set c := S.wei_121 ((∏ i, (u ∘ h_loc_2974) i) ^ 2 / (u ∘ h_loc_2974) 0) with h_arg_3144
    have ha : S.wei_121 E ≠ 0 := (Valuation.ne_zero_iff _).mpr h_loc_1940
    have hb : S.wei_121 (E - E') ≠ 0 := (Valuation.ne_zero_iff _).mpr h
    have ht : S.wei_121 2 ≠ 0 := fun h2 => by rw [h2] at exc_100; simp [eta_100] at exc_100
    have key := valuation_polynomial_condition_holds_3.log_multiplier_growth_bound (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ hb)))
      (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha)))) h_loc_20630
    rw [valuation_polynomial_condition_holds_3.matrix_bounds_of_pow (mul_ne_zero hc (pow_ne_zero _ hb)),
      valuation_polynomial_condition_holds_3.val_131 hc (pow_ne_zero _ hb), valuation_polynomial_condition_holds_3.matrix_bounds_of_pow hb,
      valuation_polynomial_condition_holds_3.val_131 (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha))),
      valuation_polynomial_condition_holds_3.matrix_bounds_of_pow ht, valuation_polynomial_condition_holds_3.matrix_bounds_of_pow (mul_ne_zero hc (pow_ne_zero _ ha)),
      valuation_polynomial_condition_holds_3.val_131 hc (pow_ne_zero _ ha), valuation_polynomial_condition_holds_3.matrix_bounds_of_pow ha] at key
    push_cast at key
    have hlt : S.w d (E' - E) < S.w d E := by
      apply valuation_polynomial_condition_holds_3.lto_106 ((Valuation.ne_zero_iff _).mpr h_loc_1940)
      rw [S.size, S.size, Valuation.map_sub_swap]; linarith
    have log_height_add_le_of_finrank_le := Valuation.map_add_eq_of_lt_left (S.w d) hlt
    have he : E + (E' - E) = E' := by ring
    rwa [he] at log_height_add_le_of_finrank_le
  have hp : ∏ i, ((u ∘ h_loc_2974) ∘ σ') i = ∏ i, (u ∘ h_loc_2974) i := Equiv.prod_comp σ' (u ∘ h_loc_2974)
  have h_loc_23187 : ((u ∘ h_loc_2974) ∘ σ') 0 = (u ∘ h_loc_2974) 0 := by simp [hσ']
  have h_loc_14963 : S.w d ((∏ i, (u ∘ h_loc_2974) i) ^ 2 * E ^ 7 / (u ∘ h_loc_2974) 0) =
      S.w d ((∏ i, ((u ∘ h_loc_2974) ∘ σ') i) ^ 2 * E' ^ 7 / ((u ∘ h_loc_2974) ∘ σ') 0) := by
    rw [hp, h_loc_23187]; simp only [map_mul, map_div₀, map_pow, h_le_923]
  have hle : S.w d (((∏ i, (u ∘ h_loc_2974) i) ^ 2 * E ^ 7 / (u ∘ h_loc_2974) 0) ^ 7) ≤
      arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
    rw [map_pow, h_loc_14963, ← h_loc_13445]; exact hN'
  have hlg : eta_100 (S.w d (((∏ i, (u ∘ h_loc_2974) i) ^ 2 * E ^ 7 / (u ∘ h_loc_2974) 0) ^ 7)) =
      eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) := by
    rw [S.size, map_pow, hy0]; exact (h_arg_9446 K F D u hu S q0 q hB hF0 h_diff_80 d).symm
  exact valuation_polynomial_condition_holds_3.order_antitone_of_equal_weight_1 ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy)) hSd.1 hle hlg

end w_arith.LevelSeven_1
