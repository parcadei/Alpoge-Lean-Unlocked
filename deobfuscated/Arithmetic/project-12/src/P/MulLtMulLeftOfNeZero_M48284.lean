import P.ValuationMinorLe_M85680

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem le_of_mul_le_mul_left_nonzero {a b c : Γ} (ha : a ≠ 0) (h : a * b ≤ a * c) : b ≤ c := by
  have := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a⁻¹)
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at this

theorem mul_lt_mul_left_of_ne_zero {a b c : Γ} (ha : a ≠ 0) (h : b < c) : a * b < a * c :=
  mul_lt_mul_of_pos_left h (zero_lt_iff.2 ha)

theorem mul_le_mul_left_mono {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a)

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem coordinate_max_eq_nested_max (c : Fin 4 → F) : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_valuation_eq_sup v c
    rw [← hi]
    fin_cases i <;> simp
  · exact max_le (max_le (valuation_le_sup v c 0) (valuation_le_sup v c 1)) (max_le (valuation_le_sup v c 2) (valuation_le_sup v c 3))

theorem valuation_left_ge_of_right_lt {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hy : v y < T) : T ≤ v x := by
  rcases le_max_iff.1 (h.trans (v.map_add x y)) with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 hy)

end


section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem le_right_of_le_sum {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hx : v x < T) : T ≤ v y := by
  rw [add_comm] at h; exact valuation_left_ge_of_right_lt v h hx

theorem lt_of_mul_lt_mul_left_4 {a b c : Γ} (h : a * b < a * c) : b < c :=
  not_le.1 fun h' => absurd h (not_lt.2 (mul_le_mul_left_mono h'))

theorem regular_cross_pair [CharZero F] {c : Fin 4 → F} (eva_108 : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h_cont_63 : ∀ i j, i ≠ j → exi_101 D c i j ≠ 0) (hR : ExtValProp.measure_regular_on D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (h_le_2117 : v (c j) = max (v (c 2)) (v (c 3))) :
    v (exi_101 D c i j) = coefficient_valuation_2 D v c := by
  set E := coefficient_valuation_2 D v c with h_loc_18443
  set N := n746359 v c with h_loc_22791
  have wed_100 : ∀ k, v (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (eva_108 k)
  have hle := valuation_le_sup v c
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (wed_100 0)) (hle 0))
  have lie_103 : (0 : Γ) < N := zero_lt_iff.2 hN
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (h_cont_63 0 1 (by decide))))
    (valuation_minor_le_1 D v c 0 1))
  have h_loc_3202 : N = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := coordinate_max_eq_nested_max v c
  have e2 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -e
  have U : (∀ l, v (c l) * v (exi_101 D c 0 1) < v (c i) * E) ∧ v (c i) * v (exi_101 D c 2 3) < v (c j) * E ∧
      v (exi_101 D c 0 1) < E ∧ v (exi_101 D c 2 3) < E := by
    unfold ExtValProp.measure_regular_on at hR
    split_ifs at hR with hem
    · have h_lt_1247 : max (v (c 0)) (v (c 1)) < N := (div_lt_one₀ lie_103).1 (by simpa [ExtValProp.e721402] using hem)
      have h_le_6046 : max (v (c 2)) (v (c 3)) = N := by
        rw [h_loc_3202] at h_lt_1247 ⊢
        rcases max_choice (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
        · rw [h] at h_lt_1247; exact absurd h_lt_1247 (lt_irrefl _)
        · rw [h]
      have hbe : v (c 2 ^ 8 - c 3 ^ 8) < N ^ 8 := by
        rw [e2]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
          exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) h_lt_1247) zero_le (by norm_num)
      obtain ⟨p2, projection_eq_of_bracket_eq_zero⟩ := valuations_eq_max_of_pow_sub_lt v hN h_le_6046 hbe
      have hp := hR.1
      simp only [ExtValProp.exists_factorial_unit_bound, ExtValProp.e721402, f670928, ← h_loc_18443, ← h_loc_22791] at hp
      have hp' : v (exi_101 D c 0 1) < max (v (c 0)) (v (c 1)) / N * E := by
        have := (div_lt_iff₀ (pow_pos lie_103 2)).1 hp
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at this
        exact this
      have h_loc_4948 : N * (max (v (c 0)) (v (c 1)) / N * E) = max (v (c 0)) (v (c 1)) * E := by
        rw [div_eq_mul_inv]
        calc N * (max (v (c 0)) (v (c 1)) * N⁻¹ * E) = (N * N⁻¹) * (max (v (c 0)) (v (c 1)) * E) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
      have h_loc_14010 : v (exi_101 D c 0 1) < E := lt_of_lt_of_le hp'
        (mul_le_of_le_one_left zero_le ((div_le_one₀ lie_103).2 h_lt_1247.le))
      have h23 : N ^ 7 * v (exi_101 D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := by
        have hq := congrArg v (weighted_minor_identity D c e)
        rw [map_mul, map_pow, p2] at hq
        rw [hq]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow] <;>
          exact mul_le_mul' (pow_le_pow_left₀ zero_le (by simp) 7) (valuation_minor_le_1 D v c _ _)
      have h_loc_9582 : max (v (c 0)) (v (c 1)) ^ 8 * E < N ^ 8 * E :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_lt_1247 zero_le (by norm_num)) (zero_lt_iff.2 hE)
      refine ⟨fun l => ?_, ?_, h_loc_14010, ?_⟩
      · rw [hmi]
        calc v (c l) * v (exi_101 D c 0 1) ≤ N * v (exi_101 D c 0 1) := mul_le_mul_of_nonneg_right (hle l) zero_le
          _ < N * (max (v (c 0)) (v (c 1)) / N * E) := mul_lt_mul_left_of_ne_zero hN hp'
          _ = _ := h_loc_4948
      · rw [hmi, h_le_2117, h_le_6046]
        apply lt_of_mul_lt_mul_left_4 (a := N ^ 7)
        calc N ^ 7 * (max (v (c 0)) (v (c 1)) * v (exi_101 D c 2 3))
            = max (v (c 0)) (v (c 1)) * (N ^ 7 * v (exi_101 D c 2 3)) := mul_left_comm _ _ _
          _ ≤ max (v (c 0)) (v (c 1)) * (max (v (c 0)) (v (c 1)) ^ 7 * E) := mul_le_mul_left_mono h23
          _ = max (v (c 0)) (v (c 1)) ^ 8 * E := by rw [← mul_assoc, ← pow_succ']
          _ < N ^ 8 * E := h_loc_9582
          _ = N ^ 7 * (N * E) := by rw [pow_succ, mul_assoc]
      · apply lt_of_mul_lt_mul_left_4 (a := N ^ 7)
        calc N ^ 7 * v (exi_101 D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := h23
          _ < N ^ 7 * E := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_lt_1247 zero_le (by norm_num))
              (zero_lt_iff.2 hE)
    · obtain ⟨hac, hnb, hnn, -⟩ := hR
      have h_loc_15901 : max (v (c 0)) (v (c 1)) = N := le_antisymm (max_le (hle 0) (hle 1))
        ((one_le_div₀ lie_103).1 (not_lt.1 (by simpa [ExtValProp.e721402] using hem)))
      have hA := tuple_max_swap_pairs v c
      have h_loc_1303 : max (v (c 2)) (v (c 3)) = N := by
        have := hac
        simp only [ExtValProp.e721402, hA] at this
        have h' := (div_eq_one_iff_eq hN).1 this
        simpa [exi_116] using h'
      have hbe : v (c 0 ^ 8 - c 1 ^ 8) < N ^ 8 := by
        simp only [ExtValProp.o097893, ExtValProp.loc_100] at hnb
        exact (div_lt_one₀ (pow_pos lie_103 8)).1 hnb
      obtain ⟨p0, p1⟩ := valuations_eq_max_of_pow_sub_lt v hN h_loc_15901 hbe
      obtain ⟨p2, projection_eq_of_bracket_eq_zero⟩ := valuations_eq_max_of_pow_sub_lt v hN h_loc_1303 (by rw [e2]; exact hbe)
      simp only [o153732, f670928, ← h_loc_18443, ← h_loc_22791] at hnn
      have hlt := (div_lt_div_iff_of_pos_right (pow_pos lie_103 2)).1 hnn
      have h_loc_15894 : v (exi_101 D c 0 1) < E := lt_of_le_of_lt (le_max_left _ _) hlt
      have h_le_1145 : v (exi_101 D c 2 3) < E := lt_of_le_of_lt (le_max_right _ _) hlt
      have hci : v (c i) = N := by rw [hmi, h_loc_15901]
      have hcj : v (c j) = N := by rw [h_le_2117, h_loc_1303]
      have szp_100 : ∀ l, v (c l) = N := fun l => by fin_cases l <;> assumption
      refine ⟨fun l => ?_, ?_, h_loc_15894, h_le_1145⟩
      · rw [szp_100 l, hci]; exact mul_lt_mul_left_of_ne_zero hN h_loc_15894
      · rw [hci, hcj]; exact mul_lt_mul_left_of_ne_zero hN h_le_1145
  obtain ⟨dedekind_valuation_condition_1, matrix_inv_and_det_derivative_formulas, h_loc_15894, h_le_1145⟩ := U
  have number_field_polynomial_4 : ∀ k l, v (exi_101 D c k l) ≤ E := fun k l => valuation_minor_le_1 D v c k l
  have hki : ∀ k, (k = 0 ∨ k = 1) → v (c k) ≤ v (c i) := fun k hk => by
    rw [hmi]; rcases hk with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have hlj : ∀ l, (l = 2 ∨ l = 3) → v (c l) ≤ v (c j) := fun l hl => by
    rw [h_le_2117]; rcases hl with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have S1 : ∀ k l, (k = 0 ∨ k = 1) → v (exi_101 D c k l) = E → v (exi_101 D c i l) = E := by
    intro k l hk exists_compatible_local_transform
    by_cases hki' : k = i
    · rw [← hki']; exact exists_compatible_local_transform
    have hp : v (exi_101 D c k i) = v (exi_101 D c 0 1) := by
      rcases hk with rfl | rfl <;> rcases hi with rfl | rfl
      · exact absurd rfl hki'
      · rfl
      · exact wronskian_value_symm D v c 1 0
      · exact absurd rfl hki'
    have h1 : v (c i) * E ≤ v (c k * exi_101 D c i l + c l * exi_101 D c k i) := by
      rw [← wronskian_three_term_identity_1 D c k l i, map_mul, exists_compatible_local_transform]
    have h2 : v (c l * exi_101 D c k i) < v (c i) * E := by rw [map_mul, hp]; exact dedekind_valuation_condition_1 l
    have h3 := valuation_left_ge_of_right_lt v h1 h2
    rw [map_mul] at h3
    have h4 : v (c i) * E ≤ v (c i) * v (exi_101 D c i l) :=
      h3.trans (mul_le_mul_of_nonneg_right (hki k hk) zero_le)
    exact le_antisymm (number_field_polynomial_4 _ _) (le_of_mul_le_mul_left_nonzero (wed_100 i) h4)
  have paired_coordinate_locus_1 : ∀ l, (l = 2 ∨ l = 3) → v (exi_101 D c i l) = E → v (exi_101 D c i j) = E := by
    intro l hl intermediate_valuation_condition_holds_2
    by_cases h_le_3695 : l = j
    · rw [← h_le_3695]; exact intermediate_valuation_condition_holds_2
    have hp : v (exi_101 D c j l) = v (exi_101 D c 2 3) := by
      rcases hl with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl h_le_3695
      · exact wronskian_value_symm D v c 3 2
      · rfl
      · exact absurd rfl h_le_3695
    have h1 : v (c j) * E ≤ v (c i * exi_101 D c j l + c l * exi_101 D c i j) := by
      rw [← wronskian_three_term_identity_1 D c i l j, map_mul, intermediate_valuation_condition_holds_2]
    have h2 : v (c i * exi_101 D c j l) < v (c j) * E := by rw [map_mul, hp]; exact matrix_inv_and_det_derivative_formulas
    have h3 := le_right_of_le_sum v h1 h2
    rw [map_mul] at h3
    have h4 : v (c j) * E ≤ v (c j) * v (exi_101 D c i j) :=
      h3.trans (mul_le_mul_of_nonneg_right (hlj l hl) zero_le)
    exact le_antisymm (number_field_polynomial_4 _ _) (le_of_mul_le_mul_left_nonzero (wed_100 j) h4)
  have key : ∀ k l, (k = 0 ∨ k = 1) → (l = 2 ∨ l = 3) → v (exi_101 D c k l) = E → v (exi_101 D c i j) = E :=
    fun k l hk hl h => paired_coordinate_locus_1 l hl (S1 k l hk h)
  have hdiag : ∀ k, v (exi_101 D c k k) = 0 := fun k => by simp [exi_101]
  obtain ⟨k, l, exists_compatible_local_transform⟩ := exists_pair_attaining_valuation D v c
  have h_le_8537 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have h_lt_43 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by fin_cases l <;> simp
  rcases h_le_8537 with rfl | rfl | rfl | rfl <;> rcases h_lt_43 with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (exists_compatible_local_transform.symm.trans (hdiag _)) hE
    | exact key _ _ (by decide) (by decide) exists_compatible_local_transform
    | exact key _ _ (by decide) (by decide) ((wronskian_value_symm D v c _ _).symm.trans exists_compatible_local_transform)
    | exact absurd exists_compatible_local_transform (ne_of_lt h_loc_15894)
    | exact absurd exists_compatible_local_transform (ne_of_lt h_le_1145)
    | exact absurd ((wronskian_value_symm D v c _ _).symm.trans exists_compatible_local_transform) (ne_of_lt h_loc_15894)
    | exact absurd ((wronskian_value_symm D v c _ _).symm.trans exists_compatible_local_transform) (ne_of_lt h_le_1145)

end
end w_arith.ValueGroupArithmetic
