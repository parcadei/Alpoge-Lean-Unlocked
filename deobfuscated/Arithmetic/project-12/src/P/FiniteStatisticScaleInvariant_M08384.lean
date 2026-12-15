import P.MulLtMulLeftOfNeZero_M48284

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem regular_measure_pair_bound [CharZero F] {c : Fin 4 → F} (eva_108 : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h_cont_63 : ∀ i j, i ≠ j → exi_101 D c i j ≠ 0) (hR : ExtValProp.measure_regular_on D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (h_le_2117 : v (c j) = max (v (c 2)) (v (c 3))) :
    (∀ l, v (c l) * v (exi_101 D c 0 1) < v (c i) * coefficient_valuation_2 D v c) ∧
      v (c i) * v (exi_101 D c 2 3) < v (c j) * coefficient_valuation_2 D v c := by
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
  exact ⟨U.1, U.2.1⟩

theorem wronskian_swap (b : Fin 4 → F) (k l : Fin 4) :
    exi_101 D (exi_116 b) k l = exi_101 D b (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
  fin_cases k <;> fin_cases l <;> rfl

theorem finite_statistic_scale_invariant (b : Fin 4 → F) : coefficient_valuation_2 D v (exi_116 b) = coefficient_valuation_2 D v b := by
  apply le_antisymm
  · obtain ⟨k, l, h⟩ := exists_pair_attaining_valuation D v (exi_116 b)
    rw [← h, wronskian_swap]; exact valuation_minor_le_1 D v b _ _
  · obtain ⟨k, l, h⟩ := exists_pair_attaining_valuation D v b
    rw [← h]
    have e : ∀ m : Fin 4, ![2, 3, 0, 1] (![2, 3, 0, 1] m) = m := fun m => by fin_cases m <;> rfl
    have := valuation_minor_le_1 D v (exi_116 b) (![2, 3, 0, 1] k) (![2, 3, 0, 1] l)
    rwa [wronskian_swap, e, e] at this

theorem maximal_pair_valuation_bound [CharZero F] {b : Fin 4 → F} (s : ExtValProp.Com_101 D b) (side : Bool)
    (hR : ExtValProp.measure_regular_on D v δ (ExtValProp.max_101 side b)) :
    (∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
      v (b j) = max (v (b 2)) (v (b 3)) → v (exi_101 D b i j) = coefficient_valuation_2 D v b) ∧
    max (v (b 2)) (v (b 3)) * v (exi_101 D b 0 1) < max (v (b 0)) (v (b 1)) * coefficient_valuation_2 D v b ∧
    max (v (b 0)) (v (b 1)) * v (exi_101 D b 2 3) < max (v (b 2)) (v (b 3)) * coefficient_valuation_2 D v b := by
  obtain ⟨e, eva_108, -, h_cont_63⟩ := s
  have definable_exists_bounded_degree : ∃ i, (i = 0 ∨ i = 1) ∧ v (b i) = max (v (b 0)) (v (b 1)) := by
    rcases max_choice (v (b 0)) (v (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h.symm⟩
    · exact ⟨1, Or.inr rfl, h.symm⟩
  have analytic_matrix_criterion : ∃ j, (j = 2 ∨ j = 3) ∧ v (b j) = max (v (b 2)) (v (b 3)) := by
    rcases max_choice (v (b 2)) (v (b 3)) with h | h
    · exact ⟨2, Or.inl rfl, h.symm⟩
    · exact ⟨3, Or.inr rfl, h.symm⟩
  obtain ⟨i0, mul_vec_mem_kernel, h_ne_zero_183⟩ := definable_exists_bounded_degree
  obtain ⟨eventually_eq_of_equal_invariants, hj0, h_arg_1821⟩ := analytic_matrix_criterion
  cases side
  · have hs : ExtValProp.max_101 false b = b := by simp [ExtValProp.max_101]
    rw [hs] at hR
    obtain ⟨dedekind_valuation_condition_1, matrix_inv_and_det_derivative_formulas⟩ := regular_measure_pair_bound D v δ eva_108 e h_cont_63 hR mul_vec_mem_kernel hj0 h_ne_zero_183 h_arg_1821
    refine ⟨fun i j hi hj hmi h_le_2117 => regular_cross_pair D v δ eva_108 e h_cont_63 hR hi hj hmi h_le_2117, ?_, ?_⟩
    · have := dedekind_valuation_condition_1 eventually_eq_of_equal_invariants; rwa [h_arg_1821, h_ne_zero_183] at this
    · rwa [h_ne_zero_183, h_arg_1821] at matrix_inv_and_det_derivative_formulas
  · have hs : ExtValProp.max_101 true b = exi_116 b := by simp [ExtValProp.max_101]
    rw [hs] at hR
    have hne' : ∀ i, exi_116 b i ≠ 0 := fun i => by fin_cases i <;> simp [exi_116, eva_108]
    have e' : exi_116 b 0 ^ 8 + exi_116 b 3 ^ 8 = exi_116 b 1 ^ 8 + exi_116 b 2 ^ 8 := by
      simp [exi_116]; linear_combination -e
    have h_loc_13368 : ∀ i j, i ≠ j → exi_101 D (exi_116 b) i j ≠ 0 := fun i j hij => by
      rw [wronskian_swap]; apply h_cont_63
      fin_cases i <;> fin_cases j <;> simp_all
    have h_ne_zero_861 : exi_116 b 0 = b 2 := rfl
    have hA1 : exi_116 b 1 = b 3 := rfl
    have hA2 : exi_116 b 2 = b 0 := rfl
    have complex_derivative_eq : exi_116 b 3 = b 1 := rfl
    have tr : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
        v (b j) = max (v (b 2)) (v (b 3)) → v (exi_101 D b i j) = coefficient_valuation_2 D v b := by
      intro i j hi hj hmi h_le_2117
      have key : ∀ i' j', (i' = 0 ∨ i' = 1) → (j' = 2 ∨ j' = 3) → exi_116 b i' = b j → exi_116 b j' = b i →
          exi_101 D (exi_116 b) i' j' = -exi_101 D b i j := by
        intro i' j' hi' hj' h1 h2
        simp only [exi_101, h1, h2]; ring
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      all_goals first
        | (have h := regular_cross_pair D v δ hne' e' h_loc_13368 hR (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl)
              (by simpa [h_ne_zero_861, hA1] using h_le_2117) (by simpa [hA2, complex_derivative_eq] using hmi)
           rw [key 0 2 (Or.inl rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, finite_statistic_scale_invariant] at h; exact h)
        | (have h := regular_cross_pair D v δ hne' e' h_loc_13368 hR (i := 0) (j := 3) (Or.inl rfl) (Or.inr rfl)
              (by simpa [h_ne_zero_861, hA1] using h_le_2117) (by simpa [hA2, complex_derivative_eq] using hmi)
           rw [key 0 3 (Or.inl rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, finite_statistic_scale_invariant] at h; exact h)
        | (have h := regular_cross_pair D v δ hne' e' h_loc_13368 hR (i := 1) (j := 2) (Or.inr rfl) (Or.inl rfl)
              (by simpa [h_ne_zero_861, hA1] using h_le_2117) (by simpa [hA2, complex_derivative_eq] using hmi)
           rw [key 1 2 (Or.inr rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, finite_statistic_scale_invariant] at h; exact h)
        | (have h := regular_cross_pair D v δ hne' e' h_loc_13368 hR (i := 1) (j := 3) (Or.inr rfl) (Or.inr rfl)
              (by simpa [h_ne_zero_861, hA1] using h_le_2117) (by simpa [hA2, complex_derivative_eq] using hmi)
           rw [key 1 3 (Or.inr rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, finite_statistic_scale_invariant] at h; exact h)
    refine ⟨tr, ?_, ?_⟩
    ·
      have h_exists_85 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (exi_116 b i') = max (v (exi_116 b 0)) (v (exi_116 b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [h_ne_zero_861, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [h_ne_zero_861, hA1] using h.symm⟩
      have h_loc_9377 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (exi_116 b j') = max (v (exi_116 b 2)) (v (exi_116 b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, complex_derivative_eq] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, complex_derivative_eq] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := h_exists_85
      obtain ⟨j', hj', h2⟩ := h_loc_9377
      have matrix_inv_and_det_derivative_formulas := (regular_measure_pair_bound D v δ hne' e' h_loc_13368 hR hi' hj' h1 h2).2
      rw [h1, h2, finite_statistic_scale_invariant, wronskian_swap] at matrix_inv_and_det_derivative_formulas
      simpa [h_ne_zero_861, hA1, hA2, complex_derivative_eq] using matrix_inv_and_det_derivative_formulas
    · have h_exists_85 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (exi_116 b i') = max (v (exi_116 b 0)) (v (exi_116 b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [h_ne_zero_861, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [h_ne_zero_861, hA1] using h.symm⟩
      have h_loc_9377 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (exi_116 b j') = max (v (exi_116 b 2)) (v (exi_116 b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, complex_derivative_eq] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, complex_derivative_eq] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := h_exists_85
      obtain ⟨j', hj', h2⟩ := h_loc_9377
      have dedekind_valuation_condition_1 := (regular_measure_pair_bound D v δ hne' e' h_loc_13368 hR hi' hj' h1 h2).1 j'
      rw [h1, h2, finite_statistic_scale_invariant, wronskian_swap] at dedekind_valuation_condition_1
      simpa [h_ne_zero_861, hA1, hA2, complex_derivative_eq] using dedekind_valuation_condition_1

end
end w_arith.ValueGroupArithmetic
