import P.EqOfPowEqNonzero_M54277

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

theorem mul_pow_nine_factor (y N : Γ) : y * N ^ 9 = N * y * (N * N * N * N) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem fourfold_mul_eq_mul_cube (N : Γ) : N * N * N * N = N * N ^ 3 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem le_of_mul_le_mul_right_4 {a b c : Γ} (h : a * c ≤ b * c) (hc : c ≠ 0) : a ≤ b := by
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem minor_one_eq_det (a c : Fin 4 → F) :
    row_100 D a c 1 = Matrix.det !![a 0, D (a 0), c 0; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold row_100; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem derivation_det_swap_pairs (x y : Fin 4 → F) :
    row_100 D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 0 = -row_100 D x y 1 := by
  rw [derivation_det_zero, minor_one_eq_det]; simp [Matrix.det_fin_three] <;> ring
theorem minor_transform_one (δ : F → F) (b : Fin 4 → F) : ExtValProp.m768693 D δ (ExtValProp.tra_100 1 b) 0 = -ExtValProp.m768693 D δ b 1 := by
  show 4 * row_100 D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 0 = -(4 * row_100 D b (δ ∘ b) 1)
  rw [comp_vec_four δ b 1 0 3 2, derivation_det_swap_pairs]; ring

theorem alternating_sum_minors_eq_zero (δ : F → F) (a : Fin 4 → F) :
    a 0 * ExtValProp.m768693 D δ a 0 - a 1 * ExtValProp.m768693 D δ a 1 + a 2 * ExtValProp.m768693 D δ a 2 - a 3 * ExtValProp.m768693 D δ a 3 = 0 := by
  simp only [ExtValProp.m768693]
  rw [derivation_det_zero, minor_one_eq_det, coefficient_det_omit_third, coefficient_det_omit_fourth]
  simp [Matrix.det_fin_three] <;> ring

theorem la_eq_log_deriv_sub (a : Fin 4 → F) {i j : Fin 4} (hi : a i ≠ 0) (hj : a j ≠ 0) :
    la D a i j = D (a j) / a j - D (a i) / a i := by
  unfold la exi_101
  first
  | (field_simp; ring)
  | field_simp
  | (rw [div_sub_div _ _ hj hi]; congr 1 <;> ring)

theorem quadruple_norm_of_constant (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h : ∀ i, w (c i) = N) : n746359 w c = N := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ N
    exact Finset.sup_le fun i _ => (h i).le
  · calc N = w (c 0) := (h 0).symm
      _ ≤ n746359 w c := valuation_le_sup w c 0
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem witness_of_equal_valuations [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : ExtValProp.Com_101 D a) (hO : ExtValProp.LatticeSpanningWitness D w δ a ζ X)
    (hu' : ∀ i, w (a i) = n746359 w a) :
    ExtValProp.wei_130 D w δ a ≤ f670928 D w a ∧ f670928 D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X := by
  obtain ⟨hc, -⟩ := root_of_unity_oscillation_bound w δ h2 hz s hO
  obtain ⟨hnR, hxi, smo_100⟩ := hO
  have hnc : ¬ ∃ q, ExtValProp.e721402 w (ExtValProp.exi_103 a ζ q) < 1 := fun ⟨q, h⟩ => hc q h
  unfold ExtValProp.valuation_parameter_1 at hxi
  rw [dif_neg hnR, dif_neg hnc] at hxi
  unfold ExtValProp.zpow_mul_mem_padic_int_iff at smo_100
  rw [dif_neg hnR, dif_neg hnc] at smo_100
  have hX2 : max (f670928 D w a) (ExtValProp.wei_130 D w δ a) ^ 2 = X :=
    eq_of_pow_eq_nonzero two_ne_zero (by rw [← pow_mul]; exact hxi)
  obtain ⟨N, hNe⟩ : ∃ N, n746359 w a = N := ⟨_, rfl⟩
  have hu : ∀ i, w (a i) = N := fun i => (hu' i).trans hNe
  have hN : N ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).2 (s.ne 0)
  have h0 := s.ne 0
  have h1 := s.ne 1
  have h2' := s.ne 2
  have h3 := s.ne 3
  have hwP : w (a 0 * a 1 * a 2 * a 3) = N * N * N * N := by simp only [map_mul, hu]
  have polynomial_relations : N * N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hN hN) hN) hN
  have h_loc_2148 : ∀ k, N * w (ExtValProp.gro_100 D δ (ExtValProp.tra_100 k a)) ≤ w 2 * X := by
    intro k
    have szp_100 : ∀ i, w (ExtValProp.tra_100 k a i) = N := by
      fin_cases k <;> intro i <;> fin_cases i <;> first | exact hu _ | simp [ExtValProp.tra_100, exi_116, hu]
    have hA := quadruple_norm_of_constant w _ N szp_100
    have h := (Finset.le_sup (f := fun k => ExtValProp.val_173 D w δ (ExtValProp.tra_100 k a)) (Finset.mem_univ k)).trans smo_100
    unfold ExtValProp.val_173 at h
    rw [if_pos (by rw [hA]; exact szp_100 0), hA] at h
    exact h
  obtain ⟨E, h_loc_18923⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) = E := ⟨_, rfl⟩
  have hep : f670928 D w a = E / N ^ 2 := by unfold f670928; rw [h_loc_18923, hNe]
  have hla : ∀ i j, w (la D a i j) ≤ f670928 D w a := by
    intro i j
    have h_ne_zero_828 : w (exi_101 D a i j) ≤ E := by
      rw [← h_loc_18923]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (i, j))
    unfold la
    rw [map_div₀, map_mul, hu, hu, ← pow_two, hep]
    exact (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))).2 (by rw [div_mul_cancel₀ E (pow_ne_zero 2 hN)]; exact h_ne_zero_828)
  have hj : ∀ k, w (a k * ExtValProp.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) = ExtValProp.exi_136 D w δ a k := by
    intro k
    unfold ExtValProp.exi_136
    rw [map_div₀, map_mul, hu, hwP, hNe, fourfold_mul_eq_mul_cube, mul_div_mul_left _ _ hN]
  have h_le_535 : ∀ k, w (a k * ExtValProp.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ ExtValProp.wei_130 D w δ a := fun k => by
    rw [hj]; exact Finset.le_sup (f := ExtValProp.exi_136 D w δ a) (Finset.mem_univ k)
  have hS : ∀ (k : Fin 4) (T : F), (a k * ExtValProp.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T =
      ExtValProp.gro_100 D δ (ExtValProp.tra_100 k a) * a k ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 →
      w ((a k * ExtValProp.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X := by
    intro k T e
    rw [e, map_div₀, map_mul, map_pow, map_pow, hu, hwP]
    refine (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 polynomial_relations))).2 ?_
    rw [mul_pow_nine_factor]
    exact mul_le_mul' (h_loc_2148 k) le_rfl
  have e0 : (a 0 * ExtValProp.m768693 D δ a 0 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 1 3 * la D a 2 3 =
      ExtValProp.gro_100 D δ (ExtValProp.tra_100 0 a) * a 0 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show ExtValProp.gro_100 D δ (ExtValProp.tra_100 0 a) = (ExtValProp.m768693 D δ a 0 ^ 2 + a 1 * a 2 * exi_101 D a 1 3 * exi_101 D a 2 3) /
      a 0 ^ 7 from rfl]
    unfold la
    first | (field_simp; ring) | field_simp
  have e1 : (a 1 * ExtValProp.m768693 D δ a 1 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 0 2 * la D a 3 2 =
      ExtValProp.gro_100 D δ (ExtValProp.tra_100 1 a) * a 1 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show ExtValProp.gro_100 D δ (ExtValProp.tra_100 1 a) = (ExtValProp.m768693 D δ (ExtValProp.tra_100 1 a) 0 ^ 2 +
      a 0 * a 3 * exi_101 D a 0 2 * exi_101 D a 3 2) / a 1 ^ 7 from rfl, minor_transform_one D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have e2 : (a 2 * ExtValProp.m768693 D δ a 2 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 3 1 * la D a 0 1 =
      ExtValProp.gro_100 D δ (ExtValProp.tra_100 2 a) * a 2 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show ExtValProp.gro_100 D δ (ExtValProp.tra_100 2 a) = (ExtValProp.m768693 D δ (ExtValProp.tra_100 2 a) 0 ^ 2 +
      a 3 * a 0 * exi_101 D a 3 1 * exi_101 D a 0 1) / a 2 ^ 7 from rfl, minor_transform_two D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have spe_100 : (a 3 * ExtValProp.m768693 D δ a 3 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 2 0 * la D a 1 0 =
      ExtValProp.gro_100 D δ (ExtValProp.tra_100 3 a) * a 3 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show ExtValProp.gro_100 D δ (ExtValProp.tra_100 3 a) = (ExtValProp.m768693 D δ (ExtValProp.tra_100 3 a) 0 ^ 2 +
      a 2 * a 1 * exi_101 D a 2 0 * exi_101 D a 1 0) / a 3 ^ 7 from rfl, minor_transform_three D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have s0 := hS 0 _ e0
  have s1 := hS 1 _ e1
  have s2 := hS 2 _ e2
  have mul_vec_eq_zero_of_det_ne_zero := hS 3 _ spe_100
  have hjs : ∀ k, w (a k * ExtValProp.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (f670928 D w a ^ 2) := by
    have g : ∀ (k : Fin 4) (T : F) (i j i' j' : Fin 4), T = la D a i j * la D a i' j' →
        w ((a k * ExtValProp.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X →
        w (a k * ExtValProp.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (f670928 D w a ^ 2) := by
      intro k T i j i' j' hT hs
      rw [← map_pow]
      have e : (a k * ExtValProp.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 =
          ((a k * ExtValProp.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) - T := by ring
      rw [e]
      refine (w.map_sub _ _).trans (max_le_max hs ?_)
      rw [hT, map_mul, pow_two]
      exact mul_le_mul' (hla i j) (hla i' j')
    intro k
    fin_cases k
    · exact g 0 _ 1 3 2 3 rfl s0
    · exact g 1 _ 0 2 3 2 rfl s1
    · exact g 2 _ 3 1 0 1 rfl s2
    · exact g 3 _ 2 0 1 0 rfl mul_vec_eq_zero_of_det_ne_zero
  have hjm : ExtValProp.wei_130 D w δ a ≤ f670928 D w a := by
    by_contra hlt
    push_neg at hlt
    have h_loc_10274 : X = ExtValProp.wei_130 D w δ a ^ 2 := by rw [← hX2, max_eq_right hlt.le]
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (ExtValProp.exi_136 D w δ a)
    have hk' : w (a k * ExtValProp.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) = ExtValProp.wei_130 D w δ a := by
      rw [hj]; exact hk.symm
    have hlo_147 := hjs k
    rw [hk', ← h_loc_10274] at hlo_147
    have h_loc_24386 : X ≠ 0 := by
      rw [h_loc_10274]; exact pow_ne_zero 2 (ne_of_gt (lt_of_le_of_lt zero_le' hlt))
    have h_lt_299 : w 2 * X < X := by simpa using mul_lt_mul_right_of_ne_zero_2 h2 h_loc_24386
    have h_loc_12698 : f670928 D w a ^ 2 < X := by rw [h_loc_10274]; exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
    exact absurd hlo_147 (not_le.2 (max_lt h_lt_299 h_loc_12698))
  have h_loc_11287 : f670928 D w a ^ 2 = X := by rw [← hX2, max_eq_left hjm]
  refine ⟨hjm, h_loc_11287, ?_⟩
  have hx : ∀ i j, la D a i j = D (a j) / a j - D (a i) / a i := fun i j => la_eq_log_deriv_sub D a (s.ne i) (s.ne j)
  have h_le_6553 : ∀ k, w (a k * ExtValProp.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ f670928 D w a := fun k => (h_le_535 k).trans hjm
  have hee : f670928 D w a * f670928 D w a = X := by rw [← pow_two]; exact h_loc_11287
  set P := a 0 * a 1 * a 2 * a 3 with hP
  set eventually_eq_of_equal_invariants := a 0 * ExtValProp.m768693 D δ a 0 / P with hj0
  set derivation_coordinate_eq_sum := a 1 * ExtValProp.m768693 D δ a 1 / P with hj1
  set deriv_eq_sub_base_value := a 2 * ExtValProp.m768693 D δ a 2 / P with hj2
  set tensor_valuation_bound := a 3 * ExtValProp.m768693 D δ a 3 / P with h_loc_7593
  have hrel : eventually_eq_of_equal_invariants - derivation_coordinate_eq_sum + deriv_eq_sub_base_value - tensor_valuation_bound = 0 := by
    rw [hj0, hj1, hj2, h_loc_7593]
    linear_combination (1 / P) * alternating_sum_minors_eq_zero D δ a
  have h_loc_3471 : (la D a 0 1 + la D a 2 3) ^ 2 =
      (eventually_eq_of_equal_invariants ^ 2 + la D a 1 3 * la D a 2 3) + (derivation_coordinate_eq_sum ^ 2 + la D a 0 2 * la D a 3 2) -
      (deriv_eq_sub_base_value ^ 2 + la D a 3 1 * la D a 0 1) - (tensor_valuation_bound ^ 2 + la D a 2 0 * la D a 1 0) -
      2 * (eventually_eq_of_equal_invariants * derivation_coordinate_eq_sum - deriv_eq_sub_base_value * tensor_valuation_bound) + 2 * (la D a 0 1 * (la D a 0 1 - la D a 0 2 + la D a 0 3)) := by
    simp only [hx]
    linear_combination (-(eventually_eq_of_equal_invariants - derivation_coordinate_eq_sum - deriv_eq_sub_base_value + tensor_valuation_bound)) * hrel
  rw [h_loc_3471]
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_add_le s0 s1) s2) mul_vec_eq_zero_of_det_ne_zero) ?_) ?_
  · rw [map_mul]
    refine mul_le_mul' le_rfl ((w.map_sub_le ?_ ?_).trans hee.le)
    · rw [map_mul]; exact mul_le_mul' (h_le_6553 0) (h_le_6553 1)
    · rw [map_mul]; exact mul_le_mul' (h_le_6553 2) (h_le_6553 3)
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, ← hee]
    exact mul_le_mul' (hla 0 1) (w.map_add_le (w.map_sub_le (hla 0 1) (hla 0 2)) (hla 0 3))

theorem binary_polynomial_property_1 : h_arg_14255.BinaryPolynomial_1 := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO hu
  exact witness_of_equal_valuations w δ h2 hz s hO hu

end
end w_arith.ValueGroupArithmetic
