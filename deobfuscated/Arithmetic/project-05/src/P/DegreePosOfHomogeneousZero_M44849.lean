import P.TopDifferentialForm_M12723

noncomputable section

namespace w_arith.witt_homogeneous_certificate.discriminant_error_bound

open NumberField Height MvPolynomial Module

namespace polynomial_condition_of_plane_curve_height

theorem eq_zero_of_homogeneous_zero_eval {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous 0) (hz : eval z G = 0) : G = 0 := by
  by_contra h
  have h0 : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hG.totalDegree h)
  rw [h0, eval_C] at hz
  exact h (h0.trans (by rw [hz, map_zero]))

theorem degree_pos_of_homogeneous_zero {F : Type} [Field F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    {z : Fin 3 → F} (hG : G.IsHomogeneous N) (eval2_smul_of_is_homogeneous : ternary_polynomial_condition_1 Λ G) (hz : eval z G = 0) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · have h0 := eq_zero_of_homogeneous_zero_eval hG hz
    obtain ⟨c, hc, -⟩ := eval2_smul_of_is_homogeneous (fun _ => 1) (by intro h; simpa using congrFun h 0) (by simp [h0])
    simp [h0] at hc
  · exact h

theorem fin_cons_singleton {F : Type} (z : Fin 3 → F) (y : Fin 1 → Fin 3 → F) :
    (Fin.cons z y : Fin 2 → Fin 3 → F) = ![z, y 0] := by
  ext i : 1
  fin_cases i <;> rfl

theorem degree_bound_mono {q m m' : ℕ} (h : m ≤ m') : polynomial_degree_bound_13 q m ≤ polynomial_degree_bound_13 q m' := by
  unfold polynomial_degree_bound_13 number_field_degree_bound
  gcongr

theorem card_mul_gram_le_bilinear {F : Type} [Field F] [NumberField F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    (hN : 0 < N)
    (h_loc_16179 : coeffHeight_1 (top_differential_form Λ G) ≤ coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F * Real.log N) :
    (polynomial_degree_bound_13 3 (N - 1 + Λ.card) : ℝ) * (coeffHeight_1 (top_differential_form Λ G) + finrank ℚ F) ≤
      ((polynomial_degree_bound_13 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F) := by
  have hh : 0 ≤ coeffHeight_1 (fun _ : Unit => G) := logHeight_nonneg _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have exh_100 : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hN']
  have hcard : N - 1 + Λ.card ≤ N + 2 := by
    have := Λ.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hm : (polynomial_degree_bound_13 3 (N - 1 + Λ.card) : ℝ) ≤ polynomial_degree_bound_13 3 (N + 2) := by exact_mod_cast degree_bound_mono hcard
  have h1 : coeffHeight_1 (top_differential_form Λ G) + finrank ℚ F ≤
      (N + 1) * (coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F) := by
    have : (finrank ℚ F : ℝ) * Real.log N ≤ finrank ℚ F * N := mul_le_mul_of_nonneg_left exh_100 hd
    nlinarith [mul_nonneg hN'.le hh]
  calc (polynomial_degree_bound_13 3 (N - 1 + Λ.card) : ℝ) * (coeffHeight_1 (top_differential_form Λ G) + finrank ℚ F)
      ≤ polynomial_degree_bound_13 3 (N - 1 + Λ.card) * ((N + 1) * (coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ polynomial_degree_bound_13 3 (N + 2) * ((N + 1) * (coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = ((polynomial_degree_bound_13 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (coeffHeight_1 (fun _ : Unit => G) + finrank ℚ F) := by
        push_cast
        ring

end polynomial_condition_of_plane_curve_height

open polynomial_condition_of_plane_curve_height in
theorem number_field_polynomial_estimate_26 : polynomial_condition_of_plane_curve_height := by
  intro h_arg_6218 h_loc_4534 h_arg_10626 h_arg_1869 h_arg_7869 hCoeff N F _ _ Λ G z q y hG eval2_smul_of_is_homogeneous hΛ hz hq htan hli
  have hN : 0 < N := degree_pos_of_homogeneous_zero hG eval2_smul_of_is_homogeneous hz
  obtain rfl : q = 1 := le_antisymm (h_loc_4534 N F Λ G z q y hG eval2_smul_of_is_homogeneous hz htan hli) hq
  refine ⟨rfl, ?_⟩
  have hy : y = fun _ => y 0 := funext fun j => congrArg y (Subsingleton.elim j 0)
  have h_loc_7251 : LinearIndependent F ![z, y 0] := by rwa [fin_cons_singleton] at hli
  obtain ⟨c, hc, hzy⟩ := h_arg_10626 N F Λ G z (y 0) hG eval2_smul_of_is_homogeneous hz (htan 0) h_loc_7251
  have com_102 := h_arg_7869 F Λ G z (y 0) c hc hΛ hzy
  rw [← hy] at com_102
  obtain ⟨hhom, hme_109⟩ := h_arg_1869 N F Λ G hN hG eval2_smul_of_is_homogeneous
  have is_unit_of_matrix_base_change := h_arg_6218 3 (N - 1 + Λ.card) (Fin 3 × Fin 3) F (top_differential_form Λ G) hhom hme_109 z
  have hcast : ((N - 1 + Λ.card : ℕ) : ℝ) = (N : ℝ) - 1 + Λ.card := by
    rw [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
  rw [hcast] at is_unit_of_matrix_base_change
  linarith [card_mul_gram_le_bilinear hN (hCoeff N F Λ G hN hG)]

end w_arith.witt_homogeneous_certificate.discriminant_error_bound
