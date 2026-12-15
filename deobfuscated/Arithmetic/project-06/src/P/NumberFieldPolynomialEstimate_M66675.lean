import P.DerivedDegreeBound_M63155
import P.MapBinaryEval_M30073

namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm

private theorem degree_expression_le_sixteenth_pow (a N : ℕ) :
    1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N)) ≤ (a + N + 2) ^ 16 := by
  obtain ⟨M, hM⟩ : ∃ M, M = a + N + 2 := ⟨_, rfl⟩
  rw [← hM]
  have h2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hNM : N ≤ M := by omega
  have hN1 : N + 1 ≤ M := by omega
  have hN2 : N + 2 ≤ M := by omega
  have haM : a ≤ M := by omega
  have haN : a * N + 1 ≤ M * M := by nlinarith
  have hQ : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ M * M * (M * M) ^ 2 :=
    Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
  have hP : N * (N + 2) ≤ M * M := Nat.mul_le_mul hNM hN2
  have h_le_241 : a * N ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul haM (Nat.pow_le_pow_left hNM 2)
  have h_loc_9582 : 2 ^ 8 ≤ M ^ 8 := Nat.pow_le_pow_left h2 8
  have ad_cube_apply_eq_ad_apply : M ^ 3 ≤ M ^ 8 := Nat.pow_le_pow_right hM1 (by norm_num)
  calc 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * ((N + 1) * (N + 2) * (a * N + 1) ^ 2 + N))
      ≤ 1 + 2 * (M * M ^ 2) + 2 * (M * M * (M * M * (M * M) ^ 2 + M)) := by
        have h1 := Nat.mul_le_mul hP (Nat.add_le_add hQ hNM)
        have h2 := Nat.mul_le_mul_left 2 h1
        have h3 := Nat.mul_le_mul_left 2 h_le_241
        linarith
    _ = 1 + 4 * M ^ 3 + 2 * M ^ 8 := by ring
    _ ≤ 7 * M ^ 8 := by
        have h1 : 1 ≤ M ^ 8 := Nat.one_le_pow _ _ hM1
        linarith
    _ ≤ M ^ 8 * M ^ 8 := Nat.mul_le_mul_right _ (by linarith)
    _ = M ^ 16 := by ring

private theorem height_error_absorption {a N D Q K Λ h x m e1 e2 E : ℝ} (hΛ : 0 ≤ Λ) (h_le_3922 : 0 ≤ h + Λ) (hD0 : 0 ≤ D)
    (h_le_3096 : D ≤ a * N ^ 2) (lie_103 : 0 ≤ N) (h_loc_3705 : 1 ≤ Q) (hK : 1 + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ K)
    (hx : x ≤ h + Λ) (hm : m ≤ Λ) (he1 : e1 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * 0)
    (intertwine_transformed_operator : e2 ≤ Real.log (D + 1) + N * (N + 2) * (Q + (Λ + N)) + D * (h + Λ)) (hE : E ≤ x + m + e1 + e2) :
    E ≤ K * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) := by
  have h_le_6487 : Real.log (D + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D + 1 by linarith)
    linarith
  have h_loc_17854 : D * (h + Λ) ≤ a * N ^ 2 * (h + Λ) := mul_le_mul_of_nonneg_right h_le_3096 h_le_3922
  have hNN : 0 ≤ N * (N + 2) := by positivity
  have h_loc_7919 : N * (N + 2) ≤ N * (N + 2) * (Q + N) := le_mul_of_one_le_right hNN (by linarith)
  have haN : 0 ≤ a * N ^ 2 := hD0.trans h_le_3096
  have h_le_72 : (1 + 2 * (N * (N + 2))) * Λ ≤ K * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ
  have hBe : N * (N + 2) * (Q + (Λ + N)) = N * (N + 2) * (Q + N) + N * (N + 2) * Λ := by ring
  have height_bound_prod : 0 ≤ a * N ^ 2 * (h + Λ) := mul_nonneg haN h_le_3922
  rw [hBe] at he1 intertwine_transformed_operator
  linarith

theorem number_field_polynomial_estimate_41 : bounded_exceptional_element_for_witt_reduction natural_parameter_bound_2 := by
  intro a N F _ _ G Λ h m₀ z hG hP
  have hΛ : 0 ≤ Λ := hG.nonneg
  have hs : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hG.size
  set D := N * (a * (N - 1)) with hD
  set R := bivariate_resultant_1 G (derivative G) with hR
  have hRh : R.IsHomogeneous D := homogeneous_resultant_derivative hG.form
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ N * (N + 2) * (Q + (Λ + N)) :=
    log_house_resultant_coeff_le hΛ hG.form hs
  have h_loc_6505 : exists_residue_specialization (map_integral_polynomial G) (derivative (map_integral_polynomial G)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (multivariate_polynomial_criterion_holds _ _ _ G _ hG.form.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with rea_104
  have h_ne_zero_652 : r1 ≠ 0 := by
    intro h0
    apply hG.lead
    rw [h_loc_6505]
    have := map_binary_eval (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h0, map_zero, map_one] at this
    exact this.symm
  have h_ne_zero_951 : r2 ≠ 0 := by
    intro h0
    apply hP.off
    rw [h_loc_6505]
    have := map_binary_eval (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← rea_104, h0, map_zero] at this
    exact this.symm
  refine ⟨z 0 * m₀ * r1 * r2, mul_ne_zero (mul_ne_zero (mul_ne_zero hP.ne.2 hP.ne.1) h_ne_zero_652) h_ne_zero_951, ?_, ?_⟩
  ·
    have h_loc_8439 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 0
      rw [show wt a 0 = 1 from rfl, one_mul] at this
      exact this
    have hz2 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ h + Λ := by
      have := hP.size 2
      rw [show wt a 2 = 1 from rfl, one_mul] at this
      exact this
    have hm : Real.log (max 1 (house ((m₀ : 𝓞 F) : F))) ≤ Λ := hP.negligible_height_of_weight_bound
    have h_le_3922 : 0 ≤ h + Λ := (Real.log_nonneg (le_max_left _ _)).trans h_loc_8439
    have hei_103 : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 0 := by
      intro i
      fin_cases i
      · show Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0
        rw [house_coe_zero, max_eq_left zero_le_one, Real.log_one]
      · show Real.log (max 1 (house ((1 : 𝓞 F) : F))) ≤ 0
        rw [max_eq_left house_integer_one_le, Real.log_one]
    have hxz : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ h + Λ := by
      intro i
      fin_cases i
      · exact h_loc_8439
      · exact hz2
    have f1 : Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤ _ := binary_eval_house_bound hRh hB ![0, 1] hei_103
    have f2 : Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤ _ :=
      binary_eval_house_bound hRh hB ![z 0, z 2] hxz
    have shifted_commutator_sandwich_eq_zero := log_house_mul_le_2 (z 0 * m₀ * r1) r2
    have mul_106 := log_house_mul_le_2 (z 0 * m₀) r1
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := log_house_mul_le_2 (z 0) m₀
    have h_le_3096 : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hK : (1 : ℝ) + 2 * (a * N ^ 2) + 2 * (N * (N + 2) * (Q + N)) ≤ (natural_parameter_bound_2 a N : ℝ) := by
      have := degree_expression_le_sixteenth_pow a N
      rw [hQ, show natural_parameter_bound_2 a N = (a + N + 2) ^ 16 from rfl]
      exact_mod_cast this
    have h_loc_3705 : (1 : ℝ) ≤ Q := by
      rw [hQ]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    show Real.log (max 1 (house ((z 0 * m₀ * r1 * r2 : 𝓞 F) : F))) ≤ _
    exact height_error_absorption hΛ h_le_3922 (Nat.cast_nonneg D) h_le_3096 (Nat.cast_nonneg N) h_loc_3705 hK h_loc_8439 hm f1 f2
      (by linarith)
  · intro p _ σ hu
    have : Nontrivial (witt_vector_ring p) := (witt_constant_coeff_1 : witt_vector_ring p →+* PrimeLocalAnalysis.padic_matrix_set_transform p).domain_nontrivial
    rw [map_mul, map_mul, map_mul] at hu
    have u4 := isUnit_of_mul_isUnit_right hu
    have triple_sub_one_mul_eq_zero := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have mem_subfield_of_algebraic_sequence := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have u1 := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
    have eva_108 : ∀ u : 𝓞 F, IsUnit (σ u) → witt_constant_coeff_1 (σ u) ≠ 0 := fun u hu' => (hu'.map witt_constant_coeff_1).ne_zero
    have h_loc_10644 : exists_residue_specialization (witt_polynomial_map σ G) (derivative (witt_polynomial_map σ G)) = MvPolynomial.map (witt_constant_coeff_1.comp σ) R := by
      have he : witt_polynomial_map σ G = G.map (MvPolynomial.map (witt_constant_coeff_1.comp σ)) := by
        rw [witt_polynomial_map, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (multivariate_polynomial_criterion_holds _ _ _ G _ hG.form.monic).symm
    refine ⟨weighted_monic_map hG.form σ, ?_, ?_, eva_108 _ u1, eva_108 _ mem_subfield_of_algebraic_sequence⟩
    · rw [h_loc_10644]
      have := map_binary_eval (witt_constant_coeff_1.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact eva_108 r1 triple_sub_one_mul_eq_zero
    · rw [h_loc_10644]
      intro h0
      exact eva_108 r2 u4 ((map_binary_eval (witt_constant_coeff_1.comp σ) R (z 0) (z 2)).trans h0)

end w_arith.AllDegreesForm_1
