import P.CoefficientBoundOfAlgebraicIndependenc_M87277
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Height

open Module uniform_ideal_estimate
open scoped NNReal Classical

theorem valued_submodule_property_1 : valued_submodule_condition_6 := by
  intro cl al cont_diff_at_smul_fderiv_apply bu co exists_glued_residue_data valuation_ideal_data_of_condition opposite_eigenvalues_mul_eq_one L Ω F _ _ _ _ _ _ t ht hg C x
  choose S M hM hB _ using cont_diff_at_smul_fderiv_apply L Ω F t ht hg C
  set μ : AbsoluteValueExtensionPoint L t → ℝ≥0 := fun b => exists_uniform_section_coefficients (M b) C.X b.1 x
  have height_linear_forms_le : ∀ b : AbsoluteValueExtensionPoint L t, ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ C.X.R n 0, x.finrank_le_sum_local_contributions (j - n * C.X.K x) q →
      b.1 (eval_two_relation_of_algebraic_coefficients C.X n x.exists_bounded_homogeneous_reduction x j q) * μ b ^ (n + j) ≤ frame_valuation C.X n b.1 q := fun b =>
    exists_glued_residue_data L Ω F t ht hg C.X b (S b) (M b) (hM b) x
  have hunit : ∀ b : AbsoluteValueExtensionPoint L t, ∃ s ∈ C.X.R 3 0, frame_valuation C.X 3 b.1 s ≤ 1 ∧
      b.1 (eval_two_relation_of_algebraic_coefficients C.X 3 x.exists_bounded_homogeneous_reduction x 0 s) * μ b ^ 3 = 1 := fun b =>
    valuation_ideal_data_of_condition L Ω F t ht hg C.X b (S b) (M b) (hM b) (hB b) x
  refine ⟨mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (μ b), μ, fun b => ⟨height_linear_forms_le b, hunit b⟩, ?_, rfl⟩
  by_cases eva_108 : Nonempty (AbsoluteValueExtensionPoint L t)
  swap
  · exact ⟨⟨⟨⊥, inferInstance⟩, fun b => (eva_108 ⟨b⟩).elim⟩,
      ⟨1, one_ne_zero, fun b => (eva_108 ⟨b⟩).elim⟩⟩
  obtain ⟨b₀⟩ := eva_108
  have to_homogeneous_elimination_data : x.valuation_pow_degree_le_of_total_degree_le x.exists_bounded_homogeneous_reduction = 1 := x.rec_101 cl.algebraic_extension_condition_3
  obtain ⟨log_height_add_le_of_finrank_le, aeval_smul_of_homogeneous_2, -⟩ := co Ω F C.X x x.exists_bounded_homogeneous_reduction to_homogeneous_elimination_data
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => eval_two_relation_of_algebraic_coefficients C.X 3 x.exists_bounded_homogeneous_reduction x 0 q
      map_add' := fun q q' => by simp only [eval_two_relation_of_algebraic_coefficients, add_div]; exact log_height_add_le_of_finrank_le 0 _ _
      map_smul' := fun c q => by simp only [eval_two_relation_of_algebraic_coefficients, smul_div_assoc, RingHom.id_apply, smul_eq_mul]; exact aeval_smul_of_homogeneous_2 0 c _ }
  have h_ne_zero_207 : ∀ b : AbsoluteValueExtensionPoint L t, ∀ s, b.1 (eval_two_relation_of_algebraic_coefficients C.X 3 x.exists_bounded_homogeneous_reduction x 0 s) * μ b ^ 3 = 1 →
      eval_two_relation_of_algebraic_coefficients C.X 3 x.exists_bounded_homogeneous_reduction x 0 s ≠ 0 ∧ μ b ^ 3 ≠ 0 := fun b s he =>
    ⟨fun h0 => by rw [h0, map_zero, zero_mul] at he; exact zero_ne_one he,
      fun h0 => by rw [h0, mul_zero] at he; exact zero_ne_one he⟩
  have h_loc_21988 : Isn_100 fun b => eta_100 (μ b ^ 3) := by
    refine (opposite_eigenvalues_mul_eq_one L Ω t ht F (C.ν 3) (C.X.R 3 0) l (fun b => μ b ^ 3) (bu L Ω F t ht hg C 3 (by norm_num)).1
      ?_ ?_).1 fun b => ⟨fun v wed_100 => ?_, ?_⟩
    · obtain ⟨s, hs, -, he⟩ := hunit b₀
      exact ⟨s, hs, (h_ne_zero_207 b₀ s he).1⟩
    · intro b
      obtain ⟨s, -, -, he⟩ := hunit b
      exact (h_ne_zero_207 b s he).2
    · have has_independent_restrictions : x.finrank_le_sum_local_contributions (((0 : ℕ) : ℤ) - 3 * C.X.K x) v := by
        have := (cl.algebraic_extension_condition_1 Ω F (3 • C.X.K + 0) v).1 wed_100 x
        simpa using this
      have h := height_linear_forms_le b 3 (by norm_num) 0 v wed_100 has_independent_restrictions
      simp only [Nat.cast_zero, add_zero, zpow_ofNat] at h
      exact h
    · obtain ⟨s, hs, hn, he⟩ := hunit b
      refine ⟨s, hs, (h_ne_zero_207 b s he).1, ?_⟩
      show frame_valuation C.X 3 b.1 s ≤ b.1 (eval_two_relation_of_algebraic_coefficients C.X 3 x.exists_bounded_homogeneous_reduction x 0 s) * μ b ^ 3
      rw [he]
      exact hn
  have h := (al.mean L Ω t ht).map₂ (fun u _ => u / 3) _ _ (zero_div 3) h_loc_21988 h_loc_21988
  convert h using 2 with b
  rw [matrix_bounds_of_pow]
  push_cast
  ring

end w_arith.IntermediateFieldIndependence_2.Height
