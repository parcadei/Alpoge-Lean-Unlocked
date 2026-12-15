import P.IntegralMatrixWitness_M04338
import P.HeightSumLeSumHeightAddLogTwo_M02636

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith w_arith.V Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module _root_.AbcStatement_1
  Height w_arith.V.EffectiveForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

theorem effective_form_bound_mono {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem height_polynomial_bound_mono {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : height_polynomial_bound g P) (hg : g ≤ g') : height_polynomial_bound g' P :=
  ⟨h.1.trans hg, fun j => effective_form_bound_mono (h.2 j) hg⟩

theorem genus_condition_mono {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : ParametricPolynomialData γ ι ζ φ} (h :
    ArithmeticPolynomials.parametric_polynomial_condition g 𝒜)
    (hg : g ≤ g') : ArithmeticPolynomials.parametric_polynomial_condition g' 𝒜 :=
  ⟨effective_form_bound_mono h.1 hg, height_polynomial_bound_mono h.2.1 hg, fun f i => height_polynomial_bound_mono (h.2.2.1 f i) hg,
    fun f => height_polynomial_bound_mono (h.2.2.2 f) hg⟩

section valuation_extension_condition_2
variable {M x y i j : ℕ}
private theorem abs_add_pow_le (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem mul_le_pow_add_of_le_pow_4 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

end valuation_extension_condition_2

section FiltrationBreakpoints
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem lem_100 (hG : is_monotone_majorant a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have h_loc_18083 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans h_loc_18083)
    _ ≤ G b := hG.2 b

private theorem le_iterate_succ_of_le_pow (hG : is_monotone_majorant a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact lem_100 hG hE hx

private theorem iterate_upper_bound_mono (hG : is_monotone_majorant a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => le_iterate_succ_of_le_pow hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem majorant_le_iterate_succ_1 (hG : is_monotone_majorant a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem auxiliary_power_bounds {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem le_iterate_sum_pow_one {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

end FiltrationBreakpoints

theorem uni_113 {a : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G')
    {s n k d h_loc_7326 uniform_bound_self_adjoint_integral_matrix image_mem_span Hc g1 NormalizedWeightCoordinates h_loc_384 km lift_compatibility_of_intertwining : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (h_lt_820 : h_loc_7326 ≤ s)
    (hsa : uniform_bound_self_adjoint_integral_matrix = s + a) (h_le_396 : image_mem_span = s + n * k)
    (h_loc_1738 : Hc = NumberFieldPolynomials_7.derivation_iterate_bound.four_term_bounds.height_growth_bound_1 G uniform_bound_self_adjoint_integral_matrix) (hg1 : g1 = Hc + uniform_bound_self_adjoint_integral_matrix + n * k)
    (h_loc_4948 : NormalizedWeightCoordinates ≤ G g1) (h_loc_6318 : h_loc_384 = G image_mem_span + uniform_bound_self_adjoint_integral_matrix)
    (global_bound_of_local_estimates_1 : km = G h_loc_384 + NormalizedWeightCoordinates + 2 * d * uniform_bound_self_adjoint_integral_matrix * uniform_bound_self_adjoint_integral_matrix + d * uniform_bound_self_adjoint_integral_matrix + 2 * uniform_bound_self_adjoint_integral_matrix + k + 1)
    (hg3 : lift_compatibility_of_intertwining = km + G image_mem_span + 8 * (uniform_bound_self_adjoint_integral_matrix * uniform_bound_self_adjoint_integral_matrix) + 8 * uniform_bound_self_adjoint_integral_matrix + 8) :
    G lift_compatibility_of_intertwining + (2 * d * h_loc_7326 + 1) * ((2 * (d + 1) * NormalizedWeightCoordinates + 1) * s) ≤ G' s := by
  have hG : is_monotone_majorant a G := hS.1
  have mono := iterate_upper_bound_mono (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have matrix_comparison_of_local_data : k ≤ G^[0] s := hk
  have h_le_5219 : uniform_bound_self_adjoint_integral_matrix ≤ G^[1] s := by
    rw [hsa]
    exact le_iterate_succ_of_le_pow hG 0 (by norm_num)
      (abs_add_pow_le (by omega) (auxiliary_power_bounds hs0) (le_iterate_sum_pow_one le_rfl))
  have h_le_1476 : image_mem_span ≤ G^[1] s := by
    rw [h_le_396]
    exact le_iterate_succ_of_le_pow hG 0 (by norm_num) (abs_add_pow_le (by omega) (auxiliary_power_bounds hs0)
      (mul_le_pow_add_of_le_pow_4 (le_iterate_sum_pow_one hn) (auxiliary_power_bounds matrix_comparison_of_local_data)))
  have h_le_1867 : G image_mem_span ≤ G^[2] s := majorant_le_iterate_succ_1 hG h_le_1476
  have h_le_2844 : G uniform_bound_self_adjoint_integral_matrix ≤ G^[2] s := majorant_le_iterate_succ_1 hG h_le_5219
  have h_le_6427 : uniform_bound_self_adjoint_integral_matrix ≤ G^[2] s := h_le_5219.trans (mono (by norm_num))
  have valuation_condition_of_analytic_hypotheses : k ≤ G^[2] s := matrix_comparison_of_local_data.trans (mono (by norm_num))
  have differential_field_condition_11 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := auxiliary_power_bounds (a := a) h_le_6427
  have coordinate_field_condition_reindex := auxiliary_power_bounds (a := a) h_le_2844
  have definable_formula_exists_arrays := abs_add_pow_le differential_field_condition_11 (abs_add_pow_le differential_field_condition_11 p1 pS) (mul_le_pow_add_of_le_pow_4 pS pS)
  have eva_104 := mul_le_pow_add_of_le_pow_4 coordinate_field_condition_reindex definable_formula_exists_arrays
  have definable_exists_finite_coefficient_data := abs_add_pow_le differential_field_condition_11 (abs_add_pow_le differential_field_condition_11 p1 eva_104) (mul_le_pow_add_of_le_pow_4 pS pS)
  have normal_level_polynomial_bound := abs_add_pow_le differential_field_condition_11 (mul_le_pow_add_of_le_pow_4 (abs_add_pow_le differential_field_condition_11 pS p1) definable_exists_finite_coefficient_data) eva_104
  have h_loc_21529 : Hc = (uniform_bound_self_adjoint_integral_matrix + 1) * (1 + G uniform_bound_self_adjoint_integral_matrix * (1 + uniform_bound_self_adjoint_integral_matrix + uniform_bound_self_adjoint_integral_matrix * uniform_bound_self_adjoint_integral_matrix) + uniform_bound_self_adjoint_integral_matrix * uniform_bound_self_adjoint_integral_matrix) +
      G uniform_bound_self_adjoint_integral_matrix * (1 + uniform_bound_self_adjoint_integral_matrix + uniform_bound_self_adjoint_integral_matrix * uniform_bound_self_adjoint_integral_matrix) := by rw [h_loc_1738]; rfl
  have h_le_3223 : g1 ≤ G^[3] s := by
    rw [hg1, h_loc_21529]
    exact le_iterate_succ_of_le_pow hG 2 (by norm_num) (abs_add_pow_le differential_field_condition_11 (abs_add_pow_le differential_field_condition_11 normal_level_polynomial_bound pS)
      (mul_le_pow_add_of_le_pow_4 (le_iterate_sum_pow_one hn) (auxiliary_power_bounds valuation_condition_of_analytic_hypotheses)))
  have h_le_5295 : h_loc_384 ≤ G^[3] s := by
    rw [h_loc_6318]
    exact le_iterate_succ_of_le_pow hG 2 (by norm_num) (abs_add_pow_le differential_field_condition_11 (auxiliary_power_bounds h_le_1867) pS)
  have h_le_5202 : NormalizedWeightCoordinates ≤ G^[4] s := h_loc_4948.trans (majorant_le_iterate_succ_1 hG h_le_3223)
  have h_le_4458 : G h_loc_384 ≤ G^[4] s := majorant_le_iterate_succ_1 hG h_le_5295
  have h_le_176 : uniform_bound_self_adjoint_integral_matrix ≤ G^[4] s := h_le_5219.trans (mono (by norm_num))
  have h_le_8537 : k ≤ G^[4] s := matrix_comparison_of_local_data.trans (mono (by norm_num))
  have h_le_1065 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have h_le_2482 : h_loc_7326 ≤ G^[4] s := h_lt_820.trans (hs0.trans (mono (by norm_num)))
  have coordinate_norm_bound_1 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have r2 : 2 ≤ (a + G^[4] s + 2) ^ 1 := by rw [pow_one]; omega
  have pow_100 := le_iterate_sum_pow_one (G := G) (s := s) (i := 4) hd
  have coordinate_relation_splitting := auxiliary_power_bounds (a := a) h_le_176
  have h_le_4592 : km ≤ G^[5] s := by
    rw [global_bound_of_local_estimates_1]
    have t1 := abs_add_pow_le coordinate_norm_bound_1 (auxiliary_power_bounds h_le_4458) (auxiliary_power_bounds h_le_5202)
    have t2 := abs_add_pow_le coordinate_norm_bound_1 t1 (mul_le_pow_add_of_le_pow_4 (mul_le_pow_add_of_le_pow_4 (mul_le_pow_add_of_le_pow_4 r2 pow_100) coordinate_relation_splitting) coordinate_relation_splitting)
    have matrix_submodule_bound_combined := abs_add_pow_le coordinate_norm_bound_1 (abs_add_pow_le coordinate_norm_bound_1 t2 (mul_le_pow_add_of_le_pow_4 pow_100 coordinate_relation_splitting)) (mul_le_pow_add_of_le_pow_4 r2 coordinate_relation_splitting)
    exact le_iterate_succ_of_le_pow hG 4 (by norm_num) (abs_add_pow_le coordinate_norm_bound_1 (abs_add_pow_le coordinate_norm_bound_1 matrix_submodule_bound_combined (auxiliary_power_bounds h_le_8537)) r1)
  have x1 := abs_add_pow_le coordinate_norm_bound_1 (mul_le_pow_add_of_le_pow_4 (mul_le_pow_add_of_le_pow_4 r2 pow_100) (auxiliary_power_bounds h_le_2482)) r1
  have deformed_anticommutator := abs_add_pow_le coordinate_norm_bound_1 (mul_le_pow_add_of_le_pow_4 (mul_le_pow_add_of_le_pow_4 r2 (abs_add_pow_le coordinate_norm_bound_1 pow_100 r1)) (auxiliary_power_bounds h_le_5202)) r1
  have h_le_7900 : (2 * d * h_loc_7326 + 1) * ((2 * (d + 1) * NormalizedWeightCoordinates + 1) * s) ≤ G^[5] s :=
    le_iterate_succ_of_le_pow hG 4 (by norm_num) (mul_le_pow_add_of_le_pow_4 x1 (mul_le_pow_add_of_le_pow_4 deformed_anticommutator (auxiliary_power_bounds h_le_1065)))
  have h_le_5823 : G image_mem_span ≤ G^[5] s := h_le_1867.trans (mono (by norm_num))
  have h_le_5785 : uniform_bound_self_adjoint_integral_matrix ≤ G^[5] s := h_le_5219.trans (mono (by norm_num))
  have differential_field_condition_1 : 2 ≤ a + G^[5] s + 2 := by omega
  have valuation_data_of_base : 8 ≤ (a + G^[5] s + 2) ^ 3 := by
    have := Nat.pow_le_pow_left differential_field_condition_1 3
    norm_num at this
    exact this
  have residue_parameter_endomorphism := auxiliary_power_bounds (a := a) h_le_5785
  have h_le_2316 : lift_compatibility_of_intertwining ≤ G^[6] s := by
    rw [hg3]
    exact le_iterate_succ_of_le_pow hG 5 (by norm_num) (abs_add_pow_le differential_field_condition_1 (abs_add_pow_le differential_field_condition_1 (abs_add_pow_le differential_field_condition_1 (abs_add_pow_le differential_field_condition_1
      (auxiliary_power_bounds h_le_4592) (auxiliary_power_bounds h_le_5823)) (mul_le_pow_add_of_le_pow_4 valuation_data_of_base (mul_le_pow_add_of_le_pow_4 residue_parameter_endomorphism residue_parameter_endomorphism))) (mul_le_pow_add_of_le_pow_4 valuation_data_of_base residue_parameter_endomorphism)) valuation_data_of_base)
  have h_le_8016 : G lift_compatibility_of_intertwining ≤ G^[7] s := majorant_le_iterate_succ_1 hG h_le_2316
  have h_le_3515 : (2 * d * h_loc_7326 + 1) * ((2 * (d + 1) * NormalizedWeightCoordinates + 1) * s) ≤ G^[7] s :=
    h_le_7900.trans (mono (by norm_num))
  have h_loc_9582 : G lift_compatibility_of_intertwining + (2 * d * h_loc_7326 + 1) * ((2 * (d + 1) * NormalizedWeightCoordinates + 1) * s) ≤ G^[8] s :=
    le_iterate_succ_of_le_pow hG 7 (by norm_num) (abs_add_pow_le (by omega) (auxiliary_power_bounds h_le_8016) (auxiliary_power_bounds h_le_3515))
  exact (h_loc_9582.trans (mono (by norm_num : 8 ≤ 9))).trans (hS.2 s)

theorem power_mul_le_power_of_add_le {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

theorem polynomial_size_product_bound_1 {P P' sz d h_loc_7326 NormalizedWeightCoordinates : ℕ} {δ h_arg_8200 : ℝ} (hP : 1 ≤ P)
    (h_loc_11426 : 1 ≤ sz) (h_le_5167 : 1 ≤ (sz : ℝ) * δ) (h_le_3571 : 1 ≤ (P : ℝ) * h_arg_8200)
    (h_lt_646 : P * (2 * d * h_loc_7326 + 1) * ((2 * (d + 1) * NormalizedWeightCoordinates + 1) * sz) ≤ P') :
    ∃ family_projection_1 : ℝ, 1 ≤ P' * family_projection_1 ∧ 0 < family_projection_1 ∧ family_projection_1 ≤ 1 ∧ family_projection_1 ≤ h_arg_8200 ∧ 2 * d * h_loc_7326 * family_projection_1 ≤ h_arg_8200 ∧
      ((d : ℝ) + 1) * NormalizedWeightCoordinates * family_projection_1 ≤ δ / 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = P * (2 * d * h_loc_7326 + 1) * ((2 * (d + 1) * NormalizedWeightCoordinates + 1) * sz) := ⟨_, rfl⟩
  have h_lt_849 : 0 < B := by
    rw [hB]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have h_loc_22355 : (0 : ℝ) < B := by exact_mod_cast h_lt_849
  have h_loc_24475 : (B : ℝ) = P * (2 * d * h_loc_7326 + 1) * ((2 * (d + 1) * NormalizedWeightCoordinates + 1) * sz) := by
    rw [hB]; push_cast; ring
  have h_le_5234 : 0 < h_arg_8200 := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg P)
  have h_loc_14557 : (1 : ℝ) ≤ sz := by exact_mod_cast h_loc_11426
  have continuous_matrix_eq : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hX1 : (1 : ℝ) ≤ (2 * (d + 1) * NormalizedWeightCoordinates + 1) * sz :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) h_loc_14557
  have h_le_6454 : (1 : ℝ) ≤ P * (2 * d * h_loc_7326 + 1) :=
    one_le_mul_of_one_le_of_one_le continuous_matrix_eq (le_add_of_nonneg_left (by positivity))
  have hm : 1 / (B : ℝ) ≤ h_arg_8200 / (2 * d * h_loc_7326 + 1) := by
    rw [div_le_div_iff₀ h_loc_22355 (by positivity), one_mul, h_loc_24475]
    have h1 : (1 : ℝ) * (2 * d * h_loc_7326 + 1) * 1 ≤
        (P * h_arg_8200) * (2 * d * h_loc_7326 + 1) * ((2 * (d + 1) * NormalizedWeightCoordinates + 1) * sz) := by
      gcongr
    linarith
  refine ⟨1 / B, ?_, by positivity, ?_,
    hm.trans (div_le_self h_le_5234.le (le_add_of_nonneg_left (by positivity))), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ h_loc_22355, one_mul]
    exact_mod_cast hB ▸ h_lt_646
  · rw [div_le_one h_loc_22355]; exact_mod_cast h_lt_849
  · have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this + h0
  · have hm : 1 / (B : ℝ) ≤ δ / (2 * (d + 1) * NormalizedWeightCoordinates + 1) := by
      rw [div_le_div_iff₀ h_loc_22355 (by positivity), one_mul, h_loc_24475]
      have h1 : (1 : ℝ) * (2 * (d + 1) * NormalizedWeightCoordinates + 1) * 1 ≤
          (P * (2 * d * h_loc_7326 + 1)) * (2 * (d + 1) * NormalizedWeightCoordinates + 1) * (sz * δ) := by
        gcongr
      linarith
    have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this / 2 + h0 / 2
end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
