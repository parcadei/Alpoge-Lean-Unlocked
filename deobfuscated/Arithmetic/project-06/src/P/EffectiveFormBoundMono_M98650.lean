import P.IntegralMatrixWitness_M46906
import P.HeightSumLeSumHeightAddLogTwo_M48747

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition Height
open w_arith.V w_arith.V.is_adapted_family
open w_arith.V.is_adapted_family.witt_discriminant_condition w_arith.V.is_adapted_family.analytic_image_condition_3
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

private theorem effective_form_bound_mono {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem height_polynomial_bound_mono {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : height_polynomial_bound g P) (hg : g ≤ g') : height_polynomial_bound g' P :=
  ⟨h.1.trans hg, fun j => effective_form_bound_mono (h.2 j) hg⟩

private theorem genus_condition_mono {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : SeparatingFormFamily γ ι ζ φ} (h : invariant_family_polynomial_bounds g 𝒜)
    (hg : g ≤ g') : invariant_family_polynomial_bounds g' 𝒜 :=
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

private theorem uni_113 {a : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G')
    {s n k d h_loc_7326 uniform_bound_self_adjoint_integral_matrix image_mem_span Hc g1 NormalizedWeightCoordinates h_loc_384 km lift_compatibility_of_intertwining : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (h_lt_820 : h_loc_7326 ≤ s)
    (hsa : uniform_bound_self_adjoint_integral_matrix = s + a) (h_le_396 : image_mem_span = s + n * k)
    (h_loc_1738 : Hc = w_arith.IndependentTriple.four_term_bounds.height_growth_bound_1 G uniform_bound_self_adjoint_integral_matrix) (hg1 : g1 = Hc + uniform_bound_self_adjoint_integral_matrix + n * k)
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

private theorem power_mul_le_power_of_add_le {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

private theorem polynomial_size_product_bound_1 {P P' sz d h_loc_7326 NormalizedWeightCoordinates : ℕ} {δ h_arg_8200 : ℝ} (hP : 1 ≤ P)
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

theorem polynomial_height_condition_holds_11 : bihomogeneous_height_condition := by
  intro a G G' hS bounded_representation_of_valuation_tests merge presentation_relation input h_arg_3389 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn h_arg_1423 h_arg_10366 h_loc_17562 hsize hcover h_le_5167 h_mem_990 h_ne_zero_839
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws := number_field_polynomial_bound_holds_6
  obtain ⟨-, -, denominator⟩ := number_field_polynomial_bounds_hold number_field_polynomial_bound_holds_6
  have h_loc_11426 : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at h_le_5167; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have h_le_5291 : card γ ≤ sz := by omega
  obtain ⟨uniform_bound_self_adjoint_integral_matrix, hsa⟩ : ∃ uniform_bound_self_adjoint_integral_matrix : ℕ, uniform_bound_self_adjoint_integral_matrix = sz + a := ⟨_, rfl⟩
  have h_le_5105 : sz ≤ uniform_bound_self_adjoint_integral_matrix := by omega
  have h_le_400 : card γ ≤ uniform_bound_self_adjoint_integral_matrix := by omega
  have h_le_7827 : card (σ ⊕ ν) ≤ uniform_bound_self_adjoint_integral_matrix := by rw [Fintype.card_sum]; omega
  obtain ⟨image_mem_span, h_le_396⟩ : ∃ image_mem_span : ℕ, image_mem_span = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, h_arg_1545, h_loc_11972, hnum, hpres⟩ :=
    presentation_relation γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e image_mem_span hW (by omega) (genus_condition_mono hcover (by omega))
  obtain ⟨h_loc_384, h_loc_6318⟩ : ∃ h_loc_384 : ℕ, h_loc_384 = G image_mem_span + uniform_bound_self_adjoint_integral_matrix := ⟨_, rfl⟩
  obtain ⟨Hc, h_loc_1738⟩ : ∃ Hc : ℕ, Hc = w_arith.IndependentTriple.four_term_bounds.height_growth_bound_1 G uniform_bound_self_adjoint_integral_matrix := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + uniform_bound_self_adjoint_integral_matrix + n * k := ⟨_, rfl⟩
  obtain ⟨NormalizedWeightCoordinates, h_arg_906, h_loc_4948⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, global_bound_of_local_estimates_1⟩ : ∃ km : ℕ, km = G h_loc_384 + NormalizedWeightCoordinates + 2 * d * uniform_bound_self_adjoint_integral_matrix * uniform_bound_self_adjoint_integral_matrix + d * uniform_bound_self_adjoint_integral_matrix + 2 * uniform_bound_self_adjoint_integral_matrix + k + 1 :=
    ⟨_, rfl⟩
  have h_loc_213 : G h_loc_384 ≤ km := by omega
  have h_le_515 : k + 1 ≤ km := by omega
  have h_lt_412 : 0 < km := by omega
  have h_loc_21313 : (NormalizedWeightCoordinates : ℝ) ≤ km := by exact_mod_cast (show NormalizedWeightCoordinates ≤ km by omega)
  have det_ne_zero_1 : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * uniform_bound_self_adjoint_integral_matrix * uniform_bound_self_adjoint_integral_matrix :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h_le_7827) h_le_5105
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have h_loc_24560 : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * uniform_bound_self_adjoint_integral_matrix := Nat.mul_le_mul_left _ h_le_400
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have h_loc_21150 : (0 : ℝ) < km := by exact_mod_cast h_lt_412
  have h_loc_21883 : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ h_loc_21150 two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨lift_compatibility_of_intertwining, hg3⟩ : ∃ lift_compatibility_of_intertwining : ℕ, lift_compatibility_of_intertwining = km + G image_mem_span + 8 * (uniform_bound_self_adjoint_integral_matrix * uniform_bound_self_adjoint_integral_matrix) + 8 * uniform_bound_self_adjoint_integral_matrix + 8 := ⟨_, rfl⟩
  have h_loc_16641 : n + km + d + e + card (Option γ) + card (IndependentTriple (σ ⊕ ν) φ) + card (pol_104 ζ φ) +
      card (Option σ) ≤ lift_compatibility_of_intertwining := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (uniform_bound_self_adjoint_integral_matrix * uniform_bound_self_adjoint_integral_matrix) := by
      have := Nat.mul_le_mul (show card φ ≤ uniform_bound_self_adjoint_integral_matrix by omega) (show card ζ ≤ uniform_bound_self_adjoint_integral_matrix by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (uniform_bound_self_adjoint_integral_matrix * uniform_bound_self_adjoint_integral_matrix) := by omega
    omega
  have h_loc_6959 : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨h_arg_8200, h_le_3571, h_arg_723⟩ := bounded_representation_of_valuation_tests (Option γ) (IndependentTriple (σ ⊕ ν) φ) (pol_104 ζ φ) (Option σ) den
    num IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) n km d e lift_compatibility_of_intertwining Q r h_loc_6959 hn h_lt_412 h_loc_16641
    (effective_form_bound_mono h_arg_1545 (by omega)) (fun l => effective_form_bound_mono (hnum l) (by omega)) h_ne_zero_839
  have hE := uni_113 hS (h_loc_7326 := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) h_le_5291 hsa h_le_396 h_loc_1738 hg1 h_arg_906 h_loc_6318 global_bound_of_local_estimates_1 hg3
  have h_lt_646 : (Q + 2) ^ G lift_compatibility_of_intertwining * (2 * d * card γ + 1) * ((2 * (d + 1) * NormalizedWeightCoordinates + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact power_mul_le_power_of_add_le hE
  have h_le_5550 : 1 ≤ (((Q + 2) ^ G lift_compatibility_of_intertwining : ℕ) : ℝ) * h_arg_8200 := by push_cast; exact h_le_3571
  obtain ⟨family_projection_1, h_arg_5315, h_lt_546, h_le_7990, h_le_193, h_le_418, h_loc_320⟩ :=
    polynomial_size_product_bound_1 (Nat.one_le_pow _ _ (by omega)) h_loc_11426 h_le_5167 h_le_5550 h_lt_646
  refine ⟨family_projection_1, by push_cast at h_arg_5315; exact h_arg_5315, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc h_loc_16547 theta_pos_1 hD scaled_root_bound hβ hfin hinf horder
  have h_le_2929 : number_field_log_bound F ≤ family_projection_1 * J := hdisc
  have h_le_1291 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1
  have h_loc_16021 : 0 < J := pos_of_mul_pos_right (by linarith) h_lt_546.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left h_loc_16021.le h_le_7990
    linarith
  have h_le_323 : number_field_log_bound F ≤ J := h_le_2929.trans (mul_le_of_le_one_left h_loc_16021.le h_le_7990)
  have h_loc_18220 : ∀ x : 𝓞 F, 0 ≤ lie_hom_of_commutator x := fun x => ((exists_bihomogeneous_coordinates F).2 x 0).2.2.2.1
  have h_loc_12947 : ∀ m : ℤ, lie_hom_of_commutator (m : 𝓞 F) = derivation_finset_prod m := fun m => ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_le_3681 : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right h_mem_990 h_loc_16021.le
  have h_loc_8942 : (sz : ℝ) * J ≤ uniform_bound_self_adjoint_integral_matrix * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_5105) h_loc_16021.le
  have h_loc_7048 : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left h_loc_16021.le h_le_7990)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (h_loc_16547 l).trans h_le_3681
  have h_le_4930 : ht ϑ ≤ sz * J := theta_pos_1.trans h_le_3681
  have hquot : ∀ P, height_polynomial_bound sz P → ht (eval_polynomial_mv_polynomial c t ϑ P / eval_nested_mv_polynomial c t 𝒜.D) ≤ Hc * J :=
    fun P hP => h_loc_1738 ▸ w_arith.IndependentTriple.four_term_bounds.bounded_polynomial_height_estimate quot (effective_form_bound_mono hcover.1 h_le_5105)
      (height_polynomial_bound_mono hP h_le_5105) h_le_400 h_le_7827 c t ϑ J hJ1 h_loc_7048 (fun l => (htJ l).trans h_loc_8942)
      (h_le_4930.trans h_loc_8942)
  have hz : ∀ f i, ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have h_ne_zero_376 : ∀ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D ≠ 0 ∧
      ht (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨UnitRatioConditions, derivation_expansion_with_integral_remainder, h_arg_13163, h_arg_5703, hyc⟩ := denominator F γ c
  obtain ⟨GeometricallyPrimeLinearPresentation, matrix_condition_of_principal_part, h_arg_11125, h_arg_3687, field_condition_of_dehomogenization_1⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (family_projection_1 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, family_projection_1 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (h_loc_16547 l).trans h_le_3681
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_le_3247 : Real.log UnitRatioConditions ≤ d * (Fintype.card γ * (family_projection_1 * J)) := by
    rw [← hdR]; exact h_arg_5703.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have h_le_3845 : ∀ g, lie_hom_of_commutator (derivation_expansion_with_integral_remainder g) ≤ 2 * d * (Fintype.card γ * (family_projection_1 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have h_le_6854 : Real.log GeometricallyPrimeLinearPresentation ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact h_arg_3687.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_le_5724 : ∀ l, lie_hom_of_commutator (matrix_condition_of_principal_part l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (field_condition_of_dehomogenization_1 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have h_loc_6633 : lie_hom_of_commutator (UnitRatioConditions : 𝓞 F) = Real.log UnitRatioConditions := by
    rw [← log_int_cast_nat UnitRatioConditions h_arg_13163, ← h_loc_12947]; norm_cast
  have h_loc_21725 : lie_hom_of_commutator (GeometricallyPrimeLinearPresentation : 𝓞 F) = Real.log GeometricallyPrimeLinearPresentation := by
    rw [← log_int_cast_nat GeometricallyPrimeLinearPresentation h_arg_11125, ← h_loc_12947]; norm_cast
  have h_le_6394 : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right det_ne_zero_1 h_loc_16021.le
    linarith
  obtain ⟨nn, ww, analytic_jet_coordinates, gg, U, M, μ, h_arg_11546, h_arg_10419, h_loc_16518, hyg, h_lt_461, h_arg_14643, h_loc_10578, h_le_3004, first_period_eq, h_loc_13404, h_loc_12434, hS0, local_valuation_transfer_of_variable_family,
    hnorm⟩ :=
    h_loc_4948 F hd J (fun f i => eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D)
      (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) pa pb h_le_323 hz h_ne_zero_376 hfin hinf
  obtain ⟨pair_eq_code_of_equality, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_loc_5653 : 0 ≤ h_arg_11546 := (h_loc_18220 _).trans (h_loc_16518 pair_eq_code_of_equality true).2.1
  have h_le_7619 : 0 ≤ h_arg_10419 := (h_loc_18220 _).trans (hyg pair_eq_code_of_equality).1
  let x : IndependentTriple (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (GeometricallyPrimeLinearPresentation : 𝓞 F) matrix_condition_of_principal_part)
    (Sum.elim
      (fun q => if q.2 = 2 then analytic_jet_coordinates q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : pol_104 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let adjoint_conjugate_bracket_coordinates : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (UnitRatioConditions : 𝓞 F) derivation_expansion_with_integral_remainder
  let τ : IndependentTriple (σ ⊕ ν) φ ⊕ pol_104 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then h_arg_10419 / J else if q.2 = 3 then (km : ℝ) else h_arg_11546 / J)
        (fun j => if j = 0 then (km : ℝ) else lie_hom_of_commutator M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_arg_11546 / J)
  have hxd : ∀ f s, x (IndependentTriple.exists_denominator_of_polynomial_relation f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = analytic_jet_coordinates f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (derivation_expansion_with_integral_remainder g) = algebraMap (𝓞 F) F (UnitRatioConditions : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (matrix_condition_of_principal_part l) = algebraMap (𝓞 F) F (GeometricallyPrimeLinearPresentation : 𝓞 F) * t l
      rw [map_natCast]; exact (field_condition_of_dehomogenization_1 l).1) scaled_root_bound
  dsimp only at hP
  obtain ⟨h_arg_3665, -, h_arg_4236⟩ := hP
  have h_loc_8291 := fun j s => triple_coordinate_term_eq_sum (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (eval_nested_mv_polynomial c t 𝒜.D)
    (fun f => eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ (n * k) /
        (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (analytic_jet_coordinates f : F) * nn f true ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have root_relations : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (IndependentTriple.exists_denominator_of_polynomial_relation f false)) ^ (n * k) /
        (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) / eval_nested_mv_polynomial c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have height_bound_prod : ∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have eva_108 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_arg_3665.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (eva_108 (Nat.cast_ne_zero.mpr h_arg_13163.ne'))
    · exact isUnit_iff_ne_zero.mpr (eva_108 (Nat.cast_ne_zero.mpr h_arg_11125.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (eva_108 (h_loc_16518 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (eva_108 h_loc_10578)
      · exact isUnit_iff_ne_zero.mpr (eva_108 first_period_eq)
    · rw [h_loc_8291, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero height_bound_prod hS0)
  have hden : algebraMap (𝓞 F) F (eval_nested_mv_polynomial c' x den) =
      eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    algebra_map_eval_nested_mv_polynomial _ _ _
  have hrel := (h_arg_4236 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change eval_nested_mv_polynomial c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (eval_polynomial_mv_polynomial c t ϑ (𝒜.z f i) / eval_nested_mv_polynomial c t 𝒜.D) := ((h_loc_16518 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_loc_8291, h_loc_8291, hS, root_relations]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, eval_polynomial_mv_polynomial c t ϑ (𝒜.β f)) * local_valuation_transfer_of_variable_family⟩
  have h_loc_581 : (NormalizedWeightCoordinates : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right h_loc_21313 h_loc_16021.le
  have h_loc_7048 : 2 * ((d : ℝ) * (Fintype.card γ * (family_projection_1 * J))) ≤ h_arg_8200 * J := by
    have := mul_le_mul_of_nonneg_right h_le_418 h_loc_16021.le
    linear_combination this
  have h_le_5131 : 0 ≤ (d : ℝ) * (Fintype.card γ * (family_projection_1 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ArithmeticCoordinateBounds den num km h_arg_8200 J c' adjoint_conjugate_bracket_coordinates τ (UnitRatioConditions : ℤ) := by
    refine ⟨h_le_2929.trans (mul_le_mul_of_nonneg_right ?_ h_loc_16021.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact h_le_193
    · intro o
      cases o with
      | none =>
        change lie_hom_of_commutator (UnitRatioConditions : 𝓞 F) ≤ h_arg_8200 * J
        rw [h_loc_6633]
        linear_combination h_le_3247 + h_le_5131 + h_loc_7048
      | some g =>
        change lie_hom_of_commutator (derivation_expansion_with_integral_remainder g) ≤ h_arg_8200 * J
        linear_combination h_le_3845 g + h_loc_7048
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator (GeometricallyPrimeLinearPresentation : 𝓞 F) ≤ km * J
          rw [h_loc_21725]
          linear_combination h_le_6854 + hpost + h_le_6394
        | some l =>
          exact ⟨(h_le_5724 l).trans h_le_6394, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (nn f false) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f false).2.1
          · change h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (nn f true) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f true).2.1
          · change h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (analytic_jet_coordinates f) ≤ h_arg_10419 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (hyg f).1
          · change h_arg_10419 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_arg_14643.trans h_loc_581
        · refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator (gg f) ≤ km * J
          exact (hyg f).2.trans h_loc_581
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator U ≤ km * J
          exact h_le_3004.trans h_loc_581
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator M ≤ lie_hom_of_commutator M / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']
          · change lie_hom_of_commutator M / J ≤ km
            rw [div_le_iff₀ h_loc_16021]
            exact (h_loc_13404.trans (mul_le_mul_of_nonneg_left h_le_323 (Nat.cast_nonneg NormalizedWeightCoordinates))).trans h_loc_581
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator μ ≤ km * J
          exact h_loc_12434.trans h_loc_581
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (ww f s i) ≤ h_arg_11546 / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact ((h_loc_16518 f s).2.2 i).2
          · change h_arg_11546 / J ≤ km
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_581
    · intro h0
      have h_loc_23187 : eval_nested_mv_polynomial c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h_loc_23187, map_zero])
    · intro l
      change eval_nested_mv_polynomial c' x den * w' l = eval_nested_mv_polynomial c' x (num l)
      apply inj
      rw [map_mul, hden, algebra_map_eval_nested_mv_polynomial]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr h_arg_13163.ne', ?_⟩
      rw [log_int_cast_nat UnitRatioConditions h_arg_13163]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h_loc_16021.le h_le_7990)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right h_loc_24560 h_loc_16021.le
      linear_combination h_le_3247 + h1 + h2
  have h_le_8437 : 0 ≤ lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J) := by
    have := h_loc_18220 M
    positivity
  have h_loc_14545 : ((d : ℝ) * (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) + 1 / km) * J ≤
      derivation_finset_prod (Algebra.norm ℤ (adjoint_conjugate_bracket_coordinates (.inl (.inr (.inr 0))))) := by
    change _ ≤ derivation_finset_prod (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) + 1 / km) * J =
        d * lie_hom_of_commutator M + d * (h_arg_10419 + ((n * k : ℕ) : ℝ) * h_arg_11546) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * lie_hom_of_commutator M ≤ d * (NormalizedWeightCoordinates * number_field_log_bound F) := mul_le_mul_of_nonneg_left h_loc_13404 (Nat.cast_nonneg d)
    have h_loc_24678 : ((d : ℝ) + 1) * NormalizedWeightCoordinates * number_field_log_bound F ≤ ((d : ℝ) + 1) * NormalizedWeightCoordinates * (family_projection_1 * J) :=
      mul_le_mul_of_nonneg_left h_le_2929 (by positivity)
    have h_c : ((d : ℝ) + 1) * NormalizedWeightCoordinates * family_projection_1 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_loc_320 h_loc_16021.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_loc_21883 h_loc_16021.le
    linear_combination hnorm + horder + h_a + h_loc_24678 + h_c + h_e
  have extended_function_family : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (UnitRatioConditions : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p), witt_homogeneous_certificate p _ n (specialize (s ∘ c') den)
        (fun l => specialize (s ∘ c') (num l)) IndependentTriple.exists_torsion_scalar_translate (.inr (.inr 0)) τ
        (lie_hom_of_commutator M / J + h_arg_10419 / J + ((n * k : ℕ) : ℝ) * (h_arg_11546 / J)) e km := by
    intro p _ hp h_loc_6042 s
    have h_loc_10833 : ¬ p ∣ UnitRatioConditions := fun h => h_loc_6042 (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (UnitRatioConditions : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (UnitRatioConditions : WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff 0 =
          WittVector.constantCoeff (UnitRatioConditions : WittVector p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => h_loc_10833 ((CharP.cast_eq_zero_iff (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p UnitRatioConditions).mp h0)
    have hu : s (UnitRatioConditions : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_exists_135 := specialization_of_cleared_denominators hI UnitRatioConditions derivation_expansion_with_integral_remainder (fun g => (hyc g).1) s _ hu
    have himp := h_loc_17562 p (by omega) _ h_exists_135
    have h_loc_17032 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g)) := fun g => by
      change s (derivation_expansion_with_integral_remainder g) = s (UnitRatioConditions : 𝓞 F) * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ≤ h_arg_11546 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ h_arg_10419 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_arg_11546 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨pair_eq_code_of_equality⟩
    exact input γ σ ν ζ φ 𝒜 n k e h_loc_384 den cof num hn hW hpres (by omega)
      (genus_condition_mono hcover (by omega)) (effective_form_bound_mono h_arg_1545 (by omega))
      (effective_form_bound_mono h_loc_11972 (by omega)) (fun l => effective_form_bound_mono (hnum l) (by omega)) p (s ∘ c') _
      h_loc_17032 himp τ (h_arg_11546 / J) (h_arg_10419 / J) (div_nonneg h_loc_5653 h_loc_16021.le) hτ km h_loc_213
  have complex_function_pairing := h_arg_723 F hd J _ c' adjoint_conjugate_bracket_coordinates τ (UnitRatioConditions : ℤ) exists_ad_nilpotent_eigenvector_of_row_pairings h_le_8437 h_loc_14545 extended_function_family
  exact normalized_integral_coordinates exists_bihomogeneous_coordinates _ (GeometricallyPrimeLinearPresentation : 𝓞 F) (Nat.cast_ne_zero.mpr h_arg_11125.ne')
    (fun l => matrix_condition_of_principal_part (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (field_condition_of_dehomogenization_1 (.inl l)).1) complex_function_pairing

end w_arith.V.CoprimeSumHypotheses

