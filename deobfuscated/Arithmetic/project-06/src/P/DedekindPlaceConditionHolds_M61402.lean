import P.FinitePolynomialSystemEstimate_M03184
import P.ExistsSubsetShiftOfNormLe_M66270
import P.HouseLeExpHeight_M84576
import P.LogDegreeBoundLeTwiceHeight_M31947
import P.OneLeLogarithmicFieldHeight_M39189

noncomputable section
namespace w_arith.IntegralPoints_1.AllDegrees_1
open NumberField Polynomial w_arith.IntegralPoints_1.ProjectiveImageCriterion w_arith.IntegralPoints_1.AllDegrees_1.ProjectiveImageCriterion
open translated_modular_norm (lie_hom_of_commutator)
open AllDegreesForm_1 (logarithmic_field_height)

theorem two_mul_succ_le_exp_field_height {F : Type} [Field F] [NumberField F] {j : ℕ}
    (hj : j ≤ Module.finrank ℚ F) : 2 * ((j : ℝ) + 1) ≤ Real.exp (2 * logarithmic_field_height F) := by
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_lt_840 : (j : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast hj
  have exh_100 := Real.log_nonneg exists_normalized_moment_derivative
  have hr := AllDegreesForm_1.log_discriminant_nonneg_3 F
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have intertwine_transformed_operator : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc 2 * ((j : ℝ) + 1) ≤ 4 * Module.finrank ℚ F := by linarith
    _ ≤ Real.exp 2 * Real.exp (Real.log (Module.finrank ℚ F)) := by
        rw [Real.exp_log (by linarith)]
        exact mul_le_mul_of_nonneg_right intertwine_transformed_operator (by linarith)
    _ = Real.exp (2 + Real.log (Module.finrank ℚ F)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * logarithmic_field_height F) := by
        refine Real.exp_le_exp.2 ?_
        unfold logarithmic_field_height
        linarith

theorem dedekind_place_condition_holds_1 : ProjectiveImageCriterion := by
  intro a N l F _ _ G s t hD hirr hat
  classical
  have exists_weighted_homogeneous_monic_relation := hD.shape.deg
  have hN2 := hD.N2
  have harnack_imaginary_part := hD.a1
  have hN1 : 1 ≤ N := by omega
  have hD1 : Data_1 a N 0 (finite_polynomial_system_estimate (l : F) G) := data_shear_to_zero hD
  have hat_apply_scaled : D.aeval_section_eq_inv_smul (finite_polynomial_system_estimate (l : F) G) t (s + l * t) = 0 := by rw [eval_shear_cancel]; exact hat
  have h_irred_47 := irreducible_map_shear (algebraMap F (AlgebraicClosure F)) hirr (l : F)
  obtain ⟨j, h_loc_2026, -, hw⟩ := w_arith.D.integral_house_bound.exists_subset_shift_of_norm_le t (1 : F[X]) one_ne_zero
  have h_loc_24216 : j ≤ Module.finrank ℚ F := by simpa using h_loc_2026
  obtain ⟨m, y, hm0, hlm, hy⟩ := AllDegreesForm_1.finite_place_condition_holds_3 F ((_ : ℕ) × ℕ)
    (G.support.sigma fun i => (G.coeff i).support) (fun p => (G.coeff p.1).coeff p.2)
  have hsum : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support), AbcStatement_1.ht ((G.coeff p.1).coeff p.2) =
      bivariate_height G := by
    rw [Finset.sum_sigma]
    rfl
  rw [hsum] at hlm hy
  have hfe := AllDegreesForm_1.one_le_logarithmic_field_height (F := F)
  have h_loc_10119 : ∀ f : F[X], 0 ≤ w_arith.D.hU_1 f := fun f => Finset.sum_nonneg fun _ _ => w_arith.D.CommonModulusApproximation_1.abc_height_nonnegative _
  have h_le_2680 : 0 ≤ bivariate_height G := Finset.sum_nonneg fun i _ => h_loc_10119 _
  set constantZero_1 : ℝ := bivariate_height G + 2 * logarithmic_field_height F with h_arg_230
  have hB0 : 0 ≤ constantZero_1 := by rw [h_arg_230]; linarith
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  set S := (algebraMap (𝓞 F) F).range with hS
  set c : F := (m : F) with h_arg_12545
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  have hc : c ≠ 0 := fun h => hm0 (hinj (by rw [map_zero]; exact h))
  have h_loc_8925 : c ∈ S := ⟨m, rfl⟩
  have h_loc_6867 : house c ≤ Real.exp constantZero_1 := (w_arith.D.ArithmeticCoordinateBounds.house_le_exp_height m).trans (Real.exp_le_exp.2 hlm)
  have hco_100 : ∀ i k, c * (G.coeff i).coeff k ∈ S ∧ house (c * (G.coeff i).coeff k) ≤ Real.exp constantZero_1 := by
    intro i k
    by_cases hmem : (⟨i, k⟩ : (_ : ℕ) × ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · obtain ⟨hy1, hy2⟩ := hy _ hmem
      have h_loc_9324 : (y ⟨i, k⟩ : F) = c * (G.coeff i).coeff k := hy1
      rw [← h_loc_9324]
      exact ⟨⟨y _, rfl⟩, (w_arith.D.ArithmeticCoordinateBounds.house_le_exp_height _).trans (Real.exp_le_exp.2 hy2)⟩
    · have hz : (G.coeff i).coeff k = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, not_and_or, not_not] at hmem
        rcases hmem with h | h
        · rw [h, coeff_zero]
        · exact h
      rw [hz, mul_zero, h0]
      exact ⟨S.zero_mem, (Real.exp_pos _).le⟩
  have h_le_5325 : (C (C c) * G).natDegree ≤ N := (natDegree_C_mul_le _ _).trans exists_weighted_homogeneous_monic_relation.le
  have h_loc_8107 : ∀ i k, c * ((finite_polynomial_system_estimate (l : F) G).coeff i).coeff k ∈ S ∧
      house (c * ((finite_polynomial_system_estimate (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * Real.exp constantZero_1) := by
    intro i k
    have h := transformed_coeff_mem (l := l) S h_le_5325 (Real.exp_pos constantZero_1).le
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (hco_100 i k).1)
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (hco_100 i k).2) i k
    rwa [polynomial_estimate_mul, polynomial_estimate_constant, coeff_C_mul, coeff_C_mul] at h
  set extend_with_witnesses := finite_polynomial_system_estimate (l : F) G with continuous_matrix_eq
  have h_loc_18111 := hD1.shape.deg
  have h_loc_9087 := hD1.shape.monic
  set r : F := -(j : F) with hr
  set linear_independent_and_pow_smul_mem_span : F[X][X] := (extend_with_witnesses.map (shift r)).scaleRoots (C c) with hGf
  have hDf : Data_1 a N 0 linear_independent_and_pow_smul_mem_span := data_scale_roots (data_map_shift hD1 r) hc
  have h_loc_16179 : ∀ i k, (linear_independent_and_pow_smul_mem_span.coeff i).coeff k = (taylor r (extend_with_witnesses.coeff i)).coeff k * c ^ (N - i) := by
    intro i k
    rw [hGf, coeff_scaleRoots, coeff_map, natDegree_map_eq_of_injective (tower_exponent_translation r), h_loc_18111, ← C_pow,
      coeff_mul_C, twisted_shift_apply]
  have hfac : ∀ i k, i < N → (linear_independent_and_pow_smul_mem_span.coeff i).coeff k = (taylor r (C c * extend_with_witnesses.coeff i)).coeff k * c ^ (N - i - 1) := by
    intro i k hi
    have hp : c ^ (N - i) = c * c ^ (N - i - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h_loc_16179, taylor_mul, taylor_C, coeff_C_mul, hp]
    ring
  have hrS : r ∈ S := S.neg_mem (natCast_mem S j)
  have hint' : ∀ i k, (linear_independent_and_pow_smul_mem_span.coeff i).coeff k ∈ S := by
    intro i k
    rcases lt_trichotomy i N with hi | hi | hi
    · rw [hfac i k hi]
      refine S.mul_mem (coeff_taylor_mem S hrS (fun n => ?_) k) (S.pow_mem h_loc_8925 _)
      rw [coeff_C_mul]
      exact (h_loc_8107 i n).1
    · have h1 : extend_with_witnesses.coeff i = 1 := by rw [hi, ← h_loc_18111]; exact h_loc_9087.coeff_natDegree
      rw [h_loc_16179, h1, taylor_one, hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · rw [h_loc_16179, coeff_eq_zero_of_natDegree_lt (p := extend_with_witnesses) (n := i) (by omega), map_zero, coeff_zero, zero_mul]
      exact S.zero_mem
  set vector_submodule_of_matrix : ℝ := (N + 1) * ((2 * (l + 1)) ^ N * Real.exp constantZero_1) with hB1
  have h_le_712 : 0 ≤ vector_submodule_of_matrix := by positivity
  have h_loc_2879 : ∀ i k, i < N → house ((linear_independent_and_pow_smul_mem_span.coeff i).coeff k) ≤
      ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * vector_submodule_of_matrix) * Real.exp constantZero_1 ^ (N - 1) := by
    intro i k hi
    rw [hfac i k hi]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · refine house_coeff_taylor_le ?_ h_le_712 (fun n => ?_) j k
      · exact (natDegree_C_mul_le _ _).trans ((hD1.shape.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      · rw [coeff_C_mul]
        exact (h_loc_8107 i n).2
    · refine (house_pow _ _).le.trans ((pow_le_pow_left₀ (house_nonneg _) h_loc_6867 _).trans ?_)
      exact pow_le_pow_right₀ (Real.one_le_exp hB0) (by omega)
  set X : ℝ := bivariate_height G + Real.log (l + 1) + logarithmic_field_height F with hX
  have h_loc_12726 : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hbase : exists_valuation_adapted_coordinates a N 1 = 30 * a * N ^ 2 * 1 := by unfold exists_valuation_adapted_coordinates; push_cast; ring
  have h_mem_925 : (1 : ℝ) ≤ a := by exact_mod_cast harnack_imaginary_part
  have h_loc_19003 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hPR : (0 : ℝ) ≤ a * N := by positivity
  have h_loc_86 : (N : ℝ) ≤ a * N := by nlinarith
  have h_loc_13520 : 9 * ((a : ℝ) * N) ≤ exists_valuation_adapted_coordinates a N 1 ^ 3 := by
    have hb1 : 9 * ((a : ℝ) * N) ≤ exists_valuation_adapted_coordinates a N 1 := by rw [hbase]; nlinarith
    have h_loc_16787 : (1 : ℝ) ≤ exists_valuation_adapted_coordinates a N 1 := by linarith
    exact hb1.trans (le_self_pow₀ h_loc_16787 (by norm_num))
  set E : ℝ := a * N + a * N * (2 * logarithmic_field_height F) + N + N * (1 + Real.log (l + 1)) + N * constantZero_1 with hE
  have h_loc_16937 : E ≤ 9 * ((a : ℝ) * N) * X := by
    have hfX : logarithmic_field_height F ≤ X := by rw [hX]; linarith
    have h_diff_62 : Real.log ((l : ℝ) + 1) ≤ X := by rw [hX]; linarith
    have h_le_5470 : bivariate_height G ≤ X := by rw [hX]; linarith
    have shifted_commutator_sandwich_eq_zero : (a : ℝ) * N * 1 ≤ a * N * X := mul_le_mul_of_nonneg_left hX1 hPR
    have mul_106 : (a : ℝ) * N * logarithmic_field_height F ≤ a * N * X := mul_le_mul_of_nonneg_left hfX hPR
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (N : ℝ) * X ≤ a * N * X := mul_le_mul_of_nonneg_right h_loc_86 (by linarith)
    have scaled_product_le_scaled_sq : (N : ℝ) * 1 ≤ N * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
    have connected_invariant_open_comparison : (N : ℝ) * Real.log (l + 1) ≤ N * X := mul_le_mul_of_nonneg_left h_diff_62 (by linarith)
    have card_orthogonal_set_le : (N : ℝ) * bivariate_height G ≤ N * X := mul_le_mul_of_nonneg_left h_le_5470 (by linarith)
    have differential_generating_system_seven : (N : ℝ) * logarithmic_field_height F ≤ N * X := mul_le_mul_of_nonneg_left hfX (by linarith)
    rw [hE, h_arg_230]
    nlinarith
  have height_bound_prod : ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * vector_submodule_of_matrix) * Real.exp constantZero_1 ^ (N - 1) ≤
      Real.exp (exists_valuation_adapted_coordinates a N 1 ^ 3 * X) := by
    have e1 : ((a * N : ℕ) : ℝ) + 1 ≤ Real.exp (a * N) := by
      have := Real.add_one_le_exp ((a * N : ℕ) : ℝ)
      push_cast at this ⊢
      exact this
    have e2 : (2 * ((j : ℝ) + 1)) ^ (a * N) ≤ Real.exp (a * N * (2 * logarithmic_field_height F)) := by
      have h := pow_le_pow_left₀ (by positivity) (two_mul_succ_le_exp_field_height h_loc_24216) (a * N)
      rw [← Real.exp_nat_mul] at h
      push_cast at h
      exact h
    have spe_100 : (N : ℝ) + 1 ≤ Real.exp N := Real.add_one_le_exp _
    have finite_prime_condition_of_max_valuation_diff : (2 * ((l : ℝ) + 1)) ^ N ≤ Real.exp (N * (1 + Real.log (l + 1))) := by
      have h2 : 2 * ((l : ℝ) + 1) ≤ Real.exp (1 + Real.log (l + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact mul_le_mul_of_nonneg_right he1 (by positivity)
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) h2 N
    have integral_polynomial_hypothesis_of_aux_conditions : Real.exp constantZero_1 * Real.exp constantZero_1 ^ (N - 1) = Real.exp (N * constantZero_1) := by
      rw [← pow_succ', Nat.sub_add_cancel hN1, Real.exp_nat_mul]
    calc ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * vector_submodule_of_matrix) * Real.exp constantZero_1 ^ (N - 1)
        = (((a * N : ℕ) : ℝ) + 1) * (2 * ((j : ℝ) + 1)) ^ (a * N) * ((N : ℝ) + 1) * (2 * ((l : ℝ) + 1)) ^ N *
            (Real.exp constantZero_1 * Real.exp constantZero_1 ^ (N - 1)) := by
          rw [hB1]
          ring
      _ ≤ Real.exp (a * N) * Real.exp (a * N * (2 * logarithmic_field_height F)) * Real.exp N *
            Real.exp (N * (1 + Real.log (l + 1))) * Real.exp (N * constantZero_1) := by
          rw [integral_polynomial_hypothesis_of_aux_conditions]
          gcongr
      _ = Real.exp E := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (exists_valuation_adapted_coordinates a N 1 ^ 3 * X) := by
          refine Real.exp_le_exp.2 (h_loc_16937.trans ?_)
          exact mul_le_mul_of_nonneg_right h_loc_13520 (by linarith)
  have h_le_6451 : 0 ≤ exists_valuation_adapted_coordinates a N 1 ^ 3 * X := by
    have : (0 : ℝ) ≤ exists_valuation_adapted_coordinates a N 1 := by rw [hbase]; positivity
    exact mul_nonneg (pow_nonneg this 3) (by linarith)
  have h_le_4222 : ∀ i k, house ((linear_independent_and_pow_smul_mem_span.coeff i).coeff k) ≤ Real.exp (exists_valuation_adapted_coordinates a N 1 ^ 3 * X) := by
    intro i k
    rcases lt_or_ge i N with hi | hi
    · exact (h_loc_2879 i k hi).trans height_bound_prod
    · have h1 : house ((linear_independent_and_pow_smul_mem_span.coeff i).coeff k) ≤ 1 := by
        rw [h_loc_16179]
        rcases eq_or_lt_of_le hi with hi | hi
        · have h1 : extend_with_witnesses.coeff i = 1 := by rw [← hi, ← h_loc_18111]; exact h_loc_9087.coeff_natDegree
          rw [h1, taylor_one, ← hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
          split_ifs
          · rw [← Nat.cast_one (R := F), w_arith.D.house_nat_cast_1, Nat.cast_one]
          · rw [h0]
            norm_num
        · rw [coeff_eq_zero_of_natDegree_lt (p := extend_with_witnesses) (n := i) (by omega), map_zero, coeff_zero, zero_mul, h0]
          norm_num
      exact h1.trans (Real.one_le_exp h_le_6451)
  have hlift : linear_independent_and_pow_smul_mem_span ∈ lifts (mapRingHom (algebraMap (𝓞 F) F)) := by
    refine (lifts_iff_coeff_lifts linear_independent_and_pow_smul_mem_span).2 fun i => ?_
    obtain ⟨q, hq⟩ := (mem_lifts (linear_independent_and_pow_smul_mem_span.coeff i)).1 ((lifts_iff_coeff_lifts _).2 fun k => RingHom.mem_range.1 (hint' i k))
    exact ⟨q, hq⟩
  obtain ⟨rational_matrix_algebra_extension_condition, h_ne_zero_631⟩ := (mem_lifts linear_independent_and_pow_smul_mem_span).1 hlift
  have height_linear_forms_le : up rational_matrix_algebra_extension_condition = linear_independent_and_pow_smul_mem_span := h_ne_zero_631
  have h_inj_109 : Function.Injective (mapRingHom (algebraMap (𝓞 F) F)) := map_injective _ hinj
  have h_loc_8965 : ValuativeRankOneBounds a N rational_matrix_algebra_extension_condition := by
    have hs := hDf.shape
    rw [← h_ne_zero_631] at hs
    refine ⟨monic_of_injective h_inj_109 hs.monic, ?_, fun i => ?_⟩
    · rw [← natDegree_map_eq_of_injective h_inj_109 rational_matrix_algebra_extension_condition]
      exact hs.deg
    · have h := hs.wt i
      rw [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective hinj] at h
      exact h
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hcomm : (mapRingHom ι).comp (shift r) = (shift (ι r)).comp (mapRingHom ι) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, coe_mapRingHom, twisted_shift_apply, map_taylor]
  have is_unit_of_matrix_base_change : linear_independent_and_pow_smul_mem_span.map (mapRingHom ι) = ((extend_with_witnesses.map (mapRingHom ι)).map (shift (ι r))).scaleRoots (C (ι c)) := by
    have hlc : (mapRingHom ι) (extend_with_witnesses.map (shift r)).leadingCoeff ≠ 0 := by
      rw [(h_loc_9087.map (shift r)).leadingCoeff, map_one]
      exact one_ne_zero
    rw [hGf, map_scaleRoots _ _ _ hlc, Polynomial.map_map, hcomm, ← Polynomial.map_map, coe_mapRingHom, map_C]
  have h_irred_43 : Irreducible (linear_independent_and_pow_smul_mem_span.map (mapRingHom ι)) := by
    rw [is_unit_of_matrix_base_change]
    exact irreducible_scale_roots_of_unit (irreducible_map_shift h_irred_47 _)
      (Polynomial.isUnit_C.2 (Ne.isUnit ((map_ne_zero ι).2 hc)))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : D.aeval_section_eq_inv_smul linear_independent_and_pow_smul_mem_span (t + j) (c * (s + l * t)) = 0 := by
    have h_loc_25095 : shift r (C (s + l * t)) = C (s + l * t) := taylor_C r _
    have h_loc_18718 : (extend_with_witnesses.eval (C (s + l * t))).eval t = 0 := hat_apply_scaled
    show (linear_independent_and_pow_smul_mem_span.eval (C (c * (s + l * t)))).eval (t + j) = 0
    rw [hGf, C_mul, scaleRoots_eval_mul, eval_map, ← h_loc_25095, eval₂_at_apply, eval_mul, twisted_shift_apply, taylor_eval, hr,
      add_neg_cancel_right, h_loc_18718, mul_zero]
  refine ⟨rational_matrix_algebra_extension_condition, j, c * (s + l * t), h_loc_8965, height_linear_forms_le ▸ hDf, height_linear_forms_le ▸ h_irred_43, fun i k => ?_, height_linear_forms_le ▸ exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_24216, fun φ => ?_⟩
  · have wed_100 : (((rational_matrix_algebra_extension_condition.coeff i).coeff k : 𝓞 F) : F) = (linear_independent_and_pow_smul_mem_span.coeff i).coeff k := by
      rw [← height_linear_forms_le]
      simp only [up, coeff_map, coe_mapRingHom]
    refine w_arith.D.ArithmeticCoordinateBounds.generator_bound_of_house_le _ h_le_6451 ?_
    rw [wed_100]
    exact h_le_4222 i k
  · have h := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h

end w_arith.IntegralPoints_1.AllDegrees_1
