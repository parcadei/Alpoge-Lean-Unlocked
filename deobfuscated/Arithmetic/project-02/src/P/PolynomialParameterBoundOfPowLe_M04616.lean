import P.OneLeValuationCover_M96812
import P.ExistsUniformTraceBound_M72284
import P.PolynomialConditionOfIntegralCorrectio_M05004
import P.ExistsPermIffConstantOnClasses_M39343
import P.MvPolynomialOfUnivariate_M91406
import P.PolynomialAbsValueProperty_M57699
import P.ExistsRescaledParameterBounds_M23900
import P.NumberFieldPolynomialAbsoluteValueBoun_M38194
import P.CompareLocalMeasureProfiles_M62615
import P.ExistsSplittingGenerator_M72437
import P.DedekindCoefficientBound_M24831
import P.AbsoluteValueNormalizationHolds_M63822
import P.NumberFieldAbsBound_M95483
import P.FinitePolynomialStatement_M53667
import P.AbsoluteValueCondition_M11845
import P.AbsoluteValueBoundHolds_M60484
import P.GaloisPrimeSetEstimate_M05000
import P.NumberFieldAbsoluteEstimate_M93785
import P.ValuationMonicRootLeOne_M81782
import P.HeightParameterEstimate_M46211
import P.AbsEvalLeOfCoeffBound_M95111
import P.GaloisExtensionProperty_M79074
import P.MemOfCoordinateExtension_M91594

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open NumberField Height Module Polynomial w_arith.V.EffectiveForm_1
open DenseRationalPlaceSystem

namespace arithmetic_polynomial_condition_verified

theorem self_le_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem sq_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b * b ≤ G b :=
  calc b * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem two_pow_le_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem iterate_le_of_monotone_bound {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (self_le_of_prime_power_window hG b) h

theorem quartic_exponent_bound (d : ℕ) :
    2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := by
  have e1 : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) =
      2 * 3 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]
    ring
  have e2 : 2 ^ (1 + 2 * d + (d + 2) ^ 4) = 2 * 4 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [show 1 + 2 * d + (d + 2) ^ 4 = 1 + 2 * d + (d + 2) ^ 3 * (d + 2) by ring, pow_add,
      pow_add, pow_mul 2 2 d]
    norm_num
  rw [e1, e2]
  gcongr
  norm_num

theorem pol_103 {G G' : ℕ → ℕ} (hG : Num_100 G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (con_105 : d ≤ g) :
    2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤
      G' g := by
  have h1 : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 : (g + 2) ^ 4 ≤ G^[2] g := by
    calc (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
      _ ≤ G g * G g := Nat.mul_le_mul h1 h1
      _ ≤ G (G g) := sq_le_prime_power_window hG _
  have h3 : (g + 2) ^ 8 ≤ G^[3] g := by
    calc (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
      _ ≤ G^[2] g * G^[2] g := Nat.mul_le_mul h2 h2
      _ ≤ G (G^[2] g) := sq_le_prime_power_window hG _
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hg' : (3 * d + 1) * (g + 1) ≤ G^[2] g := by
    refine le_trans ?_ h2
    have evr_100 : (3 * d + 1) * (g + 1) ≤ (3 * g + 1) * (g + 1) := by gcongr
    have blm_100 : 4 ≤ (g + 2) ^ 2 := by nlinarith
    calc (3 * d + 1) * (g + 1) ≤ 4 * (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ blm_100
      _ = (g + 2) ^ 4 := by ring
  have h_le_422 : G ((3 * d + 1) * (g + 1)) ≤ G^[4] g := by
    calc G ((3 * d + 1) * (g + 1)) ≤ G (G^[2] g) := hG.1 hg'
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
      _ ≤ G^[4] g := iterate_le_of_monotone_bound hG (by norm_num) g
  have hE : 1 + 2 * d + (d + 2) ^ 4 ≤ (g + 2) ^ 8 := by
    have a1 : (d + 2) ^ 4 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a2 : 16 ≤ (g + 2) ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a3 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by omega) _
    have le_one_sub_inv_mul : (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
    rw [le_one_sub_inv_mul]
    nlinarith
  have hK : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ G^[4] g := by
    calc _ ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := quartic_exponent_bound d
      _ ≤ 2 ^ (G^[3] g) := Nat.pow_le_pow_right (by omega) (hE.trans h3)
      _ ≤ G (G^[3] g) := two_pow_le_prime_power_window_1 hG _
      _ = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  calc 2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)
        = G ((3 * d + 1) * (g + 1)) *
            (2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)) := by
          ring
    _ ≤ G^[4] g * G^[4] g := Nat.mul_le_mul h_le_422 hK
    _ ≤ G (G^[4] g) := sq_le_prime_power_window hG _
    _ = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
    _ ≤ G^[99] g := iterate_le_of_monotone_bound hG (by norm_num) g
    _ ≤ G' g := hL g

theorem coordinate_extension_growth_bound {G G' : ℕ → ℕ} (hG : Num_100 G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (con_105 : d ≤ g) :
    2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (mem_of_coordinate_extension d ^ 2 * (3 * mem_of_coordinate_extension d) ^ d) ≤ (G' g : ℝ) := by
  have h := pol_103 hG hL d g con_105
  have e : 2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (mem_of_coordinate_extension d ^ 2 * (3 * mem_of_coordinate_extension d) ^ d) =
      ((2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) : ℕ) :
        ℝ) := by
    unfold mem_of_coordinate_extension
    push_cast
    ring
  rw [e]
  exact_mod_cast h

end arithmetic_polynomial_condition_verified

theorem arithmetic_polynomial_condition_verified : arithmetic_polynomial_condition_10 := by
  intro hS G G' hL hD g d con_105 f hf hdisc α hα β hβ q hq h_loc_18864
  subst hf
  set n := f.natDegree with hn
  set c0 : ℝ := mem_of_coordinate_extension n with h_arg_4609
  have hc0 : 1 ≤ c0 := by rw [h_arg_4609]; unfold mem_of_coordinate_extension; exact one_le_pow₀ (by norm_num)
  set g' : ℕ := (3 * n + 1) * (g + 1) with h_arg_9642
  have h_le_2147 : n ≤ g' := by rw [h_arg_9642]; nlinarith
  have hB : root_distance_height_discriminant_bounds n (1 / ((g' : ℝ) + 1)) (G g' : ℝ) := hD g' n h_le_2147
  set e : ℝ := 1 / ((g' : ℝ) + 1) with h_arg_13085
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [h_arg_13085, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g' := Nat.cast_nonneg _
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((3 * n + 1 : ℕ) : ℝ) * e ≤ 1 / ((g : ℝ) + 1) := by
    rw [h_arg_13085, h_arg_9642, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  set constantZero_1 : ℝ := (G g' : ℝ) with h_arg_230
  have hB0 : 1 ≤ constantZero_1 := by
    rw [h_arg_230]
    exact_mod_cast (Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 g')
  have h_lt_185 : 0 < constantZero_1 := by linarith
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ n with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc0) (one_le_pow₀ (by linarith))
  have h_loc_13761 : 0 < K := by linarith
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨h_arg_291, scaled_root_bound, -, h_arg_836⟩ := hS n f hfne rfl
  have hS1 : 1 ≤ size f := one_le_size_of_ne_zero f hfne
  have h_mem_1761 : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := h_mem_1761 α hα
  have hqb := h_mem_1761 β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with h_arg_1444
  set y : ℤ := (q.den : ℤ) with h_arg_2900
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [h_arg_2900]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [h_arg_1444, h_arg_2900, Rat.cast_def]
    push_cast
    field_simp
  have h_loc_9597 : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [h_arg_2900]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize n) with h_arg_13208
  have h_loc_1771 : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ n := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize n)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [h_arg_2900, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [h_arg_1444, h_arg_2900, Rat.num_div_den]
    have lie_bracket_eq_zero_of_ne : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, lie_bracket_eq_zero_of_ne] at h1
    rw [← h_arg_13208] at h1
    simpa [h_arg_2900] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ n = 0 := by rw [← h_loc_1771, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, h_loc_19048, hmem⟩ := absolute_value_of_polynomial_evaluation.exists_splitting_generator f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, p, β', hpdeg, h_loc_7461, h_loc_4954, h_arg_2025, h_arg_1681⟩ :=
    absolute_value_normalization_holds_1 finite_polynomial_statement f n x y V αs rfl h_loc_19048 hcop h_arg_13208 hV0
  have hei_109 := absolute_value_of_polynomial_evaluation.eventually_plane_integral_estimate α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 h_loc_9597 hxC h_loc_18864 hqa hqb
  have hdiff := h_arg_1681 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at hei_109
  have height_linear_forms_le := (hB p hpdeg (by rw [h_loc_4954]; exact hdisc) (β' a) (h_arg_2025 a) (β' b)
    (h_arg_2025 b)).1
  have h_loc_16078 : integer_polynomial_height_1 p = integer_polynomial_height_1 f := by simp only [integer_polynomial_height_1, h_loc_4954, hpdeg, hn]
  rw [h_loc_16078, h_loc_7461, h_loc_4954] at height_linear_forms_le
  have h_ne_zero_378 : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  have h_loc_8701 := integer_weight_le_abs (V * f.discr) h_ne_zero_378
  have h_loc_13923 := one_le_valuation_cover (V * f.discr)
  have module_condition_of_extension : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := scaled_root_bound α hα
    have h2 := scaled_root_bound β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, h_loc_9597, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right module_condition_of_extension hy0.le]
  have h_loc_9741 := h_arg_836 x y
  rw [← h_arg_13208, hyR] at h_loc_9741
  have h_loc_10553 := absolute_value_of_polynomial_evaluation.compare_local_measure_profiles c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) n
    hc0 hS1 hy1 hxR h_loc_9741 h_arg_291
  have h_le_1297 : inv_product_pos_and_le_inv_mul_pow (V * f.discr) ≤ K * (size f * q.den) ^ (3 * n + 1) := by
    calc inv_product_pos_and_le_inv_mul_pow (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := h_loc_8701
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := h_loc_10553
  set T := size f * (q.den : ℝ) with h_arg_14208
  have pol_110 : 1 ≤ T := by nlinarith
  have ten_101 : inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ e ≤ K * T ^ (1 / ((g : ℝ) + 1)) := by
    calc inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ e ≤ (K * T ^ (3 * n + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) h_le_1297 he.le
      _ = K ^ e * T ^ (((3 * n + 1 : ℕ) : ℝ) * e) := by
          rw [Real.mul_rpow h_loc_13761.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
      _ ≤ K * T ^ (1 / ((g : ℝ) + 1)) :=
          mul_le_mul (Real.rpow_le_self_of_one_le hK1 he1)
            (Real.rpow_le_rpow_of_exponent_le pol_110 parabolic_lie_automorphism_exp_of_nilpotent_ad) (by positivity) h_loc_13761.le
  have h_lt_70 : 0 < integer_polynomial_height_1 f := by
    unfold integer_polynomial_height_1
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (one_le_valuation_cover f.discr))
      (Real.rpow_pos_of_pos hD0 _))
  have h_loc_17865 : 0 < T ^ (1 / ((g : ℝ) + 1)) := Real.rpow_pos_of_pos (by linarith) _
  have hP : ‖β' a - β' b‖ ≤ constantZero_1 * integer_polynomial_height_1 f * (K * T ^ (1 / ((g : ℝ) + 1))) := by
    calc ‖β' a - β' b‖ ≤ constantZero_1 * integer_polynomial_height_1 f * inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ e := height_linear_forms_le
      _ ≤ constantZero_1 * integer_polynomial_height_1 f * (K * T ^ (1 / ((g : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left ten_101 (mul_pos h_lt_185 h_lt_70).le
  have h2 := hei_109.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  have hC : 2 * constantZero_1 * K ≤ (G' g : ℝ) := arithmetic_polynomial_condition_verified.coordinate_extension_growth_bound hL.1 hL.2 n g con_105
  have h_lt_213 : 0 < 2 * constantZero_1 * K := by positivity
  rw [div_le_iff₀ (mul_pos (mul_pos h_lt_70 (pow_pos hy0 2)) h_loc_17865)]
  calc (G' g : ℝ)⁻¹ ≤ (2 * constantZero_1 * K)⁻¹ := inv_anti₀ h_lt_213 hC
    _ ≤ ‖α - q‖ * (integer_polynomial_height_1 f * (q.den : ℝ) ^ 2 * T ^ (1 / ((g : ℝ) + 1))) := by
      rw [inv_eq_one_div, div_le_iff₀ h_lt_213]
      exact h2.trans_eq (by ring)

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
