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

namespace arithmetic_polynomial_property

theorem coordinate_extension_growth_bound_1 (G G' : ℕ → ℕ) (hL : Lift G G') {g d : ℕ} (con_105 : d ≤ g)
    (hd : 3 ≤ d) :
    mem_of_coordinate_extension d * mem_of_coordinate_extension d ^ (d - 2) * (G g : ℝ) ≤ G' g := by
  obtain ⟨⟨hmono, h_le_7551⟩, hlift⟩ := hL
  have hinf : ∀ b, b ≤ G b := fun b =>
    le_trans (le_trans (by omega : b ≤ b + 2) (Nat.le_self_pow (by omega) (b + 2))) (h_le_7551 b)
  have h2 : G (G g) ≤ G' g := by
    have hm := hmono.monotone_iterate_of_le_map (hinf g)
    have h_le_3200 : G^[2] g ≤ G^[99] g := hm (by norm_num)
    exact le_trans h_le_3200 (hlift g)
  set a := G g with h_loc_17518
  have ha : (g + 2) ^ (g + 2) ≤ a := h_le_7551 g
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (d + 2) ^ 3 * (d - 1) ≤ a + 1 :=
    calc (d + 2) ^ 3 * (d - 1) ≤ (d + 2) ^ 3 * (d + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a + 1 := le_trans ha (Nat.le_succ a)
  have log_height_nat_cast_le_finrank_mul : 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ G' g :=
    calc 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ 2 ^ (a + 1) * (a + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) parabolic_lie_automorphism_exp_of_nilpotent_ad) (by omega)
      _ ≤ (a + 2) ^ (a + 1) * (a + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 2) ^ (a + 2) := by ring
      _ ≤ G a := h_le_7551 a
      _ ≤ G' g := h2
  have h_loc_17422 : mem_of_coordinate_extension d * mem_of_coordinate_extension d ^ (d - 2) = (2 : ℝ) ^ ((d + 2) ^ 3 * (d - 1)) := by
    unfold mem_of_coordinate_extension
    rw [← pow_succ', ← pow_mul, show d - 2 + 1 = d - 1 by omega]
  rw [h_loc_17422]
  exact_mod_cast log_height_nat_cast_le_finrank_mul

end arithmetic_polynomial_property

open arithmetic_polynomial_property in
theorem arithmetic_polynomial_property : arithmetic_polynomial_condition_69 := by
  intro hsize h_loc_11700 G G' hL hw g d con_105 hd f hf hD x y V hxy hV hV0
  have hw' := hw g d con_105
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem.abs_value_of_polynomial_eval.exists_splitting_generator f d hf
  obtain ⟨h_loc_2894, p, β, hg, hgl, h_mem_12, hβ, h_lt_1081⟩ :=
    w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem.absolute_value_normalization_holds_1 w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem.finite_polynomial_statement
      f d x y V α hf hα hxy hV hV0
  have eva_108 : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [h_loc_2894, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := h_loc_11700 d (by omega) α x y eva_108
  obtain ⟨-, hdisc⟩ := w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem.finite_polynomial_statement ℤ ℂ f d α eq_zero_of_rat_mul_integral hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with h_loc_20177
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, h_loc_20177]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨-, -, hM, -⟩ := hsize d f eq_zero_of_rat_mul_integral hf
  have hM' := hM α hα
  have h_ne_zero_664 : p.discr ≠ 0 := h_mem_12 ▸ hD
  have hdiam := (hw' p hg h_ne_zero_664 (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, h_mem_12] at hdiam
  rw [← h_lt_1081 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm h_loc_2894
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with h_arg_579
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have stable_subspace_of_commuting_span : min |(f.discr : ℝ)| (inv_product_pos_and_le_inv_mul_pow f.discr * s) = s * min (inv_product_pos_and_le_inv_mul_pow f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← h_arg_579, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (inv_product_pos_and_le_inv_mul_pow _) s]
  rw [stable_subspace_of_commuting_span] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set ThetaOrbitSeparation := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set differential_growth_estimate := ‖β a - β b‖
  set ε : ℝ := 1 / ((g : ℝ) + 1) with h_arg_3884
  set constantZero_1 : ℝ := mem_of_coordinate_extension d * mem_of_coordinate_extension d ^ (d - 2) * (G g : ℝ) with hB0
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ ThetaOrbitSeparation := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have h_loc_14487 : 0 ≤ mem_of_coordinate_extension d := by unfold mem_of_coordinate_extension; positivity
  have exists_normalized_moment_derivative : d - 1 = (d - 2) + 1 := by omega
  have h_le_5831 : 0 ≤ PolynomialLinearAlgebra_1.size f := Nat.cast_nonneg _
  have key : s * H ^ (d - 2) ≤ s * (constantZero_1 * inv_product_pos_and_le_inv_mul_pow V * min (inv_product_pos_and_le_inv_mul_pow f.discr) s *
      PolynomialLinearAlgebra_1.size f ^ (d - 2) * inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (mem_of_coordinate_extension d * ThetaOrbitSeparation ^ (d - 2) * Lp * differential_growth_estimate) := by gcongr
      _ = mem_of_coordinate_extension d * (A * ThetaOrbitSeparation) ^ (d - 2) * ((A * Lp) * differential_growth_estimate) := by rw [exists_normalized_moment_derivative]; ring
      _ ≤ mem_of_coordinate_extension d * (mem_of_coordinate_extension d * PolynomialLinearAlgebra_1.size f) ^ (d - 2) * (|(V : ℝ)| * differential_growth_estimate) := by
          rw [← hVn]; gcongr
      _ ≤ mem_of_coordinate_extension d * (mem_of_coordinate_extension d * PolynomialLinearAlgebra_1.size f) ^ (d - 2) *
          ((G g : ℝ) * inv_product_pos_and_le_inv_mul_pow V * (s * min (inv_product_pos_and_le_inv_mul_pow f.discr) s) * inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by rw [hB0]; ring
  have hfin := le_of_mul_le_mul_left key hs0
  have h_loc_1568 : ∀ m : ℤ, 0 ≤ inv_product_pos_and_le_inv_mul_pow m := fun m => Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
  have hR : 0 ≤ inv_product_pos_and_le_inv_mul_pow V * min (inv_product_pos_and_le_inv_mul_pow f.discr) s * PolynomialLinearAlgebra_1.size f ^ (d - 2) *
      inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (h_loc_1568 V) (le_min (h_loc_1568 _) hs0.le))
      (pow_nonneg h_le_5831 _)) (Real.rpow_nonneg (h_loc_1568 _) _)
  calc H ^ (d - 2) ≤ constantZero_1 * (inv_product_pos_and_le_inv_mul_pow V * min (inv_product_pos_and_le_inv_mul_pow f.discr) s * PolynomialLinearAlgebra_1.size f ^ (d - 2) *
        inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ ε) := hfin.trans_eq (by ring)
    _ ≤ (G' g : ℝ) * (inv_product_pos_and_le_inv_mul_pow V * min (inv_product_pos_and_le_inv_mul_pow f.discr) s * PolynomialLinearAlgebra_1.size f ^ (d - 2) *
        inv_product_pos_and_le_inv_mul_pow (V * f.discr) ^ ε) := mul_le_mul_of_nonneg_right (coordinate_extension_growth_bound_1 G G' hL con_105 hd) hR
    _ = _ := by ring

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
