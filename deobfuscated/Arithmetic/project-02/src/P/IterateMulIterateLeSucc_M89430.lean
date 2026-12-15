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

namespace number_field_form_condition_2

theorem mono {d m : ℕ} {ε B B' : ℝ} (h : binary_form_power_solution_height_bound d m ε B) (h_loc_20404 : B ≤ B') :
    binary_form_power_solution_height_bound d m ε B' := by
  intro G L hG hsq hL x z y H hxz hy hV hH
  refine (h G L hG hsq hL x z y H hxz hy hV hH).trans ?_
  have h_lt_325 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have h_ne_zero_173 : 0 ≤ H := by rw [hH]; exact le_max_of_le_left (abs_nonneg _)
  have ha : 0 ≤ L ^ (2 * d - 3 + 1 / m : ℝ) := Real.rpow_nonneg h_lt_325 _
  have hb : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg h_ne_zero_173 h_lt_325) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_20404 ha) hb

theorem polynomial_bound_of_degree_bound {d m : ℕ} {ε B : ℝ} (hd : 3 ≤ d) (hm : 0 < m) (hB : binary_form_solution_log_bound d ε B) :
    binary_form_power_solution_height_bound d m ε (max B 0 * ((d : ℝ) + 1) ^ (1 / m : ℝ)) := by
  intro G L hG hsq hL x z y H hxz hy hV hH
  have hne_106 : G ≠ 0 := by
    rintro rfl
    rw [map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨s0, hs0⟩ := MvPolynomial.ne_zero_iff.mp hne_106
  have coefficient_norm_4 : 1 ≤ L := by
    have h := hL s0
    have h' : (1 : ℝ) ≤ |(G.coeff s0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hs0
    linarith
  have h_lt_325 : 0 ≤ L := by linarith
  have h_loc_11313 : 0 < L := by linarith
  have hle_101 : 1 ≤ H := by
    rw [hH]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := by
        rintro rfl
        subst hx
        exact not_isUnit_zero (isCoprime_zero_left.mp hxz)
      exact le_max_of_le_right (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz)
    · exact le_max_of_le_left (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hx)
  have h_ne_zero_173 : 0 ≤ H := by linarith
  have h_lt_1015 : 0 < H := by linarith
  have hV0 : MvPolynomial.eval ![x, z] G ≠ 0 := by rw [← hV]; exact pow_ne_zero m hy
  have h_loc_23509 := hB G L hG hsq hL x z H hxz hV0 hH
  have h_loc_1568 : inv_product_pos_and_le_inv_mul_pow (MvPolynomial.eval ![x, z] G) ≤ |(y : ℝ)| := by
    rw [← hV]; exact Curves_1.polynomial_bound_of_degree_estimate.valuation_cover_pow_le_abs hy hm
  have h_le_4350 : 0 ≤ inv_product_pos_and_le_inv_mul_pow (MvPolynomial.eval ![x, z] G) :=
    Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have h_loc_22616 : |(y : ℝ)| ^ m ≤ (d + 1) * L * H ^ d := by
    have h := Curves_1.polynomial_bound_of_degree_estimate.abs_eval_le_of_coeff_bound_1 hG hL x z
    rw [← hH, ← hV, Int.cast_pow, abs_pow] at h
    exact h
  have hlo_123 : |(y : ℝ)| ≤ (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) := by
    have hm0 : m ≠ 0 := hm.ne'
    calc |(y : ℝ)| = (|(y : ℝ)| ^ m) ^ ((m : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (abs_nonneg _) hm0).symm
      _ ≤ (((d : ℝ) + 1) * L * H ^ d) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) h_loc_22616 (by positivity)
      _ = _ := by rw [one_div]
  have hK : (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) =
      ((d : ℝ) + 1) ^ (1 / m : ℝ) * L ^ (1 / m : ℝ) * H ^ ((d : ℝ) / m) := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) h_lt_325) (pow_nonneg h_ne_zero_173 _),
      Real.mul_rpow (by positivity) h_lt_325, ← Real.rpow_natCast H d, ← Real.rpow_mul h_ne_zero_173,
      mul_one_div]
  have hP : 0 ≤ L ^ (2 * d - 3) * (H * L) ^ ε :=
    mul_nonneg (pow_nonneg h_lt_325 _) (Real.rpow_nonneg (mul_nonneg h_ne_zero_173 h_lt_325) _)
  have h1 : B * inv_product_pos_and_le_inv_mul_pow (MvPolynomial.eval ![x, z] G) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) :=
    mul_le_mul (le_max_left _ _) (h_loc_1568.trans hlo_123) h_le_4350 (le_max_right _ _)
  have h_loc_3471 : H ^ (d - 2) ≤
      max B 0 * (((d : ℝ) + 1) * L * H ^ d) ^ (1 / m : ℝ) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by
    calc H ^ (d - 2) ≤ B * inv_product_pos_and_le_inv_mul_pow (MvPolynomial.eval ![x, z] G) * L ^ (2 * d - 3) * (H * L) ^ ε :=
          h_loc_23509
      _ = B * inv_product_pos_and_le_inv_mul_pow (MvPolynomial.eval ![x, z] G) * (L ^ (2 * d - 3) * (H * L) ^ ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hP
  have h_analytic_40 : H ^ (d - 2) = H ^ ((d : ℝ) - 2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 2 ≤ d)]
    norm_num
  have h_le_3234 : L ^ (2 * d - 3) = L ^ (2 * (d : ℝ) - 3) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 3 ≤ 2 * d)]
    push_cast
    ring_nf
  rw [h_analytic_40, h_le_3234, hK] at h_loc_3471
  rw [Real.rpow_sub h_lt_1015, Real.rpow_add h_loc_11313, div_le_iff₀ (Real.rpow_pos_of_pos h_lt_1015 _)]
  refine h_loc_3471.trans (le_of_eq ?_)
  ring

theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : w_arith.V.EffectiveForm_1.Num_100 G) : ∀ n b, b ≤ G^[n] b := by
  have hlt : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))
  intro n
  induction n with
  | zero => intro b; exact le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply]
    exact (hlt b).trans (ih (G b))

theorem iterate_mul_iterate_le_succ {G : ℕ → ℕ} (hG : w_arith.V.EffectiveForm_1.Num_100 G) (g : ℕ) :
    G g * (g + 1) ≤ G^[99] g := by
  have hg : g + 1 ≤ G g := (Nat.succ_le_succ (Nat.le_succ g)).trans
    ((Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g))
  have h2 : G g * G g ≤ G (G g) := by
    calc G g * G g = G g ^ 2 := (sq _).symm
      _ ≤ (G g + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.2 _
  have h_loc_21002 : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
  calc G g * (g + 1) ≤ G g * G g := Nat.mul_le_mul_left _ hg
    _ ≤ G (G g) := h2
    _ = G^[2] g := rfl
    _ ≤ G^[97] (G^[2] g) := le_iterate_of_growth hG 97 _
    _ = G^[99] g := h_loc_21002.symm

end number_field_form_condition_2

theorem number_field_form_condition_2 : number_field_polynomial_specialization_3 := by
  intro G G' h_le_8207 hW g d con_105 hd m hm
  have key := number_field_form_condition_2.polynomial_bound_of_degree_bound hd hm (hW g d con_105 hd)
  refine number_field_form_condition_2.mono key ?_
  have hne_106 : (0 : ℝ) ≤ (G g : ℝ) := Nat.cast_nonneg _
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 / m : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_one (by linarith)]
    exact this
  have ten_101 : ((d : ℝ) + 1) ^ (1 / m : ℝ) ≤ (d : ℝ) + 1 := by
    calc ((d : ℝ) + 1) ^ (1 / m : ℝ) ≤ ((d : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le exists_normalized_moment_derivative parabolic_lie_automorphism_exp_of_nilpotent_ad
      _ = (d : ℝ) + 1 := Real.rpow_one _
  have log_height_nat_cast_le_finrank_mul : G g * (d + 1) ≤ G' g :=
    (Nat.mul_le_mul_left _ (by omega)).trans
      ((number_field_form_condition_2.iterate_mul_iterate_le_succ h_le_8207.1 g).trans (h_le_8207.2 g))
  have h_loc_17422 : (G g : ℝ) * ((d : ℝ) + 1) ≤ (G' g : ℝ) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
  rw [max_eq_left hne_106]
  exact (mul_le_mul_of_nonneg_left ten_101 hne_106).trans h_loc_17422

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
