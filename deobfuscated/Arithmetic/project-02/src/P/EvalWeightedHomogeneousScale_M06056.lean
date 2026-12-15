import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.PolynomialRelationCondition_M15334

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 DenseRationalPlaceSystem
open NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 DenseRationalPlaceSystem

namespace number_field_log_property

theorem exceptional_mono_1 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e') :
    Exceptional_1 e t → Exceptional_1 e' t := fun ⟨H, h0, ⟨hd, hc⟩, hz⟩ =>
  ⟨H, h0, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem eval_weighted_homogeneous_scale {g s : ℕ} (hs : 2 * g + 3 ≤ s) {h A : ℝ} (hA : 0 ≤ A)
    (hh : (1 - 2 / ((s : ℝ) + 1)) * h ≤ A) : h ≤ (1 + 1 / ((g : ℝ) + 1)) * A := by
  have hs' : (2 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hpos : (0 : ℝ) < s - 1 := by linarith
  have e : ((s : ℝ) + 1) * ((1 - 2 / ((s : ℝ) + 1)) * h) = (s - 1) * h := by
    field_simp; ring
  have key : ((s : ℝ) - 1) * h ≤ (s + 1) * A := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hh hs1.le
  have eg : (1 + 1 / ((g : ℝ) + 1)) = (g + 2) / (g + 1) := by field_simp; ring
  rw [eg, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ g + 1)
  have mul_106 := mul_nonneg hA (by linarith : (0 : ℝ) ≤ s - 2 * g - 3)
  by_contra hc
  push Not at hc
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_lt_mul_of_pos_left hc hpos
  nlinarith

end number_field_log_property

theorem number_field_log_property : logarithmic_growth_lift := by
  intro hP hN G G₁ G' hG hL hD hS g d con_105 F _ _ hr y hy
  have hP0 : ∀ S : Set (FinitePlace F), 0 ≤ finite_place_set_weight S := fun S => (hP.1 F S S).1
  have h_lt_325 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases hN F d y hy with h0 | ⟨d', y', rfl, hy', h_loc_23187, h_loc_21736, hc, hle⟩
  · rw [h0]
    exact add_nonneg (mul_nonneg (by linarith) (add_nonneg (hP0 _) h_lt_325)) (Nat.cast_nonneg _)
  obtain ⟨s, X, hs, hsG, extended_function_family, hspec, h_loc_7625⟩ := hD (2 * g + 3) d' F y' (by omega) hy' h_loc_23187 h_loc_21736
  set r := finrank ℚ F with h_arg_5195
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hC : G (s + r) ≤ G^[9] s := by
    have h1 : s + r ≤ G^[0 + 1] s := hG.lev_100 (x := s) (y := r) le_rfl (by simp; omega)
    exact hG.up (hG.apply_le_iterate_succ h1) (by norm_num)
  unfold error_exponent_add_div_condition error_exponent_condition at hS
  rcases hS s d' X extended_function_family F y' hy' hspec with hex | combine_arithmetic_bounds
  · exact absurd (number_field_log_property.exceptional_mono_1 hC hex) h_loc_7625
  rw [hc] at combine_arithmetic_bounds
  beta_reduce at combine_arithmetic_bounds
  rw [← h_arg_5195] at combine_arithmetic_bounds
  set P := finite_place_set_weight (exceptional_places y)
  set L := Real.log |(NumberField.discr F : ℝ)|
  set C : ℝ := ((G (s + r) : ℕ) : ℝ) with h_loc_13171
  have h_lt_213 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have key : (1 - 2 / ((s : ℝ) + 1)) * logHeight y' ≤ P + L + r * C := by
    have := mul_le_mul_of_nonneg_left combine_arithmetic_bounds hr0.le
    have e1 : (r : ℝ) * ((1 - 2 / ((s : ℝ) + 1)) * (logHeight y' / r)) =
        (1 - 2 / ((s : ℝ) + 1)) * logHeight y' := by field_simp
    have e2 : (r : ℝ) * (P / r + (L / r + C)) = P + L + r * C := by field_simp; ring
    rw [e1, e2] at this
    exact this
  have hh := number_field_log_property.eval_weighted_homogeneous_scale hs
    (add_nonneg (add_nonneg (hP0 _) h_lt_325) (mul_nonneg hr0.le h_lt_213)) key
  have log_height_nat_cast_le_finrank_mul : 2 * r * G (s + r) + r ≤ G' g := by
    have a : 2 * g + 3 ≤ G₁^[1] g := by
      have := hL.1.2 g
      have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Function.iterate_one]; nlinarith
    have b : G (s + r) ≤ G₁^[2] g := by
      have : G₁ (2 * g + 3) ≤ G₁^[2] g := by
        simpa using hL.1.1 (by simpa using a)
      exact (hC.trans hsG).trans this
    have weierstrass_invariants_and_torsion_mem : r ≤ G₁^[2] g :=
      hL.1.up (hL.1.le_iterate_of_growth 0 g |>.trans' (by simpa using hr)) (by norm_num)
    have two : 2 ≤ G₁^[2] g := by
      have := hL.1.add_two_le_majorant_1 (G₁^[1] g)
      have : G₁ (G₁^[1] g) = G₁^[2] g := by simp [Function.iterate_succ_apply']
      omega
    have m1 : 2 * r ≤ G₁^[3] g := hL.1.mat_101 two weierstrass_invariants_and_torsion_mem
    have dot_product_singleton_words : 2 * r * G (s + r) ≤ G₁^[4] g := hL.1.mat_101 m1 (hL.1.up b (by norm_num))
    have ad_cube_apply_eq_ad_apply : 2 * r * G (s + r) + r ≤ G₁^[5] g := hL.1.lev_100 dot_product_singleton_words (hL.1.up weierstrass_invariants_and_torsion_mem (by norm_num))
    exact hL.le ad_cube_apply_eq_ad_apply (by norm_num)
  have h_loc_14127 : 2 * (r : ℝ) * C + r ≤ (G' g : ℝ) := by
    rw [h_loc_13171]; exact_mod_cast log_height_nat_cast_le_finrank_mul
  have congruent_one_pow : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_loc_1135 := mul_le_mul_of_nonneg_right congruent_one_pow (mul_nonneg hr0.le h_lt_213)
  have hPL : 0 ≤ P + L := add_nonneg (hP0 _) h_lt_325
  calc vector_height y ≤ logHeight y' + r := hle
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L + r * C) + r := by linarith
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L) + (G' g : ℝ) := by nlinarith

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
