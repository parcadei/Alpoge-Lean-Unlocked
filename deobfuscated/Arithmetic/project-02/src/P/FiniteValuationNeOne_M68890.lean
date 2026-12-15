import P.ExistsRingModelOfGaloisRatFunc_M69287

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace absolute_value_of_intermediate_field

theorem laurent_subalgebra_extension_self {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) : exists_countable_compatible_extension A F = A := by
  have h : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y
    ext n
    rfl
  simp only [exists_countable_compatible_extension, h, Set.image_id]
  exact Algebra.adjoin_eq A

theorem number_field_log_product_formula_3 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x) +
      ∑ᶠ v : FinitePlace F, Real.log (v x) = 0 := by
  have h := NumberField.prod_abs_eq_one hx
  have h1 := left_ne_zero_of_mul_eq_one h
  have h2 := right_ne_zero_of_mul_eq_one h
  have hl := congrArg Real.log h
  rw [Real.log_mul h1 h2, Real.log_one,
    Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hx)] at hl
  simpa only [Real.log_pow] using hl

theorem finite_valuation_ne_one_1 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

theorem finite_support_log_finite_place_3 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace F => Real.log (v x)).Finite := by
  refine (finite_valuation_ne_one_1 hx).subset fun v wed_100 => ?_
  intro h1
  have h2 := Function.mem_support.mp wed_100
  simp only [h1, Real.log_one] at h2
  exact h2 rfl

theorem finite_support_log_pos_finite_place {F : Type} [Field F] [NumberField F] (c : F) :
    (Function.support fun v : FinitePlace F => log⁺ (v c)).Finite := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine (finite_valuation_ne_one_1 hc).subset fun v wed_100 => ?_
  intro h1
  have h2 := Function.mem_support.mp wed_100
  simp only [h1, Real.posLog_one] at h2
  exact h2 rfl

end absolute_value_of_intermediate_field

theorem absolute_value_of_intermediate_field : archimedean_log_sum_of_slope_comparison := by
  intro _ F _ _ A η θ θ' b c R h hb hR hη hθ h_loc_10794 h0 h_loc_23187 hint hle
  classical
  rw [absolute_value_of_intermediate_field.laurent_subalgebra_extension_self] at hle
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hRb : (R : F) / b ≠ 0 := div_ne_zero hR' hb
  let h_finite_117 : FinitePlace F → F⸨X⸩ := fun v => if 1 ≤ v c then θ' else θ
  have hcoeff : ∀ v, (h_finite_117 v).coeff 0 = if 1 ≤ v c then (R : F) * c / b else (R : F) / b := by
    intro v
    by_cases wed_100 : 1 ≤ v c
    · simp only [h_finite_117, ite_eq_left wed_100, h_loc_23187]
    · simp only [h_finite_117, ite_eq_right wed_100, h0]
  have matrix_compatibility_of_analytic : ∀ v : FinitePlace F, 1 ≤ v c → c ≠ 0 := by
    intro v wed_100 hc
    rw [hc, map_zero] at wed_100
    linarith
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v : FinitePlace F, Real.log (v ((h_finite_117 v).coeff 0)) =
      Real.log (v ((R : F) / b)) + log⁺ (v c) := by
    intro v
    rw [hcoeff v]
    by_cases wed_100 : 1 ≤ v c
    · have hc := matrix_compatibility_of_analytic v wed_100
      rw [ite_eq_left wed_100, mul_div_right_comm, map_mul,
        Real.log_mul (FinitePlace.pos_iff.mpr hRb).ne' (FinitePlace.pos_iff.mpr hc).ne',
        Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact wed_100)]
    · rw [ite_eq_right wed_100, (Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (by positivity)]; exact (not_le.mp wed_100).le), add_zero]
  have key := hle η h_finite_117 hη ?_ ?_
  rotate_left
  · intro v
    by_cases wed_100 : 1 ≤ v c
    · refine ⟨by simpa only [h_finite_117, ite_eq_left wed_100] using h_loc_10794, ?_,
        by simpa only [h_finite_117, ite_eq_left wed_100] using (hint v).2⟩
      rw [hcoeff v, ite_eq_left wed_100]
      exact div_ne_zero (mul_ne_zero hR' (matrix_compatibility_of_analytic v wed_100)) hb
    · refine ⟨by simpa only [h_finite_117, ite_eq_right wed_100] using hθ, ?_,
        by simpa only [h_finite_117, ite_eq_right wed_100] using (hint v).1 (not_le.mp wed_100)⟩
      rw [hcoeff v, ite_eq_right wed_100]
      exact hRb
  · rcases eq_or_ne c 0 with hc | hc
    · refine (absolute_value_of_intermediate_field.finite_valuation_ne_one_1 hRb).subset fun v wed_100 => ?_
      have hv' : ¬ 1 ≤ v c := by rw [hc, map_zero]; norm_num
      intro h1
      apply wed_100
      rw [hcoeff v, ite_eq_right hv']
      exact h1
    · refine ((absolute_value_of_intermediate_field.finite_valuation_ne_one_1 hRb).union (absolute_value_of_intermediate_field.finite_valuation_ne_one_1 hc)).subset
        fun v wed_100 => ?_
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
      apply wed_100
      rw [hcoeff v, ite_eq_left hn.2.ge, mul_div_right_comm, map_mul, hn.1, hn.2, one_mul]
  have hfin : ∑ᶠ v : FinitePlace F, Real.log (v ((h_finite_117 v).coeff 0)) =
      ∑ᶠ v : FinitePlace F, Real.log (v ((R : F) / b)) + ∑ᶠ v : FinitePlace F, log⁺ (v c) := by
    rw [finsum_congr exists_ad_nilpotent_eigenvector_of_row_pairings, finsum_add_distrib (absolute_value_of_intermediate_field.finite_support_log_finite_place_3 hRb)
      (absolute_value_of_intermediate_field.finite_support_log_pos_finite_place c)]
  have hinf : ∑ v : InfinitePlace F,
      (v.mult : ℝ) * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v c) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (hη v).2.1).ne'
      (InfinitePlace.pos_iff.mpr hb).ne']
    ring
  have h_loc_4161 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
      finrank ℚ F * Real.log R - ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) := by
    have wed_100 : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
        (v.mult : ℝ) * Real.log R - (v.mult : ℝ) * Real.log (v b) := by
      intro v
      rw [map_div₀, InfinitePlace.map_natCast,
        Real.log_div (Nat.cast_ne_zero.mpr hR) (InfinitePlace.pos_iff.mpr hb).ne']
      ring
    rw [Finset.sum_congr rfl fun v _ => wed_100 v, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h_loc_20423 := absolute_value_of_intermediate_field.number_field_log_product_formula_3 hRb
  rw [NumberField.logHeight₁_eq c, hinf]
  linarith [key, hfin, h_loc_4161, h_loc_20423]

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
