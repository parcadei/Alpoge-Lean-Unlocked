import P.PairedIntegralsEqDiagonal_M73269

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w_arith.PolynomialLinearAlgebra_1.Field w_arith.PolynomialLinearAlgebra_1.Genus_1

namespace local_height_balance

variable {F : Type} [Field F] [NumberField F]

lemma finite_log_sum_eq_neg_infinite_log_sum {x : F} (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace F, Real.log (v x) =
      -∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) := by
  have h := NumberField.prod_abs_eq_one hx
  have h2 : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.mpr hx
  have hl := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h),
    Real.log_one, Real.log_prod (fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hx) _).ne')] at hl
  simp only [Real.log_pow] at hl
  rw [← Real.log_finprod h2]
  linarith

lemma finite_valuation_ne_one_1 {x : F} (hx : x ≠ 0) : {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

lemma finite_poles (a : F) : {v : FinitePlace F | 1 < v a}.Finite := by
  by_cases ha : a = 0
  · refine Set.finite_empty.subset fun v (wed_100 : 1 < v a) => ?_
    rw [ha, map_zero] at wed_100
    exact absurd wed_100 (by norm_num)
  · exact (finite_valuation_ne_one_1 ha).subset fun v wed_100 => ne_of_gt wed_100

lemma log_height_eq_sum_places {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) (v : FinitePlace F) :
    Real.log (v ((R : F) * (if v a < 1 then 1 else a ^ e) / b)) =
      Real.log (v (R : F)) + e * log⁺ (v a) - Real.log (v b) := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have h_mem_2323 : v (R : F) ≠ 0 := (FinitePlace.pos_iff.mpr hR').ne'
  have hvb : v b ≠ 0 := (FinitePlace.pos_iff.mpr hb).ne'
  split_ifs with h
  · rw [mul_one, map_div₀, Real.log_div h_mem_2323 hvb,
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h.le)]
    ring
  · rw [not_lt] at h
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      norm_num at h
    have hva : v a ≠ 0 := (FinitePlace.pos_iff.mpr ha).ne'
    rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero h_mem_2323 (pow_ne_zero _ hva)) hvb,
      Real.log_mul h_mem_2323 (pow_ne_zero _ hva), Real.log_pow,
      Real.posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg v a)]; exact h)]

lemma exists_finite_generators_affine_image {a b : F} {e R : ℕ} (hb : b ≠ 0) (hR : R ≠ 0) :
    {v : FinitePlace F | v ((R : F) * (if v a < 1 then 1 else a ^ e) / b) ≠ 1}.Finite := by
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  refine (((finite_valuation_ne_one_1 hR').union (finite_valuation_ne_one_1 hb)).union (finite_poles a)).subset ?_
  intro v wed_100
  simp only [Set.mem_ofPred_eq] at wed_100
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hn
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn
  apply wed_100
  split_ifs with h
  · rw [mul_one, map_div₀, h1, h2, div_one]
  · have : v a = 1 := le_antisymm h3 (not_lt.mp h)
    rw [map_div₀, map_mul, map_pow, h1, h2, this]
    simp

end local_height_balance

theorem local_height_balance_law : local_height_balance := by
  intro F _ _ a b e R c hb hR hc
  obtain rfl : c = fun v => (R : F) * (if v a < 1 then 1 else a ^ e) / b := funext hc
  refine ⟨local_height_balance.exists_finite_generators_affine_image hb hR, ?_⟩
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have projective_family_weight_2 : (Function.support fun v : FinitePlace F => Real.log (v (R : F))).Finite :=
    (local_height_balance.finite_valuation_ne_one_1 hR').subset fun v wed_100 h1 => wed_100 (by simp [h1])
  have bilinear_mem_shifted_stage : (Function.support fun v : FinitePlace F => Real.log (v b)).Finite :=
    (local_height_balance.finite_valuation_ne_one_1 hb).subset fun v wed_100 h1 => wed_100 (by simp [h1])
  have coordinate_row_pairing : (Function.support fun v : FinitePlace F => (e : ℝ) * log⁺ (v a)).Finite := by
    refine (local_height_balance.finite_poles a).subset fun v wed_100 => ?_
    simp only [Function.mem_support] at wed_100
    by_contra h
    apply wed_100
    rw [(Real.posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg v a)]; exact not_lt.mp h), mul_zero]
  simp_rw [local_height_balance.log_height_eq_sum_places hb hR]
  rw [finsum_sub_distrib (projective_family_weight_2.union coordinate_row_pairing |>.subset (Function.support_add _ _)) bilinear_mem_shifted_stage,
    finsum_add_distrib projective_family_weight_2 coordinate_row_pairing, ← mul_finsum, local_height_balance.finite_log_sum_eq_neg_infinite_log_sum hR', local_height_balance.finite_log_sum_eq_neg_infinite_log_sum hb,
    NumberField.logHeight₁_eq]
  have hRs : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R : F)) =
      Module.finrank ℚ F * Real.log R := by
    simp only [InfinitePlace.map_natCast]
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w b) - e * log⁺ (w a)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w b) -
        e * ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hRs, hS]
  ring

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
