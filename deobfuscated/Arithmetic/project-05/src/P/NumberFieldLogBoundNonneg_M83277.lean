import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open NumberField Module w_arith.translated_modular_norm

namespace number_field_mv_polynomial_bound

theorem number_field_log_bound_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ number_field_log_bound F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold number_field_log_bound
  linarith

theorem le_weighted_sum_of_one_le {ι : Type} [Fintype ι] (m u : ι → ℝ) (hm : ∀ v, 1 ≤ m v) (hu : ∀ v, 0 ≤ u v) (w : ι) :
    u w ≤ ∑ v, m v * u v := by
  calc u w ≤ m w * u w := le_mul_of_one_le_left (hu w) (hm w)
    _ ≤ ∑ v, m v * u v :=
      Finset.single_le_sum (f := fun v => m v * u v)
        (fun v _ => mul_nonneg (le_trans zero_le_one (hm v)) (hu v)) (Finset.mem_univ w)

end number_field_mv_polynomial_bound

open number_field_mv_polynomial_bound in
theorem number_field_polynomial_bound_111 : number_field_mv_polynomial_bound := by
  intro hP F _ _ x y hy height_linear_forms_le w
  set h := AbcStatement_1.ht ((x : F) / y)
  set t : InfinitePlace F → ℝ := fun v => Real.log (max (v (x : F)) (v (y : F))) with ht
  have hsum := hP F x y hy
  have hN : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) := Real.log_natCast_nonneg _
  have h_loc_2456 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_loc_20176 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + number_field_log_bound F - t v) ≤ finrank ℚ F * number_field_log_bound F := by
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + number_field_log_bound F - t v) =
        (∑ v : InfinitePlace F, (v.mult : ℝ)) * (h + number_field_log_bound F) - ∑ v : InfinitePlace F, (v.mult : ℝ) * t v := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, h_loc_2456]
    simp only [ht]
    linarith
  have hw := le_weighted_sum_of_one_le (fun v : InfinitePlace F => (v.mult : ℝ)) (fun v => h + number_field_log_bound F - t v)
    (fun v => InfinitePlace.one_le_mult) (fun v => by simp only [ht]; linarith [height_linear_forms_le v]) w
  have hL := number_field_log_bound_nonneg F
  simp only [ht] at hw
  linarith

end w_arith.ridout_form_condition
