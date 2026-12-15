import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.ValuationSubmodules
open has_bounded_polynomial_representation.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mem_section_diff_iff_valuation_eq {D : Isr_100 k F} {P : PadicComplexValuation k F} {x : F} (hx : x ∈ galois_double_theta_translate D) :
    x ∉ galois_double_theta_translate (D - field_range_le_of_ratios_generate P) ↔ P.1 x = WithZero.exp (D P) := ⟨valuation_eq_exp_divisor hx, not_mem_of_exact_valuation⟩

theorem valuation_exponent_eq_neg {P : PadicComplexValuation k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : P.valuation_pow_degree_le_of_total_degree_le x = -n := order_eq_neg_exponent h

theorem ne_zero_of_valuation_eq_exp {P : PadicComplexValuation k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : x ≠ 0 := by
  rintro rfl; simp only [map_zero] at h; exact WithZero.exp_ne_zero h.symm

theorem ord_div {P : PadicComplexValuation k F} {x y : F} (x0 : x ≠ 0) (frame_residual : y ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le (y / x) = P.valuation_pow_degree_le_of_total_degree_le y - P.valuation_pow_degree_le_of_total_degree_le x := by
  rw [div_eq_mul_inv, P.valuation_exponent_mul frame_residual (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.valuation_exponent_zpow_1]; ring

variable [IsAlgClosed k] [Mie_100 k F]

theorem pole_divisor_quotient_eq {D : Isr_100 k F} {x y : F} (hx : x ∈ galois_double_theta_translate D) (hy : y ∈ galois_double_theta_translate D) (x0 : x ≠ 0) (frame_residual : y ≠ 0)
    (h : ∀ P, P.1 x = WithZero.exp (D P) ∨ P.1 y = WithZero.exp (D P)) :
    (exists_monic_division_degree_bound k (y / x))⁻ = exists_monic_division_degree_bound k x + D := by
  ext P
  have ex := (mem_divisor_space_iff_2 x0).1 hx P
  have specialize_coefficients := (mem_divisor_space_iff_2 frame_residual).1 hy P
  have e : P.valuation_pow_degree_le_of_total_degree_le (y / x) = P.valuation_pow_degree_le_of_total_degree_le y - P.valuation_pow_degree_le_of_total_degree_le x := by
    rw [div_eq_mul_inv, P.valuation_exponent_mul frame_residual (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.valuation_exponent_zpow_1]; ring
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.add_apply, local_order_eq_valuation_exponent, local_order_eq_valuation_exponent, e,
    Finsupp.zero_apply]
  rcases h P with h | h
  · rw [valuation_exponent_eq_neg h]; omega
  · rw [valuation_exponent_eq_neg h]; omega

end w_arith.UniformTestBounds.ValuationSubmodules
