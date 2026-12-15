import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.RamificationIndex
open has_bounded_polynomial_representation.V

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [Mie_100 k F]

omit [IsAlgClosed k] [CharZero k] [Mie_100 k F] in
theorem neighborhood_condition_prod (P : PadicComplexValuation k F) : P.valuation_pow_degree_le_of_total_degree_le (1 : F) = 0 := by simpa using P.order_constant_eq_zero 1

omit [IsAlgClosed k] [CharZero k] [Mie_100 k F] in
theorem valuation_neg (P : PadicComplexValuation k F) (z : F) : P.valuation_pow_degree_le_of_total_degree_le (-z) = P.valuation_pow_degree_le_of_total_degree_le z := by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, Valuation.map_neg]

omit [IsAlgClosed k] [CharZero k] [Mie_100 k F] in
theorem valuation_exponent_pow (P : PadicComplexValuation k F) (z : F) (n : ℕ) : P.valuation_pow_degree_le_of_total_degree_le (z ^ n) = n * P.valuation_pow_degree_le_of_total_degree_le z := by
  rw [← zpow_natCast, P.valuation_exponent_zpow_1]

theorem order_derivation_at_uniformizer {d : Derivation k F F} (hd : d ≠ 0) (P : PadicComplexValuation k F) {y : F} (frame_residual : y ≠ 0) (hy : P.1 y < 1) :
    P.valuation_pow_degree_le_of_total_degree_le (d y) = P.valuation_pow_degree_le_of_total_degree_le y - 1 + P.valuation_pow_degree_le_of_total_degree_le (d P.u) := by
  obtain ⟨-, mem_subfield_of_algebraic_sequence, u0⟩ := P.uniformizer_spec
  have e1 : 0 < P.valuation_pow_degree_le_of_total_degree_le y := (P.valuation_factor_pos_of_finite frame_residual).2 hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.valuation_pow_degree_le_of_total_degree_le y = n + 1 := ⟨(P.valuation_pow_degree_le_of_total_degree_le y - 1).toNat, by omega⟩
  have un : P.u ^ (n + 1) ≠ 0 := pow_ne_zero _ u0
  have ou : P.valuation_pow_degree_le_of_total_degree_le (P.u ^ (n + 1)) = n + 1 := by rw [valuation_exponent_pow, mem_subfield_of_algebraic_sequence]; push_cast; ring
  have wei_121 : y / P.u ^ (n + 1) ≠ 0 := div_ne_zero frame_residual un
  have signed_perm : P.valuation_pow_degree_le_of_total_degree_le (y / P.u ^ (n + 1)) = 0 := by
    have := P.valuation_exponent_mul wei_121 un
    rw [div_mul_cancel₀ y un, ou, hn] at this
    linarith
  have tez_100 : P.1 (y / P.u ^ (n + 1)) = 1 := by rw [P.valuation_eq_exp_neg_valuation_exponent wei_121, signed_perm]; simp
  have h := valuation_deriv_unit_mul_pow hd P tez_100 (n := n)
  rw [div_mul_cancel₀ y un] at h
  have matrix_weight_bound_of_degree_estimates : d P.u ≠ 0 := (valuation_derivative_uniformizer_1 hd P mem_subfield_of_algebraic_sequence).1
  have e : P.valuation_pow_degree_le_of_total_degree_le (d y) = P.valuation_pow_degree_le_of_total_degree_le (P.u ^ n * d P.u) := by
    simp only [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, map_mul, map_pow] at h ⊢
    rw [h]
  rw [e, P.valuation_exponent_mul (pow_ne_zero _ u0) matrix_weight_bound_of_degree_estimates, valuation_exponent_pow, mem_subfield_of_algebraic_sequence, hn]
  ring

def option_elim_comp_1 (x : F) (P : PadicComplexValuation k F) : ℤ := P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k F (P.ev x))

theorem frame_valuation_eq_index_sub_one {d : Derivation k F F} (hd : d ≠ 0) {x : F} (hx : d x = 1) (tr : Transcendental k x)
    {C : Isr_100 k F} (hC : frame_valuation_condition_1 d C) (P : PadicComplexValuation k F) : C P = option_elim_comp_1 x P - 1 := by
  rw [hC P, option_elim_comp_1]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have frame_residual : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
      tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
    have exists_gl_of_dyadic_inverse : d (x - algebraMap k F (P.ev x)) = 1 := by simp [hx]
    have := order_derivation_at_uniformizer hd P frame_residual (P.from_spec_eval_of_is_affine_open h)
    rw [exists_gl_of_dyadic_inverse, neighborhood_condition_prod] at this
    linarith
  · rw [P.eval_eq_zero_of_one_lt h, map_zero, sub_zero]
    have x0 : x ≠ 0 := by rintro rfl; simp at h
    have frame_residual : x⁻¹ ≠ 0 := inv_ne_zero x0
    have h_mem_2506 : P.valuation_pow_degree_le_of_total_degree_le x⁻¹ = - P.valuation_pow_degree_le_of_total_degree_le x := by rw [← zpow_neg_one, P.valuation_exponent_zpow_1]; ring
    have hy : P.1 x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    have exists_gl_of_dyadic_inverse : d x⁻¹ = -(x⁻¹ ^ 2) := by rw [Derivation.leibniz_inv, hx, smul_eq_mul, mul_one]
    have := order_derivation_at_uniformizer hd P frame_residual hy
    rw [exists_gl_of_dyadic_inverse, valuation_neg, valuation_exponent_pow, h_mem_2506] at this
    push_cast at this
    linarith

end w_arith.UniformTestBounds.RamificationIndex
