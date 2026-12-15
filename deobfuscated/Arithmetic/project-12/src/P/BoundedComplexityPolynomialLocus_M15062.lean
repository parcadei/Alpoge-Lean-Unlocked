import P.ExistsPeriodGrowthBounds_M16281

noncomputable section
namespace w_arith.ValueGroupArithmetic
open w_arith.PolyValuations

theorem char_two_polynomial_identity {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p m e y k l h w b c G i j x n Q N a d : B}
    (hQ : Q = s * (1 + t) + p * r * t + h * t) (hs : s ^ 2 + t + p ^ 2 * s - (e * Q + k * t ^ 2 + l * 1) = y * G)
    (hr : r ^ 2 = Q + n) (h4 : e ^ 2 + m = y ^ 2 * i) (h5 : k ^ 2 + l ^ 2 + h ^ 4 + m * (k + l) = y ^ 2 * j)
    (hx : m * p ^ 2 + e ^ 3 = y ^ 2 * x) (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r)
    (h0 : h = w + c) (hN : N = (t + m * (a + p ^ 2 * d)) * (1 + m * a)) (g1 : y ^ 2 * p = 0) (lift_compatibility_of_intertwining : y ^ 2 * k = 0)
    (level_subgroup_of_matrix_and_polynomial : y ^ 2 * l = 0) (polynomial_bound_of_joint_filtration : y ^ 2 * h = 0) (determinant_bounds_of_local_subgroups : y ^ 2 * y = 0) (continuous_polynomial_of_lie_reduction : m * y = 0) (matrix_bound_of_auxiliary_estimates : m ^ 2 = 0) (local_valuation_bound_holds_2 : m * n = 0)
    (le_add_left_1 : n ^ 2 = 0) (bracket_mem_second_step : (p ^ 2) ^ 2 * m = 0) :
    Q ^ 4 * N = y ^ 2 * (i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * G ^ 2 * t) +
      t ^ 7 * (1 + p ^ 4 * (s ^ 2 + p ^ 2 * r ^ 2 + h ^ 2) + k ^ 2 * t * N + e ^ 2 * (h ^ 2 + s ^ 2) + m * p ^ 2 * Q +
        m * k + m * a + m + m * p ^ 2 * b) +
      (t ^ 3 + p ^ 4 * t * s ^ 2 + l ^ 2 * N + e ^ 2 * (h ^ 2 * t ^ 3 + t * s ^ 2) + m * l * t ^ 3 +
        t ^ 2 * m * (a + p ^ 2 * d) + m * (1 + p ^ 2 * w) * t ^ 3) := by
  have definable_formula_exists_arrays : Q ^ 2 = s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2 := by
    c2 two, (Q + s * (1 + t) + p * r * t + h * t) * hQ
  have definable_exists_finite_coefficient_data : Q ^ 4 = s ^ 4 * (1 + t) ^ 4 + p ^ 4 * Q ^ 2 * t ^ 4 + h ^ 4 * t ^ 4 := by
    c2 two, (Q ^ 2 + s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2) * definable_formula_exists_arrays +
      p ^ 4 * t ^ 4 * ((r ^ 2 + Q + n) * hr + le_add_left_1)
  have determinant_product_equations_of_pos : s ^ 4 = t ^ 2 + p ^ 4 * s ^ 2 + e ^ 2 * Q ^ 2 + k ^ 2 * t ^ 4 + l ^ 2 + y ^ 2 * G ^ 2 := by
    c2 two, (s ^ 2 + t + p ^ 2 * s + e * Q + k * t ^ 2 + l + y * G) * hs
  have hA : e ^ 2 * s ^ 2 = e ^ 2 * t + m * p ^ 2 * s + m * p ^ 2 * Q + y ^ 2 * x * s * (1 + t) + m * (k * t ^ 2 + l) := by
    c2 two, e ^ 2 * hs + (p ^ 2 * s + k * t ^ 2 + l + y * G) * h4 + i * (p * s * g1 + t ^ 2 * lift_compatibility_of_intertwining + level_subgroup_of_matrix_and_polynomial + G * determinant_bounds_of_local_subgroups) +
      G * continuous_polynomial_of_lie_reduction + Q * hx + y ^ 2 * x * hQ + x * t * (r * g1 + polynomial_bound_of_joint_filtration)
  have hB : e ^ 2 * Q ^ 2 = e ^ 2 * s ^ 2 * (1 + t) ^ 2 + m * p ^ 2 * Q * t ^ 2 + e ^ 2 * h ^ 2 * t ^ 2 := by
    c2 two, e ^ 2 * definable_formula_exists_arrays + p ^ 2 * r ^ 2 * t ^ 2 * h4 + i * p * r ^ 2 * t ^ 2 * g1 + m * p ^ 2 * t ^ 2 * hr +
      p ^ 2 * t ^ 2 * local_valuation_bound_holds_2
  have hC : m * Q ^ 4 = m * (t ^ 2 * (1 + t) ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) := by
    c2 two, m * definable_exists_finite_coefficient_data + m * (1 + t) ^ 4 * determinant_product_equations_of_pos + (Q ^ 2 * t ^ 4 + s ^ 2 * (1 + t) ^ 4) * bracket_mem_second_step + m * Q ^ 2 * (1 + t) ^ 4 * h4 +
      m * t ^ 4 * h5 + (Q ^ 2 * (1 + t) ^ 4 + (k + l) * t ^ 4) * matrix_bound_of_auxiliary_estimates +
      y * (i * Q ^ 2 * (1 + t) ^ 4 + j * t ^ 4 + G ^ 2 * (1 + t) ^ 4) * continuous_polynomial_of_lie_reduction
  have exists_symplectic_action_with_shift : N = t + m * (a * (1 + t) + p ^ 2 * d) := by c2 two, hN + a * (a + p ^ 2 * d) * matrix_bound_of_auxiliary_estimates
  c2 two, (Q ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) * exists_symplectic_action_with_shift + (a * (1 + t) + p ^ 2 * d) * hC + t * definable_exists_finite_coefficient_data + t * (1 + t) ^ 4 * determinant_product_equations_of_pos +
    p ^ 4 * t ^ 5 * definable_formula_exists_arrays + t * (1 + t) ^ 4 * hB + t ^ 3 * (1 + t) ^ 2 * hA + t ^ 5 * h5 + t ^ 4 * (1 + t) ^ 2 * h4 +
    m * (t ^ 3 + t ^ 6) * ha + m * p ^ 2 * t ^ 6 * (hd + h0) + m * p ^ 2 * t ^ 5 * hQ

namespace GradedFractionGenerators
variable {κ : Type} [Field κ] {G : GradedFractionGenerators κ} {t s : κ} (ht : t ∉ G.C) (eval_sum_smul_basis : s ^ 2 = t)
include ht eval_sum_smul_basis
theorem bounded_complexity_polynomial_locus {c x : κ} {k : ℕ} (hc : c ∈ G.C) (hx : G.H t k x) (e : c = s * x) : c = 0 ∧ x = 0 := by
  obtain ⟨h1, h2⟩ := zero' ht (pow_mem hc 2) (hx.pow 2) (by rw [e, mul_pow, eval_sum_smul_basis])
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
theorem coeff_eq_zero_of_quartic_relation {a b c : κ} (ha : a ∈ G.C) (hb : b ∈ G.C) (hc : c ∈ G.C)
    (e : a * (t * (1 + t) ^ 2) + b * t ^ 4 + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h1, h2⟩ := zero' (k := 3) (x := a * (1 + t) ^ 2 + b * t ^ 3) ht hc (by hh) (by c2 G.two, e)
  obtain ⟨h3, h4⟩ := zero' (k := 2) (x := a * t + b * t ^ 2) ht ha (by hh) (by c2 G.two, h2)
  rw [h3, zero_mul, zero_add] at h4
  exact ⟨h3, (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 (frame_coeff_ne_zero_of_not_translated ht)), h1⟩
theorem theta_relations_of_base {i j x g y y' u u' : κ} (hi : i ∈ G.C) (hj : j ∈ G.C) (hx : x ∈ G.C) (hs : G.H t 1 s) (hg : G.H t 2 g)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (e1 : i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * g ^ 2 * t = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') :
    ∃ c ∈ G.C, x = 0 ∧ g ^ 2 = i * (t * (1 + t) ^ 2) + c * t ^ 4 + (c + j) ∧ u = (i + c * t) ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, spe_100⟩ := exists_square_decomposition_of_quartic ht hg hu hu' e2
  rw [spe_100] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * (1 + t) ^ 2 + j * t + a + t * b + t ^ 4 * a + t ^ 3 * y := ⟨_, rfl⟩
  have exists_factorial_unit_threshold_of_std : G.H t 6 z := by rw [hz]; hh
  have h1 := (presentation_support_restriction (G := G) (t := t) (k := 7) (j := 0) (x := x * s * (1 + t) ^ 3 + t * z) (y := y' + t * b) (top_self_pow 3)
    (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz)).toC
  have h2 := (bounded_complexity_polynomial_locus (k := 7) (x := x * (1 + t) ^ 3 + s * z) ht eval_sum_smul_basis h1 (by hh) (by linear_combination -z * eval_sum_smul_basis)).2
  obtain ⟨rfl, -⟩ := bounded_complexity_polynomial_locus (k := 6) (x := z + x * s * (1 + t + t ^ 2)) ht eval_sum_smul_basis hx (by hh)
    (by c2 two, h2 + x * (1 + t + t ^ 2) * eval_sum_smul_basis)
  obtain ⟨c, hc, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := polynomial_expression_bound_map_of_monomials ht ha hb hi hj hi (exi_119 (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨c, hc, rfl, by rw [spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions]; c2 two, two, by rw [finite_prime_condition_of_max_valuation_diff]⟩
omit ht eval_sum_smul_basis in
theorem valuation_sq_eq_one_of_small_one_add (d : G.D) (h : G.v d (1 + t) < 1) : G.v d (t ^ 2) = 1 := by
  rw [map_pow, show t = 1 + (1 + t) by c2 G.two, G.two, Valuation.map_one_add_of_lt _ h, one_pow]
end GradedFractionGenerators

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "T" => hom_200 K t
theorem exists_maximal_kernel_element (c : complex_function_subalgebra K t) : ∃ (B : Type) (_ : CommRing B) (φ : complex_function_subalgebra K t →+* B), φ c = 0 ∧ ∀ g, φ g = 0 → o153732 g ≤ o153732 c :=
  ⟨complex_function_subalgebra K t ⧸ Ideal.span {c}, inferInstance, Ideal.Quotient.mk _,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c), fun g h => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
      exact mul_le_left_1 _ _⟩
theorem positive_and_sq_eq_scaled_det {f g : complex_function_subalgebra K t} (h : o153732 (f ^ 2) < o153732 (g ^ 2)) : o153732 f < o153732 g := by
  rw [sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1] at h; exact lt_of_pow_lt_pow_left₀ 2 (exists_finite_order_perturbation _) h
theorem le_of_pow_le_pow {f g : complex_function_subalgebra K t} {n : ℕ} (hn : n ≠ 0) (h : o153732 (f ^ n) ≤ o153732 (g ^ n)) : o153732 f ≤ o153732 g := by
  rw [sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1] at h; exact le_of_pow_le_pow_left₀ hn (exists_finite_order_perturbation _) h
theorem product_lt_square {f g c : complex_function_subalgebra K t} (a : o153732 f < o153732 c) (b : o153732 g ≤ o153732 c) : o153732 (f * g) < o153732 (c ^ 2) := by
  rw [sum_compl_coordinates_pow_nonneg_1, pow_two]
  exact (sum_compl_coordinates_mul_nonneg_1 f g).trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos a b (exists_finite_order_perturbation _) ((exists_finite_order_perturbation _).trans_lt a))
theorem PeriodGrowthBounds.up {c f g : complex_function_subalgebra K t} (h : PeriodGrowthBounds c) (h0 : c ≠ 0) (a : o153732 f < o153732 g) : o153732 (c * f) < o153732 (c * g) := by
  rw [h.sum_compl_coordinates_mul_nonneg_1, h.sum_compl_coordinates_mul_nonneg_1]; exact mul_lt_mul_of_pos_left a (norm_pos_of_ne_zero_1 h0)
theorem BlockMatrixModel.exists_quadratic_period_solution [IsAlgClosed K] (C : BlockMatrixModel K t) {φ : complex_function_subalgebra K t} (h : PeriodGrowthBounds φ) : ∃ b, PeriodGrowthBounds b ∧ b ^ 2 = 1 + φ * b := by
  obtain ⟨y, exists_residue_unit_generator, hy, h1⟩ : ∃ y, PeriodGrowthBounds y ∧ y ^ 2 = φ ^ 2 + 4 ∧ o153732 (φ + y) ≤ o153732 (2 : complex_function_subalgebra K t) := by
    obtain ⟨y, exists_residue_unit_generator, hy⟩ := (show PeriodGrowthBounds (φ ^ 2 + 4) by cn).coordinate_derivative_of_simple_root two_pos
    by_contra b
    have evr_100 : o153732 (2 : complex_function_subalgebra K t) < o153732 (φ + y) := lt_of_not_ge fun z => b ⟨y, exists_residue_unit_generator, hy, z⟩
    have blm_100 : o153732 (2 : complex_function_subalgebra K t) < o153732 (φ + -y) := lt_of_not_ge fun z => b ⟨-y, exists_residue_unit_generator.exi_106, by rw [neg_sq, hy], z⟩
    have := mul_lt_mul'' evr_100 blm_100 (exists_finite_order_perturbation _) (exists_finite_order_perturbation _)
    rw [← (PeriodGrowthBounds.linear_differential_operator_identity 2).sum_compl_coordinates_mul_nonneg_1, ← (h.add exists_residue_unit_generator).sum_compl_coordinates_mul_nonneg_1, ← operator_neg,
      show (φ + y) * (φ + -y) = -(2 * 2) by linear_combination -hy] at this
    exact this.false
  obtain ⟨b, hb, valuation_det_le_of_span, -⟩ := (PeriodGrowthBounds.linear_differential_operator_identity 2).galois_prime_set_estimate h1
  exact ⟨b, valuation_det_le_of_span (h.add exists_residue_unit_generator), mul_left_cancel₀ (pow_ne_zero 2 C.double_imaginary_cube_add_ne_zero) (by
    linear_combination hy - (y - φ + 2 * b) * hb)⟩

end w_arith.ValueGroupArithmetic
