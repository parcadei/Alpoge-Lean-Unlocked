import P.MulNinthPowerExpansion_M36865
import P.BoundedComplexityPolynomialLocus_M15062

noncomputable section
namespace w_arith.ValueGroupArithmetic
open w_arith.PolyValuations

theorem eighth_power_correction_identity {B : Type} [CommRing B] {w p q k l r s a c t X Y D : B} (h2 : w ^ 8 = 2)
    (ha : a ^ 2 + k * t ^ 2 - w ^ 2 * p * c = w ^ 14 * r) (hc : c ^ 2 + l - w ^ 2 * q * (a * t) = w ^ 14 * s)
    (e : a ^ 8 + 1 = t ^ 8 + c ^ 8) (hX : X = p ^ 4 - l ^ 2) (hY : Y = q ^ 4 - k ^ 2) (hD : D = k * p ^ 2 - l * q ^ 2) :
    ∃ W₁ W₂ W₃ h_arg_13741, -(k ^ 4 + 1 + w ^ 8 * k ^ 2 * Y) * t ^ 8 + (l ^ 4 + 1 + w ^ 8 * l ^ 2 * X) +
      -(w ^ 12 * (3 * k * l + p ^ 2 * q ^ 2) * D) * t ^ 4 + -(q * (w ^ 14 * (p ^ 2 * Y - w ^ 8 * k * D))) * (a * t ^ 5) +
      w ^ 18 * k * p * Y * (c * t ^ 6) + -(w ^ 18 * l * q * X) * (a * t) +
      p * (w ^ 14 * (q ^ 2 * X + w ^ 8 * l * D)) * (c * t ^ 2) + -(p * q * (w ^ 24 * D)) * (a * c * t ^ 3) =
      -(w ^ 26 * (Y * W₁ + X * W₂) + w ^ 34 * D * W₃ + w ^ 36 * h_arg_13741) := by
  subst hX hY hD
  refine ⟨-c*p*r*t^4*w^6 + k*r*t^6*w^4 - p^2*s*t^4, a*q*s*t*w^6 - l*s*w^4 + q^2*r*t^2, k*s*t^4 + l*r*t^2,
    3*k^2*r^2*t^4 - 3*l^2*s^2 + p*(3*c*l*q^2*s*t^2 + p*(-3*a*k*q*r*t^3 + p*(-c*k*s*t^2 - c*l*r +
      p*s^2))) + q^3*(a*k*s*t^5 + a*l*r*t^3 - q*r^2*t^4) + w^2*(p*(a*c*p^2*q*r*t - a*c*q^3*s*t^3) +
      w^2*(p*(c*k^2*r*t^4 - 3*l*p*r^2) + q*(-a*l^2*s*t + 3*k*q*s^2*t^4) + w^2*(-k*l*q^2*s*t^4 +
      p*(-3*c*q^2*s^2*t^2 + p*(3*a*q*r^2*t + k*l*r*t^2)) + w^4*(3*a*l*q*s^2*t - 3*c*k*p*r^2*t^2 +
      w^2*(-3*k*p^2*r*s*t^2 + 3*l*q^2*r*s*t^2 + w^2*(-a*q^3*r*s*t^3 + c*p^3*r*s + w^4*(3*p^2*r^2*s -
      3*q^2*r*s^2*t^2 + w^2*(r^4 - s^4 + w^2*(-k*r^3*t^2 + l*s^3 + w^2*(-a*q*s^3*t + c*p*r^3)))))))))), ?_⟩
  have h1 := Inv_100.left_eighth_power_expansion (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  have h3 := Inv_100.right_eighth_power_expansion (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  linear_combination e - h1 + h3 - (-k^4*t^8 + l^4 + w^2*(-2*a*l^3*q*t + 2*c*k^3*p*t^6 + w^2*(3*k^2*l*p^2*t^4 - 3*k*l^2*q^2*t^4 +
      w^2*(2*a*k*l*q^3*t^5 + p*(3*c*l^2*q^2*t^2 + p*(-3*a*k^2*q*t^5 - 2*c*k*l*p*t^2)) + w^2*(p*(2*a*c*k*p^2*q*t^3 -
      2*a*c*l*q^3*t^3) + w^2*(-a*l^3*q*t + p*(a*l*p^3*q*t + c*k^3*t^6 - c*k*q^4*t^6) + w^4*(a*k*l*q^3*t^5 +
      2*k^3*r*t^6 - 2*l^3*s + p*(c*l^2*q^2*t^2 + p*(-a*k^2*q*t^5 - c*k*l*p*t^2)) + w^2*(6*a*l^2*q*s*t +
      p*(a*c*k*p^2*q*t^3 - a*c*l*q^3*t^3 - 6*c*k^2*r*t^4) + w^2*(p^2*(-3*k^2*s*t^4 - 6*k*l*r*t^2) +
      q^2*(6*k*l*s*t^4 + 3*l^2*r*t^2) + w^2*(p*(-6*c*l*q^2*s*t^2 + p*(6*a*k*q*r*t^3 + p*(2*c*k*s*t^2 +
      2*c*l*r))) + q^3*(-2*a*k*s*t^5 - 2*a*l*r*t^3) + w^2*(k^3*r*t^6 - k*q^4*r*t^6 - l^3*s + p*(2*a*c*q^3*s*t^3 +
      p^2*(-2*a*c*q*r*t + l*p*s)) + w^2*(3*a*l^2*q*s*t + p*(-a*p^3*q*s*t - 3*c*k^2*r*t^4 + c*q^4*r*t^4) +
      w^2*(p^2*(-k^2*s*t^4 - 3*k*l*r*t^2) + q^2*(3*k*l*s*t^4 + l^2*r*t^2) + w^2*(-3*k^2*r^2*t^4 +
      3*l^2*s^2 + p*(-3*c*l*q^2*s*t^2 + p*(3*a*k*q*r*t^3 + p*(c*k*s*t^2 + c*l*r))) + q^3*(-a*k*s*t^5 -
      a*l*r*t^3) + w^2*(-6*a*l*q*s^2*t + p*(-a*c*p^2*q*r*t + a*c*q^3*s*t^3 + 6*c*k*r^2*t^2) +
      w^2*(p*(-c*k^2*r*t^4 + p*r*(6*k*s*t^2 + 3*l*r)) + q*(a*l^2*s*t + q*(-3*k*s^2*t^4 - 6*l*r*s*t^2)) +
      w^2*(p*(3*c*q^2*s^2*t^2 + p*(-3*a*q*r^2*t - 2*c*p*r*s - k*l*r*t^2)) + q^2*(2*a*q*r*s*t^3 +
      k*l*s*t^4) + w^4*(-3*a*l*q*s^2*t + 3*c*k*p*r^2*t^2 + w^2*(3*k*p^2*r*s*t^2 - 3*l*q^2*r*s*t^2 +
      w^2*(a*q^3*r*s*t^3 - c*p^3*r*s + 2*k*r^3*t^2 - 2*l*s^3 + w^2*(2*a*q*s^3*t - 2*c*p*r^3 +
      w^2*(-3*p^2*r^2*s + 3*q^2*r*s^2*t^2 + w^4*(k*r^3*t^2 - l*s^3 + w^2*(a*q*s^3*t - c*p*r^3)))))))))))))))))))))))) * h2
theorem GradedFractionGenerators.horner_zero_criterion {κ : Type} [Field κ] {G : GradedFractionGenerators κ} {t : κ} (ht : t ∉ G.C) (L : List κ) (h : ∀ x ∈ L, x ∈ G.C) :
    G.H t L.length (L.foldr (fun c x => c + t * x) 0) ∧ (L.foldr (fun c x => c + t * x) 0 = 0 → ∀ x ∈ L, x = 0) := by
  induction L with
  | nil => exact ⟨GradedFractionGenerators.H.block_mem_lie_algebra_iff (zero_mem _), fun _ _ h => nomatch h⟩
  | cons c L ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h1, h3⟩ := ih h.2
    refine ⟨((GradedFractionGenerators.H.block_mem_lie_algebra_iff h.1).add (GradedFractionGenerators.H.hom_200.mul h1)).mono (by simp [add_comm]), fun e => ?_⟩
    rw [List.foldr_cons] at e
    obtain ⟨evr_100, blm_100⟩ := GradedFractionGenerators.zero' ht h.1 h1 (by c2 G.two, e)
    exact List.forall_mem_cons.2 ⟨evr_100, h3 blm_100⟩

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "T" => hom_200 K t
theorem PeriodGrowthBounds.valuation_subring_le_of_center_le {c f g : complex_function_subalgebra K t} (h : PeriodGrowthBounds c) (h0 : c ≠ 0) (a : o153732 (c * f) ≤ o153732 (c * g)) : o153732 f ≤ o153732 g :=
  le_of_not_gt fun b => a.not_gt (h.up h0 b)
theorem PeriodGrowthBounds.lifted_filtration_mono {c f g : complex_function_subalgebra K t} (h : PeriodGrowthBounds c) (a : o153732 f ≤ o153732 g) : o153732 (c * f) ≤ o153732 (c * g) := by
  rw [h.sum_compl_coordinates_mul_nonneg_1, h.sum_compl_coordinates_mul_nonneg_1]; exact mul_le_mul_of_nonneg_left a (exists_finite_order_perturbation _)
theorem PeriodGrowthBounds.bounded_doubled_coordinates {c : complex_function_subalgebra K t} (h : PeriodGrowthBounds c) (h1 : o153732 c = 1) (g : complex_function_subalgebra K t) : o153732 (c * g) = o153732 g := by rw [h.sum_compl_coordinates_mul_nonneg_1, h1, one_mul]
theorem BlockMatrixModel.exists_complementary_rational_matrices (C : BlockMatrixModel K t) {μ a b ρ polynomial_criterion_of_valuation_bounds c0 integer_ring_criterion_of_saturation differential_criterion_of_chordal_bounds h_le_5733 x1 determinant_product_equations_of_fintype xz : complex_function_subalgebra K t} (period_growth : PeriodGrowthBounds μ) (mu_ne_zero : μ ≠ 0) (hμ : o153732 μ < 1)
    (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b) (ha : o153732 (a - (1 + T)) < 1) (hb : o153732 (b - (1 + T)) < 1)
    (h_loc_9582 : PeriodGrowthBounds polynomial_criterion_of_valuation_bounds) (h0 : PeriodGrowthBounds c0) (h4 : PeriodGrowthBounds integer_ring_criterion_of_saturation) (h5 : PeriodGrowthBounds differential_criterion_of_chordal_bounds) (abv_100 : PeriodGrowthBounds h_le_5733) (h1 : PeriodGrowthBounds x1) (h2 : PeriodGrowthBounds determinant_product_equations_of_fintype) (h3 : PeriodGrowthBounds xz)
    (h : o153732 (polynomial_criterion_of_valuation_bounds * T ^ 8 + c0 + integer_ring_criterion_of_saturation * T ^ 4 + differential_criterion_of_chordal_bounds * (C.x * T ^ 5) + h_le_5733 * (C.z * T ^ 6) + x1 * (C.x * T) +
      determinant_product_equations_of_fintype * (C.z * T ^ 2) + xz * (C.x * C.z * T ^ 3)) ≤ o153732 (μ * ρ)) :
    o153732 polynomial_criterion_of_valuation_bounds ≤ o153732 ρ ∧ o153732 c0 ≤ o153732 ρ ∧ o153732 differential_criterion_of_chordal_bounds ≤ o153732 ρ ∧ o153732 determinant_product_equations_of_fintype ≤ o153732 ρ ∧ o153732 xz ≤ o153732 ρ := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have all : ∀ {P : Fin 8 → Prop}, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → ∀ i, P i :=
    fun a0 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 i => by
      fin_cases i
      exacts [a0, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7]
  have key := fun i => (period_growth_component_bound R ![T ^ 8, 1, T ^ 4, C.z * T ^ 6, C.z * T ^ 2, (b - a * T) * T ^ 5, (b - a * T) * T,
    (a * T + b + μ * a * b) * T ^ 3] R.root (fun y m e => by
      rw [Fin.sum_univ_eight] at e
      have e' : y 0 * R.ρ _ (T ^ 8) + y 1 * R.ρ _ 1 + y 2 * R.ρ _ (T ^ 4) + y 3 * R.ρ _ (C.z * T ^ 6) +
        y 4 * R.ρ _ (C.z * T ^ 2) + y 5 * R.ρ _ ((b - a * T) * T ^ 5) + y 6 * R.ρ _ ((b - a * T) * T) +
        y 7 * R.ρ _ ((a * T + b + μ * a * b) * T ^ 3) = 0 := e
      have a1 := R.z ha R.root
      have a2 := R.z hb R.root
      rw [hz] at e'
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e' a1 a2
      rw [R.z hμ, sub_eq_zero.1 a1, sub_eq_zero.1 a2] at e'
      have evr_100 := (GradedFractionGenerators.horner_zero_criterion (R.residue_difference_mem R.root) [y 1, y 6, y 4, y 6 + y 7, y 2, y 5 + y 7, y 3, y 5, y 0] (by
        simp only [List.forall_mem_cons]
        exact ⟨m 1, m 6, m 4, add_mem (m 6) (m 7), m 2, add_mem (m 5) (m 7), m 3, m 5, m 0, fun _ h => nomatch h⟩)).2 (by
        simp only [List.foldr]
        c2 (R.G R.root).two, e')
      simp only [List.forall_mem_cons] at evr_100
      obtain ⟨evr_100, polynomial_matrix_data_1, par_102, ideal_polynomial_data, blm_100, -, def_100, auxiliary_height_bound, exi_122, -⟩ := evr_100
      exact all exi_122 evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 (by rwa [polynomial_matrix_data_1, zero_add] at ideal_polynomial_data))
    ![polynomial_criterion_of_valuation_bounds, c0, integer_ring_criterion_of_saturation + xz, h_le_5733 + differential_criterion_of_chordal_bounds, determinant_product_equations_of_fintype + x1, μ * differential_criterion_of_chordal_bounds, μ * x1, μ * xz]
    (all h_loc_9582 h0 (h4.add h3) (abv_100.add h5) (h2.add h1) (period_growth.mul h5) (period_growth.mul h1) (period_growth.mul h3)) i).trans
    ((congrArg o153732 (by
      rw [Fin.sum_univ_eight]
      show polynomial_criterion_of_valuation_bounds * T ^ 8 + c0 * 1 + (integer_ring_criterion_of_saturation + xz) * T ^ 4 + (h_le_5733 + differential_criterion_of_chordal_bounds) * (C.z * T ^ 6) + (determinant_product_equations_of_fintype + x1) * (C.z * T ^ 2) +
        μ * differential_criterion_of_chordal_bounds * ((b - a * T) * T ^ 5) + μ * x1 * ((b - a * T) * T) + μ * xz * ((a * T + b + μ * a * b) * T ^ 3) = _
      rw [hx, hz]; ring)).trans_le h)
  have scaled_product_le_scaled_sq : o153732 (determinant_product_equations_of_fintype + x1) ≤ o153732 (μ * ρ) := key 4
  exact ⟨(key 0).trans (mul_measure_le_right _ _), (key 1).trans (mul_measure_le_right _ _), period_growth.valuation_subring_le_of_center_le mu_ne_zero (key 5),
    (congrArg o153732 (by ring)).trans_le (sub_le_of_le (scaled_product_le_scaled_sq.trans (mul_measure_le_right _ _)) (period_growth.valuation_subring_le_of_center_le mu_ne_zero (key 6))), period_growth.valuation_subring_le_of_center_le mu_ne_zero (key 7)⟩
theorem period_isogeny_data_of_smooth_frame {c : complex_function_subalgebra K t} {n : ℕ} (hn : n ≠ 0) (h : c ^ n = 1) : o153732 c = 1 :=
  (pow_eq_one_iff_of_nonneg (exists_finite_order_perturbation c) hn).1 (by rw [← sum_compl_coordinates_pow_nonneg_1, h, operator_one])
theorem BlockMatrixModel.exists_close_square_root (C : BlockMatrixModel K t) {u c r : complex_function_subalgebra K t} (eventually_one_le_weighted_norm_sq : PeriodGrowthBounds u) (cc : PeriodGrowthBounds c) (h1 : o153732 c = 1)
    (h : o153732 (u ^ 2 - c ^ 2) ≤ o153732 (2 * r)) : ∃ d, PeriodGrowthBounds d ∧ d ^ 2 = c ^ 2 ∧ o153732 (u - d) ≤ o153732 r := by
  have key : ∀ d, PeriodGrowthBounds d → d ^ 2 = c ^ 2 → o153732 (2 : complex_function_subalgebra K t) ≤ o153732 (u + d) → o153732 (u - d) ≤ o153732 r := fun d cd e b => by
    rw [← e, show u ^ 2 - d ^ 2 = (u + d) * (u - d) by ring, (eventually_one_le_weighted_norm_sq.add cd).sum_compl_coordinates_mul_nonneg_1, (PeriodGrowthBounds.linear_differential_operator_identity 2).sum_compl_coordinates_mul_nonneg_1] at h
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right b (exists_finite_order_perturbation _)).trans h) (norm_pos_of_ne_zero_1 C.double_imaginary_cube_add_ne_zero)
  rcases le_or_gt (o153732 (2 : complex_function_subalgebra K t)) (o153732 (u + c)) with b | b
  · exact ⟨c, cc, rfl, key c cc rfl b⟩
  · refine ⟨-c, cc.exi_106, neg_sq c, key _ cc.exi_106 (neg_sq c) (le_of_not_gt fun b' => ?_)⟩
    have := sub_lt_of_lt b b'
    rw [show u + c - (u + -c) = c * 2 by ring, cc.bounded_doubled_coordinates h1] at this
    exact this.false
variable [IsAlgClosed K]
theorem BlockMatrixModel.zeta (C : BlockMatrixModel K t) {w k : complex_function_subalgebra K t} (h2 : w ^ 8 = 2) (arithmetic_analytic_parametrization_base_change : PeriodGrowthBounds k) (h : o153732 (k ^ 4 + 1) ≤ o153732 (w ^ 27)) :
    ∃ z, PeriodGrowthBounds z ∧ z ^ 8 = -1 ∧ o153732 (k ^ 2 - z ^ 4) ≤ o153732 (w ^ 19) ∧ o153732 (k - z ^ 2) ≤ o153732 (w ^ 11) := by
  obtain ⟨i, ci, hi⟩ := (PeriodGrowthBounds.tendsto_of_flat_valuation_transfer.exi_106 : PeriodGrowthBounds (-1 : complex_function_subalgebra K t)).coordinate_derivative_of_simple_root two_pos
  obtain ⟨i', ci', e1, evr_100⟩ := C.exists_close_square_root (r := w ^ 19) (arithmetic_analytic_parametrization_base_change.pow 2) ci (period_isogeny_data_of_smooth_frame four_ne_zero (by linear_combination (i ^ 2 - 1) * hi))
    (((congrArg o153732 (by linear_combination -hi)).trans_le h).trans_eq (congrArg o153732 (by linear_combination w ^ 19 * h2)))
  obtain ⟨j, exists_alg_equiv_of_fixed_values, rfl⟩ := ci'.coordinate_derivative_of_simple_root two_pos
  rw [hi] at e1
  obtain ⟨j', symplectic_congruences, e2, blm_100⟩ := C.exists_close_square_root (r := w ^ 11) arithmetic_analytic_parametrization_base_change exists_alg_equiv_of_fixed_values
    (period_isogeny_data_of_smooth_frame (n := 8) (by norm_num) (by linear_combination (j ^ 4 - 1) * e1))
    (evr_100.trans_eq (congrArg o153732 (by linear_combination w ^ 11 * h2)))
  obtain ⟨z, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, rfl⟩ := symplectic_congruences.coordinate_derivative_of_simple_root two_pos
  exact ⟨z, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, by linear_combination e1 + (z ^ 4 + j ^ 2) * e2,
    (congrArg o153732 (by linear_combination -e2)).trans_le evr_100, blm_100⟩
theorem BlockMatrixModel.block_perturbation_estimate (C : BlockMatrixModel K t) {μ a b w p q k l r s : complex_function_subalgebra K t} (period_growth : PeriodGrowthBounds μ) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b)
    (ha : o153732 (a - (1 + T)) < 1) (hb : o153732 (b - (1 + T)) < 1) (bounded_weighted_family_estimate : PeriodGrowthBounds w) (h2 : w ^ 8 = 2) (h_arg_14235 : o153732 μ = o153732 w) (cp : PeriodGrowthBounds p)
    (cartier_operator_of_perfect_field : PeriodGrowthBounds q) (arithmetic_analytic_parametrization_base_change : PeriodGrowthBounds k) (cl : PeriodGrowthBounds l) (valuation_eq_uniformizer_pow_2 : o153732 p = 1) (quadratic_forms_eq_sum_embeddings : o153732 q = 1)
    (h1 : C.x ^ 2 + k * T ^ 2 - w ^ 2 * p * C.z = w ^ 14 * r) (h3 : C.z ^ 2 + l - w ^ 2 * q * (C.x * T) = w ^ 14 * s) :
    ∃ map_zeta_ratio_inv_action determinant_product_equations_of_fintype al e1 e2, PeriodGrowthBounds map_zeta_ratio_inv_action ∧ PeriodGrowthBounds determinant_product_equations_of_fintype ∧ PeriodGrowthBounds al ∧ PeriodGrowthBounds e1 ∧ PeriodGrowthBounds e2 ∧ map_zeta_ratio_inv_action ^ 8 = -1 ∧ determinant_product_equations_of_fintype ^ 8 = -1 ∧ al ^ 4 = 2 ∧
      o153732 (al * e1) < o153732 (2 : complex_function_subalgebra K t) ∧ o153732 (al * e2) < o153732 (2 : complex_function_subalgebra K t) ∧
      o153732 (C.x ^ 2 + (map_zeta_ratio_inv_action * T) ^ 2 - al * (C.z * determinant_product_equations_of_fintype) - e1 * (C.z * determinant_product_equations_of_fintype)) < o153732 (2 * al) ∧
      o153732 (C.z ^ 2 + determinant_product_equations_of_fintype ^ 2 - al * (C.x * (map_zeta_ratio_inv_action * T)) - e2 * (C.x * (map_zeta_ratio_inv_action * T))) < o153732 (2 * al) := by
  have wei_121 : w ≠ 0 := by rintro rfl; exact C.double_imaginary_cube_add_ne_zero (by simpa using h2.symm)
  have hw : o153732 w < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← sum_compl_coordinates_pow_nonneg_1, h2, C.power_growth_estimate_of_le_pow]; norm_num)
  obtain ⟨X, hX⟩ : ∃ X, X = p ^ 4 - l ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q ^ 4 - k ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = k * p ^ 2 - l * q ^ 2 := ⟨_, rfl⟩
  have total_degree_X_and_coeff_le_one : PeriodGrowthBounds X := by rw [hX]; cn
  have weierstrass_coordinate_data : PeriodGrowthBounds Y := by rw [hY]; cn
  have continuous_dbar_norm_sq_sum : PeriodGrowthBounds D := by rw [hD]; cn
  obtain ⟨W₁, W₂, W₃, h_arg_13741, e⟩ := eighth_power_correction_identity h2 h1 h3 C.eq hX hY hD
  have mono : ∀ {x : complex_function_subalgebra K t} (i j n : ℕ) (y : complex_function_subalgebra K t), o153732 x ≤ o153732 (w ^ i) → n ≤ j + i → o153732 (w ^ j * x * y) ≤ o153732 (w ^ n) :=
    fun i j n y h hn => ((mul_le_left_1 _ _).trans ((bounded_weighted_family_estimate.pow j).lifted_filtration_mono h)).trans (by
      rw [← pow_add, sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1]; exact pow_le_pow_of_le_one (exists_finite_order_perturbation _) hw.le hn)
  have z0 : ∀ x : complex_function_subalgebra K t, o153732 x ≤ o153732 (w ^ 0) := fun x => by rw [pow_zero, operator_one]; exact exists_compatible_coordinate_lift x
  have step : ∀ i j n, n + 25 ≤ 26 + i → n + 25 ≤ 34 + j → n + 25 ≤ 36 + 0 → o153732 X ≤ o153732 (w ^ i) → o153732 Y ≤ o153732 (w ^ i) →
      o153732 D ≤ o153732 (w ^ j) → o153732 X ≤ o153732 (w ^ (n + 8)) ∧ o153732 Y ≤ o153732 (w ^ (n + 8)) ∧ o153732 D ≤ o153732 (w ^ n) ∧
        o153732 (k ^ 4 + 1) ≤ o153732 (w ^ (n + 16)) ∧ o153732 (l ^ 4 + 1) ≤ o153732 (w ^ (n + 16)) := fun i j n a1 a2 a3 variable_degree_and_coeff_sum_le index_scale hecke_transform => by
    obtain ⟨hlo_149, exi_122, auxiliary_height_bound, blm_100, def_100⟩ := C.exists_complementary_rational_matrices (ρ := w ^ (n + 24)) period_growth (fiber_operator_ne_zero ((norm_pos_of_ne_zero_1 wei_121).trans_eq h_arg_14235.symm)) (h_arg_14235.trans_lt hw)
      hz hx ha hb (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) ((congrArg o153732 e).trans_le (by
        rw [operator_neg, period_growth.sum_compl_coordinates_mul_nonneg_1, h_arg_14235, ← bounded_weighted_family_estimate.sum_compl_coordinates_mul_nonneg_1, ← pow_succ']
        exact (congrArg o153732 (by ring)).trans_le (prime_linear_presentation_add (prime_linear_presentation_add (prime_linear_presentation_add (mono i 26 _ W₁ index_scale a1) (mono i 26 _ W₂ variable_degree_and_coeff_sum_le a1))
          (mono j 34 _ W₃ hecke_transform a2)) (mono 0 36 _ 1 (z0 h_arg_13741) a3))))
    rw [operator_neg, mul_assoc, cp.bounded_doubled_coordinates valuation_eq_uniformizer_pow_2, cartier_operator_of_perfect_field.bounded_doubled_coordinates quadratic_forms_eq_sum_embeddings, add_comm n, pow_add] at def_100
    replace def_100 := (bounded_weighted_family_estimate.pow 24).valuation_subring_le_of_center_le (pow_ne_zero _ wei_121) def_100
    rw [operator_neg, cartier_operator_of_perfect_field.bounded_doubled_coordinates quadratic_forms_eq_sum_embeddings, show n + 24 = 14 + (n + 10) by ring, pow_add] at auxiliary_height_bound
    rw [cp.bounded_doubled_coordinates valuation_eq_uniformizer_pow_2, show n + 24 = 14 + (n + 10) by ring, pow_add] at blm_100
    have c1 : o153732 Y ≤ o153732 (w ^ (n + 8)) := (((cp.pow 2).bounded_doubled_coordinates (by rw [sum_compl_coordinates_pow_nonneg_1, valuation_eq_uniformizer_pow_2, one_pow]) Y).symm.trans
      (congrArg o153732 (by ring))).trans_le (prime_linear_presentation_add (mono _ 0 _ 1 ((bounded_weighted_family_estimate.pow 14).valuation_subring_le_of_center_le (pow_ne_zero _ wei_121) auxiliary_height_bound) (by omega))
        (mono n 8 _ k def_100 (by omega)))
    have curve_point_vanishing_of_fiber_hypotheses : o153732 X ≤ o153732 (w ^ (n + 8)) := (((cartier_operator_of_perfect_field.pow 2).bounded_doubled_coordinates (by rw [sum_compl_coordinates_pow_nonneg_1, quadratic_forms_eq_sum_embeddings, one_pow]) X).symm.trans
      (congrArg o153732 (by ring))).trans_le (sub_le_of_le (mono _ 0 _ 1 ((bounded_weighted_family_estimate.pow 14).valuation_subring_le_of_center_le (pow_ne_zero _ wei_121) blm_100) (by omega))
        (mono n 8 _ l def_100 (by omega)))
    rw [operator_neg] at hlo_149
    exact ⟨curve_point_vanishing_of_fiber_hypotheses, c1, def_100,
      (congrArg o153732 (by ring)).trans_le (sub_le_of_le (mono _ 0 _ 1 hlo_149 (by omega)) (mono _ 8 _ (k ^ 2) c1 (by omega))),
      (congrArg o153732 (by ring)).trans_le (sub_le_of_le (mono _ 0 _ 1 exi_122 (by omega)) (mono _ 8 _ (l ^ 2) curve_point_vanishing_of_fiber_hypotheses (by omega)))⟩
  obtain ⟨a1, a2, a3, -⟩ := step 0 0 1 (by omega) (by omega) (by omega) (z0 _) (z0 _) (z0 _)
  obtain ⟨a1, a2, a3, -⟩ := step _ _ 10 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨a1, -, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := step _ _ 11 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨map_zeta_ratio_inv_action, c1, e1, -, evr_100⟩ := C.zeta h2 arithmetic_analytic_parametrization_base_change le_one_sub_inv_mul
  obtain ⟨determinant_product_equations_of_fintype, curve_point_vanishing_of_fiber_hypotheses, e2, blm_100, def_100⟩ := C.zeta h2 cl iterate_two_pow_le_ack
  obtain ⟨ε, h_le_8372, spe_100, par_102⟩ := C.exists_close_square_root (u := (p * determinant_product_equations_of_fintype ^ 7) ^ 2) (r := w ^ 11) (by cn) PeriodGrowthBounds.tendsto_of_flat_valuation_transfer operator_one
    (((congrArg o153732 (by linear_combination (determinant_product_equations_of_fintype ^ 8 - 1) * (determinant_product_equations_of_fintype ^ 16 + 1) * e2 - determinant_product_equations_of_fintype ^ 28 * hX)).trans_le
      ((mul_measure_le_right (determinant_product_equations_of_fintype ^ 28) _).trans (prime_linear_presentation_add a1 blm_100))).trans_eq (congrArg o153732 (by linear_combination w ^ 11 * h2)))
  have auxiliary_height_bound : o153732 ((q * map_zeta_ratio_inv_action ^ 7) ^ 2 - ε) ≤ o153732 (w ^ 11) := (congrArg o153732 (by
      linear_combination p ^ 2 * determinant_product_equations_of_fintype ^ 14 * (map_zeta_ratio_inv_action ^ 8 - 1) * e1 - q ^ 2 * map_zeta_ratio_inv_action ^ 14 * (determinant_product_equations_of_fintype ^ 8 - 1) * e2 +
        (map_zeta_ratio_inv_action * determinant_product_equations_of_fintype) ^ 14 * hD)).trans_le (sub_le_of_le par_102 ((mul_measure_le_right ((map_zeta_ratio_inv_action * determinant_product_equations_of_fintype) ^ 14) _).trans
      (prime_linear_presentation_add (sub_le_of_le a3 ((mul_le_left_1 _ (p ^ 2)).trans evr_100)) ((mul_le_left_1 _ (q ^ 2)).trans def_100))))
  obtain ⟨η, commute_of_commute_minpoly, rfl⟩ := h_le_8372.coordinate_derivative_of_simple_root two_pos
  have h_loc_24927 : o153732 η = 1 := period_isogeny_data_of_smooth_frame four_ne_zero (by linear_combination spe_100)
  have lt : ∀ i j, i < j → o153732 (w ^ j) < o153732 (w ^ i) := fun i j h => by
    rw [sum_compl_coordinates_pow_nonneg_1, sum_compl_coordinates_pow_nonneg_1]; exact pow_lt_pow_right_of_lt_one₀ (norm_pos_of_ne_zero_1 wei_121) hw h
  have fin : ∀ {P : complex_function_subalgebra K t}, o153732 (P ^ 2 - η ^ 2) ≤ o153732 (w ^ 11) → o153732 (w ^ 2 * η * (w ^ 2 * (-P - η))) < o153732 (2 : complex_function_subalgebra K t) := by
    intro P h
    have e : (-P - η) ^ 2 = P ^ 2 - η ^ 2 - w ^ 8 * (η * (-P - η)) := by linear_combination η * (-P - η) * h2
    have f1 : o153732 (-P - η) < 1 := (positive_and_sq_eq_scaled_det (g := w ^ 0) ((congrArg o153732 e).trans_lt ((sub_lt_of_lt (h.trans_lt (lt 0 11 (by omega)))
      ((mul_le_left_1 _ _).trans_lt (lt 0 8 (by omega)))).trans_eq (congrArg o153732 (by ring))))).trans_le (exists_compatible_coordinate_lift _)
    have f2 : o153732 (-P - η) < o153732 (w ^ 4) := positive_and_sq_eq_scaled_det ((congrArg o153732 e).trans_lt ((sub_lt_of_lt (h.trans_lt (lt 8 11 (by omega)))
      ((bounded_weighted_family_estimate.pow 8).weight_lt_of_boundary_bound (pow_ne_zero _ wei_121) ((mul_measure_le_right _ _).trans_lt f1))).trans_eq (congrArg o153732 (by ring))))
    exact ((congrArg o153732 (by ring)).trans_le (mul_measure_le_right η _)).trans_lt (((bounded_weighted_family_estimate.pow 4).up (pow_ne_zero _ wei_121) f2).trans_eq
      (congrArg o153732 (by linear_combination h2)))
  have h_le_14 : o153732 (w ^ 10) = o153732 (2 * (w ^ 2 * η)) := (commute_of_commute_minpoly.bounded_doubled_coordinates h_loc_24927 _).symm.trans
    (congrArg o153732 (by linear_combination w ^ 2 * η * h2))
  refine ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, w ^ 2 * η, w ^ 2 * (-(p * determinant_product_equations_of_fintype ^ 7) - η), w ^ 2 * (-(q * map_zeta_ratio_inv_action ^ 7) - η), c1, curve_point_vanishing_of_fiber_hypotheses,
    by cn, by cn, by cn, e1, e2, by linear_combination w ^ 8 * spe_100 + h2,
    fin par_102, fin auxiliary_height_bound, ?_, ?_⟩
  · exact ((congrArg o153732 (by linear_combination h1 + w ^ 2 * p * C.z * e2)).trans_lt (sub_lt_of_lt
      ((mul_le_left_1 _ r).trans_lt (lt 10 14 (by omega))) (((mul_le_left_1 _ (T ^ 2)).trans evr_100).trans_lt (lt 10 11 (by omega))))).trans_eq h_le_14
  · exact ((congrArg o153732 (by linear_combination h3 + w ^ 2 * q * C.x * T * e1)).trans_lt (sub_lt_of_lt
      ((mul_le_left_1 _ s).trans_lt (lt 10 14 (by omega))) (def_100.trans_lt (lt 10 11 (by omega))))).trans_eq h_le_14

end w_arith.ValueGroupArithmetic
