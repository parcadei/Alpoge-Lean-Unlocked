import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace related_matrix_images

theorem coordinate_derivative_of_simple_root {k M : Type} [Field k] [IsAlgClosed k] [Field M] (ψ : k →+* M) {n : ℕ} (hn : 0 < n)
    (s : k) (x c : M) (h : x ^ n = ψ s * c ^ n) : ∃ ζ : k, ζ ^ n = s ∧ x = ψ ζ * c := by
  by_cases hc : c = 0
  · obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq s hn
    refine ⟨ζ, hζ, ?_⟩
    subst hc
    rw [zero_pow hn.ne', mul_zero] at h
    rw [mul_zero]
    exact (pow_eq_zero_iff hn.ne').mp h
  · have hp : (Polynomial.X ^ n - Polynomial.C s : Polynomial k) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hn s
    have uniform_point_valuation_bound : c ^ n ≠ 0 := pow_ne_zero _ hc
    have hr : ((Polynomial.X ^ n - Polynomial.C s).map ψ).IsRoot (x / c) := by
      simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, div_pow, h]
      field_simp
      ring
    obtain ⟨ζ, hζ⟩ := RingHom.mem_range.mp ((IsAlgClosed.splits _).mem_range_of_isRoot hp hr)
    refine ⟨ζ, ?_, ?_⟩
    · apply ψ.injective
      rw [map_pow, hζ, div_pow, h]
      field_simp
    · rw [hζ]
      field_simp

theorem exists_hermitian_quadratic_potential {k L : Type} [Field k] [Field L] [Algebra k L] (y : Fin 4 → L) (z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : map_zeta_ratio_inv_action ^ 8 = 1) (h2 : determinant_product_equations_of_fintype ^ 8 = -1) (h3 : unit_equation_ratio_height_le ^ 8 = -1)
    (e1 : (algebraMap k L z0 * y 0) ^ 2 + (algebraMap k L map_zeta_ratio_inv_action * y 1) ^ 2 =
      algebraMap k L α * (algebraMap k L determinant_product_equations_of_fintype * y 2) * (algebraMap k L unit_equation_ratio_height_le * y 3))
    (e2 : (algebraMap k L determinant_product_equations_of_fintype * y 2) ^ 2 + (algebraMap k L unit_equation_ratio_height_le * y 3) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * y 0) * (algebraMap k L map_zeta_ratio_inv_action * y 1)) :
    ∃ δ β γ : k, δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ four_term_equation δ β γ y := by
  refine ⟨α ^ 2 * determinant_product_equations_of_fintype ^ 4 * z0 ^ 4, α * determinant_product_equations_of_fintype * unit_equation_ratio_height_le * z0 ^ 6, -(α * z0 * map_zeta_ratio_inv_action * determinant_product_equations_of_fintype ^ 6),
    ?_, ?_, ?_, ?_⟩
  · rw [show (α ^ 2 * determinant_product_equations_of_fintype ^ 4 * z0 ^ 4) ^ 2 = α ^ 4 * determinant_product_equations_of_fintype ^ 8 * z0 ^ 8 by ring, hα, h2, h0]
    norm_num
  · rw [show (α * determinant_product_equations_of_fintype * unit_equation_ratio_height_le * z0 ^ 6) ^ 8 = (α ^ 4) ^ 2 * determinant_product_equations_of_fintype ^ 8 * unit_equation_ratio_height_le ^ 8 * (z0 ^ 8) ^ 6 by ring,
      hα, h2, h3, h0]
    norm_num
  · rw [show (-(α * z0 * map_zeta_ratio_inv_action * determinant_product_equations_of_fintype ^ 6)) ^ 8 = (α ^ 4) ^ 2 * z0 ^ 8 * map_zeta_ratio_inv_action ^ 8 * (determinant_product_equations_of_fintype ^ 8) ^ 6 by ring,
      hα, h0, h1, h2]
    norm_num
  · have H0 : (algebraMap k L z0) ^ 8 = 1 := by rw [← map_pow, h0, map_one]
    have H2 : (algebraMap k L determinant_product_equations_of_fintype) ^ 8 = -1 := by rw [← map_pow, h2, map_neg, map_one]
    simp only [four_term_equation, Algebra.smul_def, map_mul, map_pow, map_neg]
    set a := algebraMap k L α
    set wei_121 := algebraMap k L z0
    set tez_100 := algebraMap k L map_zeta_ratio_inv_action
    set twm_100 := algebraMap k L determinant_product_equations_of_fintype
    set analytic_tensor_entry := algebraMap k L unit_equation_ratio_height_le
    constructor
    · linear_combination (a ^ 2 * twm_100 ^ 4 * wei_121 ^ 4) * wei_121 ^ 6 * e1
        + (-(a ^ 2 * twm_100 ^ 4 * wei_121 ^ 4 * y 0 ^ 2) - a ^ 2 * wei_121 ^ 2 * tez_100 ^ 2 * twm_100 ^ 4 * y 1 ^ 2) * H0
        + (-(a ^ 2 * wei_121 ^ 2 * tez_100 ^ 2 * twm_100 ^ 4 * y 1 ^ 2)) * H2
    · linear_combination (-(a ^ 2 * twm_100 ^ 4 * wei_121 ^ 4) * twm_100 ^ 6) * e2
        + (a ^ 2 * twm_100 ^ 2 * analytic_tensor_entry ^ 2 * wei_121 ^ 4 * y 3 ^ 2) * H0
        + (a ^ 2 * twm_100 ^ 4 * wei_121 ^ 4 * y 2 ^ 2 + a ^ 2 * twm_100 ^ 2 * analytic_tensor_entry ^ 2 * wei_121 ^ 4 * y 3 ^ 2) * H2

end related_matrix_images

namespace related_matrix_images

theorem exists_quartic_duplication_matrix {k L : Type} [Field k] [Field L] [Algebra k L] (a : Fin 4 → L) (p1 p2 projection_eq_of_bracket_eq_zero : Fin 4)
    (n1 : p1 ≠ 0) (power_growth_estimate_of_le_pow : p2 ≠ 0) (polynomial_bound_by_sixth_power : projection_eq_of_bracket_eq_zero ≠ 0) (h_loc_20936 : p1 ≠ p2) (h_ne_zero_1115 : p1 ≠ projection_eq_of_bracket_eq_zero) (h_ne_zero_1183 : p2 ≠ projection_eq_of_bracket_eq_zero)
    (z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : map_zeta_ratio_inv_action ^ 8 = 1) (h2 : determinant_product_equations_of_fintype ^ 8 = -1) (h3 : unit_equation_ratio_height_le ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a 0) ^ 2 + (algebraMap k L map_zeta_ratio_inv_action * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L determinant_product_equations_of_fintype * a p2) * (algebraMap k L unit_equation_ratio_height_le * a projection_eq_of_bracket_eq_zero))
    (e2 : (algebraMap k L determinant_product_equations_of_fintype * a p2) ^ 2 + (algebraMap k L unit_equation_ratio_height_le * a projection_eq_of_bracket_eq_zero) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a 0) * (algebraMap k L map_zeta_ratio_inv_action * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      four_term_equation δ β γ (a ∘ conjugate_dual_list_criterion j) := by
  have c1 : p1 = 1 ∨ p1 = 2 ∨ p1 = 3 := by omega
  have c2 : p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
  have curve_point_vanishing_of_fiber_hypotheses : projection_eq_of_bracket_eq_zero = 1 ∨ projection_eq_of_bracket_eq_zero = 2 ∨ projection_eq_of_bracket_eq_zero = 3 := by omega
  rcases c1 with rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl <;>
    rcases curve_point_vanishing_of_fiber_hypotheses with rfl | rfl | rfl
  all_goals first
    | (exfalso; revert n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power h_loc_20936 h_ne_zero_1115 h_ne_zero_1183; decide)
    | (refine ⟨0, exists_hermitian_quadratic_potential _ z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [conjugate_dual_list_criterion, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨0, exists_hermitian_quadratic_potential _ z0 map_zeta_ratio_inv_action unit_equation_ratio_height_le determinant_product_equations_of_fintype α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [conjugate_dual_list_criterion, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, exists_hermitian_quadratic_potential _ z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [conjugate_dual_list_criterion, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, exists_hermitian_quadratic_potential _ z0 map_zeta_ratio_inv_action unit_equation_ratio_height_le determinant_product_equations_of_fintype α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [conjugate_dual_list_criterion, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, exists_hermitian_quadratic_potential _ z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [conjugate_dual_list_criterion, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, exists_hermitian_quadratic_potential _ z0 map_zeta_ratio_inv_action unit_equation_ratio_height_le determinant_product_equations_of_fintype α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [conjugate_dual_list_criterion, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)

theorem sym {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L)
    (p0 p1 p2 projection_eq_of_bracket_eq_zero : Fin 4) (h_ne_zero_399 : p0 ≠ p1) (h_arg_7188 : p0 ≠ p2) (h_ne_zero_673 : p0 ≠ projection_eq_of_bracket_eq_zero) (h_loc_20936 : p1 ≠ p2)
    (h_ne_zero_1115 : p1 ≠ projection_eq_of_bracket_eq_zero) (h_ne_zero_1183 : p2 ≠ projection_eq_of_bracket_eq_zero) (z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : map_zeta_ratio_inv_action ^ 8 = 1) (h2 : determinant_product_equations_of_fintype ^ 8 = -1) (h3 : unit_equation_ratio_height_le ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a p0) ^ 2 + (algebraMap k L map_zeta_ratio_inv_action * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L determinant_product_equations_of_fintype * a p2) * (algebraMap k L unit_equation_ratio_height_le * a projection_eq_of_bracket_eq_zero))
    (e2 : (algebraMap k L determinant_product_equations_of_fintype * a p2) ^ 2 + (algebraMap k L unit_equation_ratio_height_le * a projection_eq_of_bracket_eq_zero) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a p0) * (algebraMap k L map_zeta_ratio_inv_action * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      four_term_equation δ β γ (a ∘ conjugate_dual_list_criterion j) := by
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by norm_num : 0 < 8)
  have hz : p0 = 0 ∨ p1 = 0 ∨ p2 = 0 ∨ projection_eq_of_bracket_eq_zero = 0 := by omega
  have symmetric_shear_conjugation : (ω * z0) ^ 8 = -1 := by rw [mul_pow, hω, h0]; ring
  have g1 : (ω * map_zeta_ratio_inv_action) ^ 8 = -1 := by rw [mul_pow, hω, h1]; ring
  have g2 : (ω * determinant_product_equations_of_fintype) ^ 8 = 1 := by rw [mul_pow, hω, h2]; ring
  have lift_compatibility_of_intertwining : (ω * unit_equation_ratio_height_le) ^ 8 = 1 := by rw [mul_pow, hω, h3]; ring
  rcases hz with rfl | rfl | rfl | rfl
  · exact exists_quartic_duplication_matrix a p1 p2 projection_eq_of_bracket_eq_zero h_ne_zero_399.symm h_arg_7188.symm h_ne_zero_673.symm h_loc_20936 h_ne_zero_1115 h_ne_zero_1183 z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le α hα h0 h1 h2 h3
      e1 e2
  · exact exists_quartic_duplication_matrix a p0 p2 projection_eq_of_bracket_eq_zero h_ne_zero_399 h_loc_20936.symm h_ne_zero_1115.symm h_arg_7188 h_ne_zero_673 h_ne_zero_1183 map_zeta_ratio_inv_action z0 determinant_product_equations_of_fintype unit_equation_ratio_height_le α hα h1 h0 h2 h3
      (by linear_combination e1) (by linear_combination e2)
  · exact exists_quartic_duplication_matrix a projection_eq_of_bracket_eq_zero p0 p1 h_ne_zero_1183.symm h_arg_7188 h_loc_20936 h_ne_zero_673.symm h_ne_zero_1115.symm h_ne_zero_399 (ω * determinant_product_equations_of_fintype) (ω * unit_equation_ratio_height_le) (ω * z0)
      (ω * map_zeta_ratio_inv_action) α hα g2 lift_compatibility_of_intertwining symmetric_shear_conjugation g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)
  · exact exists_quartic_duplication_matrix a p2 p0 p1 h_ne_zero_1183 h_ne_zero_673 h_ne_zero_1115 h_arg_7188.symm h_loc_20936.symm h_ne_zero_399 (ω * unit_equation_ratio_height_le) (ω * determinant_product_equations_of_fintype) (ω * z0)
      (ω * map_zeta_ratio_inv_action) α hα lift_compatibility_of_intertwining g2 symmetric_shear_conjugation g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)

end related_matrix_images

theorem related_matrix_images : RelatedMatrixImages := by
  intro k L _ _ _ _ _ a h
  obtain ⟨σ, α', A, B, C, E, hα, hA, hB, hC, hE, e1, e2⟩ := h
  beta_reduce at hA hB hC hE
  let ψ : k →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp (algebraMap k L)
  have hψ : ∀ s : k, ψ s = algebraMap L (AlgebraicClosure L) (algebraMap k L s) := fun _ => rfl
  obtain ⟨α, hα', rfl⟩ := related_matrix_images.coordinate_derivative_of_simple_root ψ (n := 4) (by norm_num) 2 α' 1 (by
    rw [hα, map_ofNat]; ring)
  obtain ⟨z0, h0, rfl⟩ := related_matrix_images.coordinate_derivative_of_simple_root ψ (n := 8) (by norm_num) 1 A
    (algebraMap L (AlgebraicClosure L) (a (σ 0))) (by rw [hA, map_one ψ, one_mul, map_pow])
  obtain ⟨map_zeta_ratio_inv_action, h1, rfl⟩ := related_matrix_images.coordinate_derivative_of_simple_root ψ (n := 8) (by norm_num) 1 B
    (algebraMap L (AlgebraicClosure L) (a (σ 1))) (by rw [hB, map_one ψ, one_mul, map_pow])
  obtain ⟨determinant_product_equations_of_fintype, h2, rfl⟩ := related_matrix_images.coordinate_derivative_of_simple_root ψ (n := 8) (by norm_num) (-1) C
    (algebraMap L (AlgebraicClosure L) (a (σ 2))) (by rw [hC, map_neg ψ, map_one ψ, map_pow]; ring)
  obtain ⟨unit_equation_ratio_height_le, h3, rfl⟩ := related_matrix_images.coordinate_derivative_of_simple_root ψ (n := 8) (by norm_num) (-1) E
    (algebraMap L (AlgebraicClosure L) (a (σ 3))) (by rw [hE, map_neg ψ, map_one ψ, map_pow]; ring)
  apply related_matrix_images.sym a (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le α hα' h0 h1 h2 h3
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e1 ⊢
    linear_combination e1
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e2 ⊢
    linear_combination e2

end w_arith.PlaneOctic_1
