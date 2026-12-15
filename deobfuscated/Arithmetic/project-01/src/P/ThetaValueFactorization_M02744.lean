import P.PrescribedLocalFactors_M03790
import P.IntegralFrameRootEstimate_M66835
import P.HasDerivAtAffineLine_M71594

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem quadratic_poly_analytic_weight (t : Option (upper_triangular_indices g)) : analytic_weight_condition_2 (matrix_quadratic_poly t) := by
  cases t with
  | none => exact analytic_weight_option (none : Option (Fin g))
  | some p =>
    intro x
    have h := valuation_quadratic_form (D := single p.1.1 p.1.2 (1 : ℂ)) (fun i j => by
      rw [single_apply]
      split_ifs <;> simp) x
    simpa [matrix_quadratic_poly, single_mulVec, complex_of_rooted_direction_system, dotProduct, Function.update_apply] using h

theorem weighted_term_bound (a : V (Fin g)) (t : Option (upper_triangular_indices g)) : period_matrix_entry_1 Ω a t =
    ∑' l, (t.elim 1 fun p => exists_uniform_model_threshold a l p.1.1 * exists_uniform_model_threshold a l p.1.2) * term Ω a l := by
  rw [period_matrix_entry_1, plane_curve_coordinates_eq_tsum]
  refine tsum_congr fun l => ?_
  cases t <;> simp [matrix_quadratic_poly, exists_uniform_model_threshold]

theorem period_entry_none (h : Ω.IsSymm) (a : V (Fin g)) : period_matrix_entry_1 Ω a none = EvenAutomorphicFunctionConditions Ω a := by
  rw [weighted_term_bound, ← glued_value_none h, residue_coordinate_eq]
  rfl

theorem period_entry_translate (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (t : Option (upper_triangular_indices g)) :
    period_matrix_entry_1 Ω (a + exists_kernel_vector_or_bounded_multiplier l) t = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (exists_kernel_vector_or_bounded_multiplier l)) * period_matrix_entry_1 Ω a t := by
  rw [weighted_term_bound, weighted_term_bound, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    (t.elim 1 fun p => exists_uniform_model_threshold a n p.1.1 * exists_uniform_model_threshold a n p.1.2) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : exists_uniform_model_threshold (a + exists_kernel_vector_or_bounded_multiplier l) n = exists_uniform_model_threshold a (n + l.1) := by
    funext i; simp [exists_uniform_model_threshold, exists_kernel_vector_or_bounded_multiplier]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + exists_kernel_vector_or_bounded_multiplier l).1 i) ⬝ᵥ complex_of_rooted_direction_system (a + exists_kernel_vector_or_bounded_multiplier l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (exists_kernel_vector_or_bounded_multiplier l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ complex_of_rooted_direction_system a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, complex_of_rooted_direction_system, exists_kernel_vector_or_bounded_multiplier, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← ex_add, ← add_assoc, ex_add _ (2 * _),
    ex_even_int, mul_one, add_left_comm]

theorem norm_period_matrix_entry_le {R : ℕ} (hR : R ≠ 0) (h : matrix_tolerance_condition (1 / R) Ω) (a : V (Fin g))
    (t : Option (upper_triangular_indices g)) : ‖period_matrix_entry_1 Ω a t‖ ≤ 12 ^ (R * g) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have k : UniformSectionFrameBounds R Ω := fun x => by
    have h1 := h x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hR'] at h1
    simpa [dotProduct, sq, period_quadratic_value] using h1
  have h2 := k.norm_theta_summand_le (quadratic_poly_analytic_weight t) a (m := 0) fun l =>
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans (h _)
  simpa [period_matrix_entry_1] using h2

theorem relation_factor_pow_eq_one (b : FiniteRelationWitnesses (Fin g) M) : complex_relation_coefficient b ^ (2 * M ^ 2) = 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [complex_relation_coefficient, ex, ← exp_nat_mul, ← ex_even_int (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)), ex]
  congr 1
  simp only [dotProduct, complex_of_rooted_direction_system, field_range_le_of_ratios_generate]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

private theorem theta_value_eq_coeff_mul (b : FiniteRelationWitnesses (Fin g) M) :
    theta_value_at_level M Ω b = complex_relation_coefficient b * exists_glued_residue_data Ω (field_range_le_of_ratios_generate b) none := by
  rw [residue_coordinate_eq, theta_value_at_level, the_102, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l := by
    funext j; simp [exists_uniform_model_threshold, field_range_le_of_ratios_generate]
  simp only [e]
  rw [Option.elim_none, one_mul, complex_relation_coefficient, term, ← ex_add, ex, mul_add, mul_add, add_left_comm, ← mul_add,
    mul_assoc 2, mul_right_comm 2, mul_comm _ (Real.pi * I : ℂ)]
  congr 3
  simp only [dotProduct, exists_uniform_model_threshold, complex_of_rooted_direction_system, field_range_le_of_ratios_generate, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; simp; ring

theorem theta_value_factorization (h : Ω.IsSymm) (b : FiniteRelationWitnesses (Fin g) M) :
    theta_value_at_level M Ω b = complex_relation_coefficient b * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) := by
  rw [theta_value_eq_coeff_mul, glued_value_none h]

private theorem triangular_matrix_differential_identity (h : Adj_101 Ω) (b : FiniteRelationWitnesses (Fin g) M) (p : upper_triangular_indices g) :
    period_upper_entry M Ω b p = complex_relation_coefficient b * period_matrix_entry_1 Ω (field_range_le_of_ratios_generate b) (some p) := by
  have e : ∀ x : Fin g → ℂ, x ⬝ᵥ upper_triangular_basis_matrix p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := fun x => by
    simp [upper_triangular_basis_matrix, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := ((has_deriv_at_theta_series h.2 (upper_triangular_basis_matrix p) (field_range_le_of_ratios_generate b)).const_mul (complex_relation_coefficient b)).deriv
  simp only [e, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [period_upper_entry, theta_value_eq_coeff_mul, h1, weighted_term_bound, Option.elim_some]
  field_simp

theorem siegel_divergence_bound (h : Adj_101 Ω) (f : Frame g M) :
    derivation_divergence M Ω f = (∏ i, complex_relation_coefficient (f i)) * period_coordinate_expression Ω fun i => field_range_le_of_ratios_generate (f i) := by
  rw [derivation_divergence, period_coordinate_expression, ← det_mul_column]
  congr 1
  ext s t
  cases t with
  | none => simp [theta_value_factorization h.1, period_entry_none h.1]
  | some p => simp [triangular_matrix_differential_identity h]

end NumberFieldEmbeddings_1
