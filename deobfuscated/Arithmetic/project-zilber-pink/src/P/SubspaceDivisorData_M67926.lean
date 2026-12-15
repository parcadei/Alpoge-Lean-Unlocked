import P.NotCountableImageBall_M88619

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.MatrixAction
open Matrix L
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition pairing_condition_of_abs_det_le)
open W (aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
variable {D : IsHypersurfacePresentation} {M N : ℕ}
def SubspaceDivisorData (D : IsHypersurfacePresentation) : Subgroup (∀ l : IntegralFieldRealization, rational_transform_condition_1 D.n l) where
  carrier := {a | ∀ M, 0 < M → ∃ q ∈ Q D, ∀ l : IntegralFieldRealization, (a l)⁻¹ * admissible_polynomial_family_estimate l q ∈ CompactChartedSpace D M l}
  one_mem' _ _ := ⟨1, one_mem _, fun l => by simp⟩
  mul_mem' {a b} p q M m := by
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := q M m
    obtain ⟨N, n⟩ := exists_level_of_growth_subalgebra y
    obtain ⟨x, x1, deformed_anticommutator⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x * y, mul_mem x1 mixed_anticommutator_eq_scaled_delta, fun l => ?_⟩
    convert mul_mem (y2 l) (conjugate_mem_compact_chart n.1 (padic_image_mem_group mixed_anticommutator_eq_scaled_delta l) ((ideal_point_iff_norm_bounds n.1).2 n l) (deformed_anticommutator l)) using 1
    rw [map_mul, Pi.mul_apply]; group
  inv_mem' {a} p M m := by
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := p 1 one_pos
    obtain ⟨N, n⟩ := exists_level_of_growth_subalgebra y
    obtain ⟨x, x1, deformed_anticommutator⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x⁻¹, inv_mem x1, fun l => ?_⟩
    convert conjugate_mem_compact_chart n.1 (mul_mem (bounded_family_mem_group (y2 l)) (inv_mem (padic_image_mem_group mixed_anticommutator_eq_scaled_delta l))) (one_mul (‖(N : ℚ_[l])‖⁻¹) ▸ normalized_inverse_data_mul_2 (normalized_inverse_of_mem (y2 l))
      (arithmetic_action_invariant ((ideal_point_iff_norm_bounds n.1).2 n l)) one_pos.le (by positivity)) (inv_mem (deformed_anticommutator l)) using 1
    rw [map_inv, Pi.inv_apply]; group
theorem arithmetic_matrix_subgroup_le_group (quadratic_form_le_of_weight_bound : polynomial_methods_intermediate_field_condition) (l : ℕ) [Fact l.Prime] : arithmetic_matrix_subgroup D.L ℚ_[l] ≤ G D.L ℚ_[l] := by
  obtain ⟨C, h⟩ := quadratic_form_le_of_weight_bound (D.n + 2)
  exact (h _ D.L _ (exists_homogeneous_polynomial_over_algebra l) _ ⟨le_rfl, (inv_mul_cancel₀ ((exists_homogeneous_polynomial_over_algebra l).ν.ne_zero (mul_ne_zero
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (killing_det_ne_zero D.mem)))).ge⟩).1
theorem arithmetic_subgroup_le_divisor_comap (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (quadratic_form_le_of_weight_bound : polynomial_methods_intermediate_field_condition) (s : valuative_differential_condition D) (l : IntegralFieldRealization) : arithmetic_matrix_subgroup D.L ℚ_[l] ≤ (SubspaceDivisorData D).comap (MonoidHom.mulSingle _ l) := by
  refine (Subgroup.closure_le _).2 fun g ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ M m => ?_
  obtain ⟨p, projection_eq_of_bracket_eq_zero, hp⟩ := Nat.exists_infinite_primes (l.1 + 3)
  haveI := Fact.mk hp
  have c : p.Coprime l := (Nat.coprime_primes hp l.2).2 (by omega)
  obtain ⟨e, M', d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.ne' l l.2.ne_one
  obtain ⟨B, constantZero_1, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => g⁻¹.1 x.1 x.2).isBounded.exists_pos_norm_le
  have o := coordinate_bound_pos_and_attained (p := l) (mul_pos m l.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2⟩, a3⟩, le_one_sub_inv_mul⟩ := analytic_polynomial_of_matrix_bounds D l (p * M') y (not_countable_image_ball s) (mul_pos hp.pos (Nat.pos_of_mul_pos_left m))
    (c.mul_left (l.2.coprime_iff_not_dvd.2 d).symm) mixed_anticommutator_eq_scaled_delta _ (div_pos o constantZero_1)
  obtain ⟨q, bracket_quadratic_form_le, rfl⟩ := exists_rational_lift_of_congruence p (by omega) a1 c (dvd_mul_right _ _) a3
  refine ⟨q, bracket_quadratic_form_le, fun l' => ?_⟩
  rw [MonoidHom.mulSingle_apply]
  obtain rfl | o' := eq_or_ne l' l
  · rw [Pi.mulSingle_eq_same]
    have t := SeparatingLevelCoordinates.mul (v := exists_homogeneous_polynomial_over_algebra l') (A := g⁻¹.1) (B := (admissible_polynomial_family_estimate l' q).1 - g.1) (fun i j => hB _ ⟨(i, j), rfl⟩)
      (fun i j => (y2 ▸ le_one_sub_inv_mul i j :).le) constantZero_1.le (div_pos o constantZero_1).le
    rw [mul_div_cancel₀ _ constantZero_1.ne', mul_sub, g.inv_mul] at t
    exact mem_bounded_family_of_inverse_bound (norm_nonneg _) (factorial_exp_bound_le_log_sum _) (mul_mem (inv_mem (arithmetic_matrix_subgroup_le_group quadratic_form_le_of_weight_bound _ (Subgroup.subset_closure ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩))) (padic_image_mem_group bracket_quadratic_form_le _))
      (separating_level_coordinates_mono_1 t (padic_norm_le_of_dvd_1 (dvd_mul_right _ _))) (separating_coordinates_of_mul t o.le ((padic_norm_le_of_dvd_1 (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one)
        (g⁻¹ * admissible_polynomial_family_estimate l' q).mul_inv separating_identity)
  · have c' := (Nat.coprime_primes l'.2 l.2).2 fun e => o' (Subtype.ext e)
    have u := Padic.norm_natCast_eq_one_iff.2 c'
    rw [Pi.mulSingle_eq_of_ne o', inv_one, one_mul]
    exact mem_bounded_family_of_inverse_bound (norm_nonneg _) (factorial_exp_bound_le_log_sum _) (padic_image_mem_group bracket_quadratic_form_le _) (separating_level_coordinates_mono_1 (padic_deviation_bound a3 c') ((padic_norm_le_of_dvd_1 (dvd_mul_left _ _)).trans (by simp [u])))
      (separating_level_coordinates_mono_1 ((ideal_point_iff_norm_bounds a2.1).2 a2 l').2 (by simp [u]))
theorem level_presentation_criterion (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (quadratic_form_le_of_weight_bound : polynomial_methods_intermediate_field_condition) : polynomial_coefficient_condition_5 := fun D s T g M m a b => by
  refine (?_ : g ∈ SubspaceDivisorData D) M m
  induction T using Finset.induction_on generalizing g with
  | empty => exact (funext fun l => b l (by simp) : g = 1) ▸ one_mem _
  | insert l T n ih =>
    convert mul_mem (Subgroup.mem_comap.1 (arithmetic_subgroup_le_divisor_comap analytic_polynomial_of_matrix_bounds quadratic_form_le_of_weight_bound s l (a l (by simp)))) (ih (Function.update g l 1)
      (fun l' c => by rw [Function.update_of_ne (by rintro rfl; exact n c)]; exact a l' (by simp [c]))
      fun l' c => by by_cases e : l' = l <;> [(subst e; simp); (rw [Function.update_of_ne e]; exact b l' (by simp [c, e]))]) using 1
    funext l'
    rw [Pi.mul_apply, MonoidHom.mulSingle_apply]
    obtain rfl | e := eq_or_ne l' l <;> simp [*]
end finite_scale_index.finitary_prime_condition.MatrixAction
