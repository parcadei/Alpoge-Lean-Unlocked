import P.NumberFieldCoordinateConditions_M62711
import P.ExistsHermitianQuadraticPotential_M33083
set_option autoImplicit false

open Matrix CanonicalHeights_1.P.projective_image_data in
theorem CanonicalHeights_1.P.group_bound_of_absolute_bound (differential_span_of_derivation_stability : CanonicalHeights_1.absolute_value_bound_statement) : CanonicalHeights_1.dot_product_vanishing_on_add_subgroup_closure := by
  intro ι κ T _ _ _ x y L L' e e' p S complex_of_rooted_direction_system exists_residue_unit_generator h
  obtain ⟨U, fd, rk, hU⟩ := box (K := Q) (fun i a => x a i) (fun j a => y a j) (2 * e) (2 * e')
  refine differential_span_of_derivation_stability T U {a | p ⬝ᵥ exists_ring_model_of_product_independence (compare_compatible_matrix_images e (x a)) (compare_compatible_matrix_images e' (y a)) = 0} S _ fd rk (fun b => ?_) h
  refine ⟨Set.range fun q : ι × κ => fun a => ∑ w, p w * ((∏ s, exists_computable_theta_level L (x a) (x b) (w.1 s, q.1)) *
    ∏ s, exists_computable_theta_level L' (y a) (y b) (w.2 s, q.2)), ?_, fun a => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact gram_form_eq_quadratic_of_sum U p (fun l a => exists_computable_theta_level L (x a) (x b) (l, q.1)) (fun l a => exists_computable_theta_level L' (y a) (y b) (l, q.2)) fun w =>
      hU _ (prod_mem_polarized_period_data e _ fun s => exists_hermitian_quadratic_potential x (L (w.1 s, q.1)) (compare_compatible_matrix_images 2 (x b))) _
        (prod_mem_polarized_period_data e' _ fun s => exists_hermitian_quadratic_potential y (L' (w.2 s, q.2)) (compare_compatible_matrix_images 2 (y b)))
  · obtain ⟨c, c0, hc⟩ := complex_of_rooted_direction_system.add a b
    obtain ⟨c', h_loc_2249, hc'⟩ := exists_residue_unit_generator.add a b
    have e1 : ∀ l i, exists_computable_theta_level L (x a) (x b) (l, i) = c * x (a - b) i * x (a + b) l := fun l i => by
      rw [hc]
      show c * (x (a + b) l * x (a - b) i) = _
      ring
    have e2 : ∀ l i, exists_computable_theta_level L' (y a) (y b) (l, i) = c' * y (a - b) i * y (a + b) l := fun l i => by
      rw [hc']
      show c' * (y (a + b) l * y (a - b) i) = _
      ring
    have v : ∀ q : ι × κ, ∑ w, p w * ((∏ s, exists_computable_theta_level L (x a) (x b) (w.1 s, q.1)) * ∏ s, exists_computable_theta_level L' (y a) (y b) (w.2 s, q.2)) =
        (c * x (a - b) q.1) ^ e * (c' * y (a - b) q.2) ^ e' * p ⬝ᵥ exists_ring_model_of_product_independence (compare_compatible_matrix_images e (x (a + b))) (compare_compatible_matrix_images e' (y (a + b))) := fun q => by
      simp only [e1, e2]
      exact val p _ _ _ _
    constructor
    · rintro z _ ⟨q, rfl⟩
      exact (v q).trans (mul_eq_zero_of_right _ z)
    · intro z
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (complex_of_rooted_direction_system.ne (a - b))
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (exists_residue_unit_generator.ne (a - b))
      exact (mul_eq_zero.1 ((v (i, j)).symm.trans (z _ ⟨(i, j), rfl⟩))).resolve_left
        (mul_ne_zero (pow_ne_zero _ (mul_ne_zero c0 hi)) (pow_ne_zero _ (mul_ne_zero h_loc_2249 hj)))
