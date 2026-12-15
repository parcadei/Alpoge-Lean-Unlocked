import P.ExistsComplexLatticeRealization_M35505
set_option autoImplicit false

open CategoryTheory CanonicalHeights_1.P.Gal_100 in
theorem CanonicalHeights_1.P.tor (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (mod : CanonicalHeights_1.uniform_valuative_condition) (exists_independent_descent : CanonicalHeights_1.number_field_prime_condition_16) (vr : CanonicalHeights_1.arithmetic_chart_condition) (ideal_condition_of_matrix_condition : CanonicalHeights_1.dedekind_arithmetic_condition_23) (fin : CanonicalHeights_1.complex_family_condition) (scalar_tower_polynomial_comparison : CanonicalHeights_1.dedekind_number_field_condition_21) : CanonicalHeights_1.rational_box_arithmetic_condition := by
  intro co ι T D _ _ _ k R β x ξ τ M group_action_of_lie_data
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, c, θ, h, Λ, u, H, ϑ, f⟩ := CanonicalHeights_1.P.MatrixReindexing_1.exists_complex_lattice_realization mod exists_independent_descent vr ideal_condition_of_matrix_condition M (IsAlgClosed.lift (R := ℚ) (S := CanonicalHeights_1.Q) (M := ℂ)).toRingHom
  have d : A.dim ≤ R := mat_110 ((fin _ _ _ _ _ _ _ _ _ f).2.ge.trans (group_action_of_lie_data.2 2 two_pos))
  have t := (co R _ k ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ le_rfl d d).2.2.2.2.1.2
  simp only [isOfFinOrder_iff_pow_eq_one] at t
  have r : 2 ≤ R := by have := M.le; omega
  have a : ack 6 (R + 9) ≤ CanonicalHeights_1.exists_ring_maps_with_nilpotent_images 8 (ack 6 (CanonicalHeights_1.exists_ring_maps_with_nilpotent_images 9 R)) :=
    (ack_le_ack le_rfl ((Nat.add_le_add_left (by omega) R).trans (canonical_height_bound.2.1 9 R))).trans ((Nat.le_add_right _ _).trans (canonical_height_bound.2.1 8 _))
  exact ((count_1 (θ.toAddMonoidHom.comp (CanonicalHeights_1.up A)) (θ.injective.comp (scalar_tower_polynomial_comparison k A _ c).2.1) h).trans t).trans (Nat.cast_le.2
    (exists_exponential_counting_parameters ((r.trans (Nat.le_add_right R 9)).trans (lt_ack_right 6 _).le) ((canonical_height_bound.2.2.1 8 _ _ a).trans (canonical_height_bound.2.2.2.2.2 6 R (by omega) r).2) Module.finrank_pos))
