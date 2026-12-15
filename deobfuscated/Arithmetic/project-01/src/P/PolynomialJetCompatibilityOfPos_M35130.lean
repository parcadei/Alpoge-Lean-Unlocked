import P.BihomogeneousAtlasHypotheses_M32477

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.D
attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials eval_eq_zero_of_mapped_theta_vanishing

theorem polynomial_jet_compatibility_of_pos : BihomogeneousAtlasHypotheses → uniform_projective_family_and_good_reduction → finite_geometric_orbit_representatives → finite_projective_orbit_descent → ∀ a b, 0 < a → valuation_index_relation a b → IntermediateFieldValuations_4.polynomial_jet_compatibility a b := by
  classical
  intro o up valuation_bound_polynomial_eval exists_ring_maps_with_nilpotent_images a b a0 local_congruence_of_intertwining N n d K _ _ T fg
  obtain ⟨D, up⟩ := up N d
  choose c hc using fun s => valuation_bound_polynomial_eval a b a0 local_congruence_of_intertwining s N n D K T fg
  have cl : ∀ s (z : matrix_coordinate_polynomial s N (AlgebraicClosure K)), ∃ c' : Finset (matrix_coordinate_polynomial s N K), ∀ F, matrix_polynomial_grid_condition n D a b T F → ∀ h : GL (Fin N) (AlgebraicClosure K),
      matrix_action_on_polynomial h.val (map (algebraMap K _) F) = z → ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * matrix_action_on_polynomial γ.val F ∈ c' := fun s z => by
    by_cases ex : ∃ F, matrix_polynomial_grid_condition n D a b T F ∧ ∃ h : GL (Fin N) (AlgebraicClosure K), matrix_action_on_polynomial h.val (map (algebraMap K _) F) = z
    · obtain ⟨F₀, f₀, h₀, e₀⟩ := ex
      refine (exists_ring_maps_with_nilpotent_images s N n D a b K (AlgebraicClosure K) T F₀ a0 (o.smooth_hypersurface_condition K fg) f₀).imp fun c' q F f h e => q F f ⟨h₀ * h⁻¹, ?_⟩
      rw [Units.val_mul, ← (o.matrix_action_on_polynomial s N _ _).2.1, e₀, ← e, (o.matrix_action_on_polynomial s N _ _).2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, (o.matrix_action_on_polynomial s N _ _).1]
    · exact ⟨∅, fun F f h e => (ex ⟨F, f, h, e⟩).elim⟩
  choose c' hc' using cl
  refine ⟨insert ⊥ ((Finset.range (bounded_family_indices N D).card).biUnion fun s => (c s).biUnion fun z => (c' s z).image (eval_eq_zero_of_mapped_theta_vanishing D)), fun I h ln cont_diff_at_smul_fderiv_apply => ?_⟩
  obtain ⟨h', transfer_invariant_valuation_predicate⟩ := up n a b K I h
  rcases o.integral_ideal_condition_8 N n D a b K I a0 h' ln with rfl | ⟨s, hs, F, exists_iterate_stable_prime_subset, rfl⟩
  · exact ⟨1, Finset.mem_insert.2 (.inl (o.move N K ⊥ 1).1)⟩
  have e : ∀ (u : Kˣ) (g : GL (Fin N) K), eval_eq_zero_of_mapped_theta_vanishing D (C (u : K) * matrix_action_on_polynomial g.val F) = move g (eval_eq_zero_of_mapped_theta_vanishing D F) := fun u g =>
    (((o.finite_field_condition_2 s N n D a b K _).1 (((o.finite_field_condition_2 s N n D a b K F).1 exists_iterate_stable_prime_subset).1 g).1).2.1 u).2.trans (((o.finite_field_condition_2 s N n D a b K F).1 exists_iterate_stable_prime_subset).1 g).2
  have f : matrix_polynomial_grid_condition n D a b T F := ⟨exists_iterate_stable_prime_subset, fun O hO => by
    obtain ⟨g, m⟩ := transfer_invariant_valuation_predicate O (cont_diff_at_smul_fderiv_apply O hO)
    have ge := (((o.finite_field_condition_2 s N n D a b K F).1 exists_iterate_stable_prime_subset).1 g).1
    obtain ⟨u, p⟩ := ((o.field_valuation_condition s N n D a b K O _ ge.multiadditive_extension).1 ge.ne).1
    exact ⟨u, g, p, by rwa [e]⟩⟩
  obtain ⟨k, m⟩ := hc s F f
  obtain ⟨u, γ, w⟩ := hc' s _ F f k rfl
  exact ⟨γ, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, Finset.mem_biUnion.2 ⟨_, m, Finset.mem_image.2 ⟨_, w, e u γ⟩⟩⟩)⟩

end ProjectiveVarieties_1.D
