import P.ExistsUniformBoundOfSmallSqIntegral_M83250
set_option autoImplicit false

theorem CanonicalHeights_1.P.analytic_growth_of_local_bounds (scalar_tower_polynomial_comparison : CanonicalHeights_1.dedekind_number_field_condition_21) (canonical_height_finite_condition : CanonicalHeights_1.height_symmetrization_error_bound) : CanonicalHeights_1.small_integral_dedekind_field_condition := by
  intro K _ A m c s
  obtain ⟨H, ϑ, t1, -, t2, matrix_submodule_bound_combined, -⟩ := s.emb.exists_rational_intertwiner_of_weight_vanishing
  have q := (canonical_height_finite_condition _ _ s.e s.Λ s.u s.emb.base (Fin m) H s.y ⟨ϑ, t1, t2, matrix_submodule_bound_combined⟩).1
  have e : ∀ P, CanonicalHeights_1.ht (s.y (CanonicalHeights_1.up A P)) = c.height_1 P := ((scalar_tower_polynomial_comparison K A m c).2.2 s.y s.emb.scalar_tower_polynomial_comparison).2.2.2.1
  have e1 : ∀ P, (fun n : ℕ => c.height_1 (n • P) / (n : ℝ) ^ 2) = fun n : ℕ => (CanonicalHeights_1.ht ∘ s.y) (n • CanonicalHeights_1.up A P) / (n : ℝ) ^ 2 := fun P => funext fun n =>
    congrArg (· / (n : ℝ) ^ 2) ((e _).symm.trans (congrArg (CanonicalHeights_1.ht ∘ s.y) (map_nsmul (CanonicalHeights_1.up A) n P)))
  have e2 : ∀ P, CanonicalHeights_1.exists_ring_realization_of_stabilizer c.height_1 P = CanonicalHeights_1.exists_ring_realization_of_stabilizer (CanonicalHeights_1.ht ∘ s.y) (CanonicalHeights_1.up A P) := fun P => congrArg (Filter.limUnder Filter.atTop) (e1 P)
  refine ⟨⟨fun a => ?_, fun a => (q.2.1 _).trans_eq (e2 a).symm, fun a b => ?_⟩, e2⟩
  · rw [e1, e2]
    exact q.1 _
  · rw [e2, e2, e2, e2, map_add, map_sub]
    exact q.2.2 _ _
