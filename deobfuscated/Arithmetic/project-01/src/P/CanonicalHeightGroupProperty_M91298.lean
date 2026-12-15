import P.DerivationEmbeddingInvariance_M42459
import P.ExistsRingMapsWithNilpotentImages_M61426
set_option autoImplicit false

open CanonicalHeights_1.P.HomogeneousSpan MvPolynomial in
theorem CanonicalHeights_1.P.canonical_height_group_property : CanonicalHeights_1.arithmetic_differential_hypothesis := by
  intro G I I' _ _ _ y z s ρ ne inj reg exists_ring_maps_with_nilpotent_images
  have p1 : ∀ {J : Type} (c : CanonicalHeights_1.Q) (x : J → CanonicalHeights_1.Q), c ≠ 0 → CanonicalHeights_1.HomogeneousEliminationData (c • x) x := fun c x c0 => ⟨c, c0, rfl⟩
  have g : GradedFractionGenerators y z := fun b c η c0 eta_pos m => by
    obtain ⟨a, ⟨d, d0, e⟩, c', -, e'⟩ := (reg _ (smul_ne_zero c0 (ne b).1) η eta_pos).1 fun P o => m P (by
      rintro _ ⟨a, d, d', d0, h_loc_19278, rfl⟩
      exact (reg _ (smul_ne_zero d0 (ne a).1) _ (smul_ne_zero h_loc_19278 (ne a).2)).2 ⟨a, p1 d _ d0, p1 d' _ h_loc_19278⟩ P o)
    obtain rfl := inj b a ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero c0) d0, by rw [mul_smul, ← e, inv_smul_smul₀ c0]⟩
    exact ⟨c', e'⟩
  have s0 : ∀ a, s ∘ z a ≠ 0 := fun a o => (ne a).2 (funext fun i => (map_eq_zero s).1 (congrFun o i))
  have two : ∀ S, CanonicalHeights_1.is_algebraic_of_mem_adjoin_1 y S ⊆ CanonicalHeights_1.is_algebraic_of_mem_adjoin_1 (fun a => CanonicalHeights_1.exists_ring_model_of_product_independence (z (ρ a)) (s ∘ z a)) S := fun S b m =>
    (addition_formula_derivatives (b := b) (g.aeval_preserves_congruence ρ exists_ring_maps_with_nilpotent_images) (g.exists_ring_maps_with_nilpotent_images s) (fun a => (ne _).2) s0 (hypersurface_coefficient_family.exists_ring_maps_with_nilpotent_images (con_100 m) s (by
      rintro _ ⟨a, o, c, c0, rfl⟩
      exact ⟨a, o, s c, (map_ne_zero s).2 c0, funext fun i => map_mul s _ _⟩))).2
  refine ⟨fun S => ⟨fun b m => (addition_formula_derivatives g g (fun a => (ne a).2) (fun a => (ne a).2) (con_100 m)).1, two S⟩, fun h b => ?_⟩
  have m : b ∈ CanonicalHeights_1.is_algebraic_of_mem_adjoin_1 y {a | IsOfFinAddOrder a} := fun e p o => by
    obtain ⟨P, hP⟩ := cont_diff_and_polynomial_of_linear_generators (σ := I ⊕ I') p fun i => X (.inl i)
    simp only [eval_X] at hP
    refine (hP (Sum.elim (y b) (z b))).symm.trans ((reg _ (ne b).1 _ (ne b).2).2
      ⟨b, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩ P fun a n c c' n0 q => ?_)
    exact (hP _).trans ((dot_product_monomials_smul p c (y a)).trans (mul_eq_zero_of_right _ (o a (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero n0, q⟩))))
  exact exists_bounded_integral_realization (ne _).2 (s0 b) (polynomial_expression_bound_map_of_monomials (u := fun a => z (ρ a)) (w := fun a => s ∘ z a) (two _ m 1) h)
