import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.ReductionNeZeroOfEven_M89814
import P.ExistsBaseCoordinatesOfGaloisStableLin_M13075
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry CanonicalHeights_1 CanonicalHeights_1.P.GaloisHermitianForms
theorem CanonicalHeights_1.P.GaloisHermitianForms.projection_sum_smul_eq_self {K : Ground_1} (A : w_arith.AbelianHeights_1.AbelianVariety_1 K) {k : LevelFieldConditions} (l : K ≤ k) (γ : Q ≃ₐ[k] Q) (P : CanonicalHeights_1.cartier_image_condition A) : exists_independent_descent l γ • up A P = up A P := by
  have e : Spec.map (CommRingCat.ofHom ((exists_independent_descent l γ).1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) = Spec.map (CommRingCat.ofHom (algebraMap K Q)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, PairedCoreHypotheses.automorphism_fixes_base_map]
  exact PairedCoreHypotheses.WittCoordinateLift.ext ((reassoc_of% e) (PairedCoreHypotheses.WittCoordinateLift.derivation_compatibility_of_realizations (A := measure_estimate_of_continuous_graph A) (i := RingHom.id K) P))
theorem CanonicalHeights_1.P.exists_intermediate_field_with_indep_generators (scalar_tower_polynomial_comparison : CanonicalHeights_1.dedekind_number_field_condition_21) (canonical_height_group_property : CanonicalHeights_1.arithmetic_differential_hypothesis) (canonical_height_condition : CanonicalHeights_1.homogeneous_elimination_and_addition_laws) (germ_rigidity_of_local_constancy : CanonicalHeights_1.polynomial_descent_of_iterate) (ind : CanonicalHeights_1.analytic_differentiability_condition_3) (mon : CanonicalHeights_1.lattice_pair_integral_polynomial_condition) (can : CanonicalHeights_1.small_integral_dedekind_field_condition) : CanonicalHeights_1.theta_valuation_condition := by
  intro K _ A m c s T _ x τ ρ p ψ h f C i l P
  refine ⟨?_, (mon K A m c s T x τ ρ p ψ h f C i l _).trans_eq (by rw [(can K A m c s).2])⟩
  obtain ⟨F, q⟩ := ind K A m c s T x τ ρ p
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -⟩ := q ψ h
  obtain ⟨N, n, -⟩ := l
  obtain rfl : F ψ = f := AddMonoidHom.ext fun P => p.inj (by
    obtain ⟨z, u⟩ := s.emb.base.exists_theta_mem_mul_with_smul_identity P
    obtain ⟨b, v⟩ := lie_bracket_intertwining s.dyadic_quadratic_valuation_bound.sg.2 (N.mulVec z)
    exact (bracket_quadratic_form_le N n z P b u v).trans (i N n z P b u v).symm)
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, -⟩ := (scalar_tower_polynomial_comparison K A m c).2.2 s.y s.emb.scalar_tower_polynomial_comparison
  have x0 : ∀ t, x t ≠ 0 := fun t z => by
    obtain ⟨v, u⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨a, e⟩ := p.val t v u.symm
    exact s.dyadic_quadratic_valuation_bound.sg.reduction_ne_zero_of_even (by decide) (by decide) v (e.trans (funext fun j => by simp [z]))
  have d := (canonical_height_condition _ _ _ _ _ _ s.dyadic_quadratic_valuation_bound T x τ ρ p).2.1
  refine exists_base_coordinates_of_galois_stable_line (x0 _) fun γ => ?_
  have := (canonical_height_group_property _ _ _ s.y (x ∘ F ψ) γ.toRingEquiv (DistribMulAction.toAddEquiv _ (exists_independent_descent s.le γ)) (fun a => ⟨mixed_anticommutator_eq_scaled_delta a, x0 _⟩) y2 definable_formula_exists_arrays (h_le_4472 (exists_independent_descent s.le γ))).2 (fun a o => by
    obtain ⟨a', e⟩ := s.un.definable_vector_combination.exists_theta_mem_mul_with_smul_identity _ (AddMonoidHom.isOfFinAddOrder (DistribMulAction.toAddEquiv _ (exists_independent_descent s.le γ)).toAddMonoidHom o)
    obtain ⟨a, rfl⟩ := s.un.definable_vector_combination.exists_theta_mem_mul_with_smul_identity a o
    have e' : exists_independent_descent s.le γ • s.π a = s.π a' := e.symm
    show HomogeneousEliminationData (x (F ψ (exists_independent_descent s.le γ • s.π a))) (γ.toRingEquiv ∘ x (F ψ (s.π a)))
    rw [e', eva_104, eva_104]
    exact value_direct_sum_ge_log_card γ.toRingEquiv (d _) (germ_rigidity_of_local_constancy K A m c s ψ h γ a a' e') (d _)) (up A P)
  change HomogeneousEliminationData (x (F ψ (exists_independent_descent s.le γ • up A P))) _ at this
  rw [projection_sum_smul_eq_self] at this
  exact this
