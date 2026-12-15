import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.ExistsFiniteProjectiveEmbedding_M85115
import P.ExistsPartialSpecializationLift_M85219
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Matrix CanonicalHeights_1.P.SchemeDifferential in
open finite_place_sum.ControlledFiberMap (BoundedCoefficientFamily exists_alg_equiv_of_fixed_values) in
theorem CanonicalHeights_1.P.ideal_condition_of_matrix_condition (scalar_tower_polynomial_comparison : CanonicalHeights_1.dedekind_number_field_condition_21) (exists_residue_matrix_witness : CanonicalHeights_1.even_theta_relations_condition_2) : CanonicalHeights_1.dedekind_arithmetic_condition_23 := by
  intro K _ A m c e
  obtain ⟨y, hy⟩ := (scalar_tower_polynomial_comparison K A m c).1
  obtain ⟨Ω₀, j₀, t₀⟩ := finite_place_sum.ControlledFiberMap.exists_transcendental_element_1 (g := A.dim) (measure_estimate_of_continuous_graph A) e rfl
  obtain ⟨U, t, u, N₀, x, -⟩ := t₀.exp
  let mem : BoundedCoefficientFamily (measure_estimate_of_continuous_graph A) e → Fin m → Prop := fun P j => ⊤ ≤ P.derivation_compatibility_of_realizations ⁻¹ᵁ c.U j
  let val : BoundedCoefficientFamily (measure_estimate_of_continuous_graph A) e → Fin m → Fin m → ℂ := fun P j i => PairedCoreHypotheses.ev P.derivation_compatibility_of_realizations (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => local_orbit_comparison P.derivation_compatibility_of_realizations c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (PairedCoreHypotheses.ev P.derivation_compatibility_of_realizations (c.U j)) (c.self j)).trans (height_aeval_le P.derivation_compatibility_of_realizations _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => exists_partial_specialization_lift P.derivation_compatibility_of_realizations p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨Ω, N, n, j, Λ, H, ϑ, sg, dt, n0, hj, shifted_commutator_sandwich_eq_zero, mul_106, hΛ, lt, pr, aeval_mem_span_of_quotient_span, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ :=
    tor exists_residue_matrix_witness u (PairedCoreHypotheses.submodule_topology_property K (measure_estimate_of_continuous_graph A) U t _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.integral_of_derivation_valuation_bounds (c.U j) (c.s j i)
  let ι : TranslatedThresholdFamily A →+ BoundedCoefficientFamily (measure_estimate_of_continuous_graph A) e := PairedCoreHypotheses.WittCoordinateLift.map (measure_estimate_of_continuous_graph A) e rfl
  obtain ⟨G, hG⟩ := exists_pullback_graph_subgroup u N ι
  refine ⟨y, Ω, j, Λ, G, hy, ⟨rfl, sg, ⟨shifted_commutator_sandwich_eq_zero, n, n0, mul_106⟩, U, t, u, N, x, dt, hj⟩, ⟨fun a => ?_, fun a P => ?_⟩,
    ⟨lt, pr, fun a => ?_, ⟨fun z => ?_, fun a h => ?_⟩, fun z n n0 h => ?_⟩, H, ϑ, aeval_mem_span_of_quotient_span, t1, t2, fun z P h => ?_, matrix_submodule_bound_combined, fun z κ η h => ?_⟩
  · rw [hΛ, hj]
  · rw [hG, hj]
  · obtain ⟨w, hw⟩ := x.surj (ι a)
    obtain ⟨z, rfl⟩ := lie_bracket_intertwining dt w
    exact ⟨z, (hG z a).2 hw⟩
  · rw [hG, hΛ, map_zero]
  · rw [hG, mulVec_zero, map_zero] at h
    exact PairedCoreHypotheses.point_map_injective (measure_estimate_of_continuous_graph A) e rfl (h.symm.trans (map_zero ι).symm)
  · obtain ⟨P, hP⟩ := bounded_generated_family_transfer (u (N *ᵥ z)) fun σ k => finite_place_sum.ControlledFiberMap.constant_action_fixes_torsion k (finite_add_order_of_nsmul_eq_zero u N n0 ((hΛ _).1 h))
    exact ⟨P, (hG z P).2 hP.symm⟩
  · obtain ⟨i, p, q⟩ := hy P
    obtain ⟨p1, p2⟩ := eval_jacobian_minor (measure_estimate_of_continuous_graph A) e rfl P (U := c.U i) p
    have h5 := integral_base_of_positive_level z i
    rw [(hG z P).1 h] at h5
    obtain ⟨κ, -, r⟩ := h5 p1
    refine ⟨κ, r.trans (congrArg (κ • ·) (funext fun l => ?_))⟩
    exact (p2 (c.s i l)).trans (congrArg e (congrFun q l).symm)
  · obtain ⟨i, p⟩ := h0 (u (N *ᵥ z))
    obtain ⟨a, ha, r⟩ := integral_base_of_positive_level z i p
    obtain ⟨P, hP⟩ := bounded_generated_family_transfer (u (N *ᵥ z)) fun σ k => by
      have q : mem (exists_alg_equiv_of_fixed_values (measure_estimate_of_continuous_graph A) (fun z _ => k z) (u (N *ᵥ z))) i ∧ ∀ s, PairedCoreHypotheses.ev (exists_alg_equiv_of_fixed_values (measure_estimate_of_continuous_graph A) (fun z _ => k z) (u (N *ᵥ z))).derivation_compatibility_of_realizations (c.U i) s =
          (σ : ℂ →+* ℂ) (PairedCoreHypotheses.ev (u (N *ᵥ z)).derivation_compatibility_of_realizations (c.U i) s) := eval_jacobian_minor (measure_estimate_of_continuous_graph A) (σ : ℂ →+* ℂ) _ (u (N *ᵥ z)) (U := c.U i) p
      exact h4 _ _ i q.1 p fun l => (q.2 (c.s i l)).trans (exists_base_coordinates_of_galois_stable_line e (σ : ℂ →+* ℂ) k ha (h1 _ i p) (r.symm.trans h) l)
    exact ⟨P, (hG z P).2 hP.symm⟩
