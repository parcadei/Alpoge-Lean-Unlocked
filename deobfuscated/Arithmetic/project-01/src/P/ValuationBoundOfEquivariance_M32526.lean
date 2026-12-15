import P.ValuationReductionOfLocalConditions_M44265
import P.ExistsCurveDerivationBound_M96859

set_option autoImplicit false
namespace ProjectiveVarieties_1
open MvPolynomial

theorem valuation_bound_of_equivariance : RadicalModuleHypotheses → number_field_valuation_bound_1 → bounded_sum_intermediate_field_condition → uniform_iterated_derivative_bound → projective_ideal_eq_bot_or_cone_presentation → chart_compatibility_of_local_smoothness → PointSubgroupData → SmoothHypersurfaces_1.EquivariantDomainMap →
    ∀ a b, 0 < a → rational_matrix_bound a b → valuation_growth_condition_1 a b := by
  intro exists_map_of_projective_relations admissible_polynomial_family_estimate fl fg exists_congruent_lift_of_small_coordinates co fb weierstrass_invariants_and_torsion_mem a b a0 hm N n d M s e k K _ _ _ _ x g I hx _ local_congruence_of_intertwining ln transfer_invariant_valuation_predicate
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  rcases exists_congruent_lift_of_small_coordinates N n d a b K I a0 local_congruence_of_intertwining ln with rfl | ⟨t, -, F, exists_iterate_stable_prime_subset, rfl⟩
  · refine Or.inl ⟨1, ∅, fun _ h => h.elim, fun f => ?_⟩
    have s0 : exists_nsmul_mem_lattice_span (⊥ : Ideal (is_polynomial_map N K)) = ⊥ := le_bot_iff.1 fun f h => (local_congruence_of_intertwining.cut f).2 ((exists_map_of_projective_relations.sat N K ⊥).2.2.1 _ bot_le h)
    have s1 := (exists_map_of_projective_relations.field N K (AlgebraicClosure K) ⊥).2.1
    rw [s0, Ideal.map_bot] at s1
    rw [(exists_map_of_projective_relations.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
    exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
  obtain ⟨c, θ, mul_idempotent_both, tr⟩ := hm N n d (PairedCoordinateIndices t N d)
  obtain ⟨𝒞, hC⟩ := co t N n d a b θ tr
  obtain ⟨q, q0, hq⟩ := fg t N d
  have h_loc_14582 := ((admissible_polynomial_family_estimate t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 exists_iterate_stable_prime_subset
  have key := SmoothHypersurfaces_1.FieldCoordinateFamilies.valuation_cover_iff_coordinate_bound e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb t N n d a b c θ 𝒞 mul_idempotent_both k K F _ ((hC K F).2 exists_iterate_stable_prime_subset) (SmoothHypersurfaces_1.FieldCoordinateFamilies.finite_curve_derivation_bounds e x fun l => aeval x (g l))
    fun T hT O hO h_loc_9731 => by
      obtain ⟨g₁, m₁⟩ := transfer_invariant_valuation_predicate O hO ((key O).1 ⟨T, hT, h_loc_9731⟩)
      obtain ⟨r₁, i₁⟩ := ((admissible_polynomial_family_estimate t N n d a b K F).1 exists_iterate_stable_prime_subset).1 g₁
      obtain ⟨u, pu⟩ := ((fl t N n d a b K O _ r₁.multiadditive_extension).1 r₁.ne).1
      obtain ⟨r₂, i₂⟩ := ((admissible_polynomial_family_estimate t N n d a b K _).1 r₁).2.1 u
      have v : O.valuation (q : K) = 1 := by
        have z : (q : K) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
        have w := (SmoothHypersurfaces_1.FieldCoordinateFamilies.one_le_valuation_div_iff O z one_ne_zero).2 (by simpa using hO (q : k)⁻¹)
        rw [div_one] at w
        exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) w
      obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos exists_iterate_stable_prime_subset.pos)
      have family_projection_1 : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos exists_iterate_stable_prime_subset.pos).ne'])
      refine ⟨_, Units.mk0 ρ family_projection_1 • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
        hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
      rw [map_mul, map_C, ((exists_map_of_projective_relations.matrix_action_on_polynomial t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
      exact (((exists_map_of_projective_relations.matrix_action_on_polynomial t N _ _).2.2.2.1 d h_loc_14582.multiadditive_extension).2.1 ρ _).symm
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨j, -, hj⟩ := (exists_map_of_projective_relations.exists_ratio_generators t N d).1
    refine Or.inl ⟨h, Set.range (exists_ratio_generators d (matrix_action_on_polynomial h.val (map (algebraMap K (AlgebraicClosure K)) F))), ?_, fun f => ?_⟩
    · rintro _ ⟨β, rfl⟩ α
      rw [hj]
      exact SmoothHypersurfaces_1.FieldCoordinateFamilies.algebraic_of_adjoin_empty _ _ (h3 _)
    · have e₁ : exists_ratio_generators d (map (algebraMap K (AlgebraicClosure K)) F) = eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K _) (exists_ratio_generators d F) :=
        _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, coeff_map, hj]
      have e₂ : (eval_eq_zero_of_mapped_theta_vanishing d F).map (map (algebraMap K (AlgebraicClosure K))) = eval_eq_zero_of_mapped_theta_vanishing d (map (algebraMap K (AlgebraicClosure K)) F) := by
        rw [eval_eq_zero_of_mapped_theta_vanishing, eval_eq_zero_of_mapped_theta_vanishing, e₁, ((exists_map_of_projective_relations.gen N K _ (exists_ratio_generators d F)).2.2.2 _ _).1, (exists_map_of_projective_relations.field N K _ _).2.1]
      rw [e₂, ← (((admissible_polynomial_family_estimate t N n d a b _ _).1 h_loc_14582).1 h).2]
      exact Iff.rfl
  refine Or.inr ⟨p, m, τ, fun i => f * SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer τ i, hp, (weierstrass_invariants_and_torsion_mem k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, abv_100⟩ := h4 O hO
  obtain ⟨t, c, z, h7, h_loc_9582, h_loc_102⟩ := (weierstrass_invariants_and_torsion_mem k K p m τ (f * SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer τ i)).2 O _ ρ hO h5 (abv_100 i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(h_loc_9582 a e i).1, fun hb => (h_loc_9582 a e i).2 ((key O).2 hb)⟩, h_loc_102⟩

end ProjectiveVarieties_1
