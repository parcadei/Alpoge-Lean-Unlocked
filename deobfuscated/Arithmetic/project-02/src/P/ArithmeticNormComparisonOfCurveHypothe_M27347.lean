import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem domain_product_identity {R : Type} [CommRing R] [IsDomain R] {c weighted_projectors_mul_inverse prepend_two_weights x0 frame_residual nilpotent_ad_exp pair_condition_1 indexed_field_element adic_matrix_lifting_of_estimates : R}
    (hc : c ≠ 0) (h1 : c * indexed_field_element = prepend_two_weights * x0) (h2 : c * adic_matrix_lifting_of_estimates = prepend_two_weights * frame_residual) (h3 : c * nilpotent_ad_exp = weighted_projectors_mul_inverse * x0)
    (h4 : c * pair_condition_1 = weighted_projectors_mul_inverse * frame_residual) : nilpotent_ad_exp * adic_matrix_lifting_of_estimates = indexed_field_element * pair_condition_1 := by
  have h : c * c * (nilpotent_ad_exp * adic_matrix_lifting_of_estimates - indexed_field_element * pair_condition_1) = 0 := by
    linear_combination (c * adic_matrix_lifting_of_estimates) * h3 + (weighted_projectors_mul_inverse * x0) * h2 - (c * pair_condition_1) * h1 - (prepend_two_weights * x0) * h4
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (mul_self_eq_zero.mp h) hc
  · exact sub_eq_zero.mp h

theorem arithmetic_norm_comparison_of_curve_hypotheses : absolute_value_restriction_condition_2 := by
  intro exists_map_of_projective_relations A B _ _ _ _ δ hδ eva_108 p _ eval2_smul_of_is_homogeneous
  by_contra szp_100
  push Not at szp_100
  let subgroup_coefficient_ring := Localization.AtPrime p
  let k := p.ResidueField
  have hres : ∀ b, algebraMap B k (δ b) = 0 := fun b => by
    rw [IsScalarTower.algebraMap_apply B subgroup_coefficient_ring k]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff subgroup_coefficient_ring p _).mpr (szp_100 b))
  obtain ⟨d, d', u, f, dif_105⟩ := exists_map_of_projective_relations.rank A B δ hδ k hres
  have : Algebra.FormallyEtale B subgroup_coefficient_ring :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := subgroup_coefficient_ring) p.primeCompl
  have hbc : IsBaseChange subgroup_coefficient_ring (KaehlerDifferential.map A A B subgroup_coefficient_ring) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale A B subgroup_coefficient_ring
  have hsurj : Function.Surjective (Algebra.linearMap subgroup_coefficient_ring k) := IsLocalRing.residue_surjective
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Algebra.linearMap subgroup_coefficient_ring k)
    (hbc.lift d.liftKaehlerDifferential) hsurj
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property (Algebra.linearMap subgroup_coefficient_ring k)
    (hbc.lift d'.liftKaehlerDifferential) hsurj
  let X : Derivation A B subgroup_coefficient_ring := (φ.compDer (KaehlerDifferential.D A subgroup_coefficient_ring)).compAlgebraMap B
  let Y : Derivation A B subgroup_coefficient_ring := (ψ.compDer (KaehlerDifferential.D A subgroup_coefficient_ring)).compAlgebraMap B
  have hX : ∀ b, algebraMap subgroup_coefficient_ring k (X b) = d b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A subgroup_coefficient_ring (algebraMap B subgroup_coefficient_ring b))) hφ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B subgroup_coefficient_ring, hbc.lift_eq] at this
    simpa [X] using this
  have hY : ∀ b, algebraMap subgroup_coefficient_ring k (Y b) = d' b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A subgroup_coefficient_ring (algebraMap B subgroup_coefficient_ring b))) hψ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B subgroup_coefficient_ring, hbc.lift_eq] at this
    simpa [Y] using this
  obtain ⟨u0, hu0⟩ : ∃ u0, δ u0 ≠ 0 := by
    by_contra h
    push Not at h
    exact eva_108 (Derivation.ext h)
  have hinj : Function.Injective (algebraMap B subgroup_coefficient_ring) :=
    IsLocalization.injective subgroup_coefficient_ring p.primeCompl_le_nonZeroDivisors
  have hc : algebraMap B subgroup_coefficient_ring (δ u0) ≠ 0 := fun h => hu0 (hinj (by rw [h, map_zero]))
  have total_degree_X_and_coeff_le_one := fun g => exists_map_of_projective_relations.cramer A B δ hδ subgroup_coefficient_ring X u0 g
  have weierstrass_coordinate_data := fun g => exists_map_of_projective_relations.cramer A B δ hδ subgroup_coefficient_ring Y u0 g
  simp only [Algebra.smul_def] at total_degree_X_and_coeff_le_one weierstrass_coordinate_data
  have key := domain_product_identity hc (total_degree_X_and_coeff_le_one f) (weierstrass_coordinate_data f) (total_degree_X_and_coeff_le_one u) (weierstrass_coordinate_data u)
  apply dif_105
  have := congrArg (algebraMap subgroup_coefficient_ring k) key
  simpa only [map_mul, hX, hY] using this

end w_arith.ValuedFieldExtensions_5.Scheme
