import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsUniformValuationBoundOfIsAlgebra_M04660
set_option autoImplicit false
set_option linter.style.haveILetI false

open MvPolynomial ProjectiveVarieties_1.TensorIndependence in
theorem ProjectiveVarieties_1.field_algebra_of_semilinear_norm : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → rational_exponent_condition → SemilinearNormComparison → intermediate_field_valuation_condition_3 → valuation_transfer_condition_1 := by
  intro o u germ_rigidity_of_local_constancy curve_field_twist_criterion up s N n d a b p E _ _ τ δ₀ F a0 exi_122 _ exists_iterate_stable_prime_subset dyadic_quadratic_valuation_bound R _ _ l S x D pt exists_congruent_lift_of_small_coordinates r ψ homogeneous_descent_of_ratio_generation
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap Alg_100 E).injective
  obtain ⟨s₁, exists_ring_maps_with_nilpotent_images⟩ := curve_field_twist_criterion E R r ψ exists_congruent_lift_of_small_coordinates homogeneous_descent_of_ratio_generation
  refine ⟨s₁ + 4, fun L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic w => by_contra fun h => ?_⟩
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap Alg_100 L).injective
  letI : Algebra Alg_100 R := ((algebraMap E R).comp (algebraMap Alg_100 E)).toAlgebra
  haveI : IsScalarTower Alg_100 E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have tendsto_inv_pow_at_top_zero := homogeneous_descent_of_ratio_generation.1
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin (s₁ + 4) × Fin r) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith [Nat.zero_le (s₁ * r)])
  obtain ⟨M, M0, -, hM⟩ := (u.associated_valuation Alg_100 E R pt.frame.fg exists_congruent_lift_of_small_coordinates r ψ homogeneous_descent_of_ratio_generation (Fin (s₁ + 4)) L ι exists_uniform_valuation_bound_of_is_algebraic).2.2 (by simp) e
  obtain ⟨Ω, _, _, j, hj, t⟩ := exists_embedding_transcendental_image (K := UniformBounds_1.Φ Alg_100 ψ ι) h
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ := exists_invertible_matrix_of_embeddings (algebraMap L Ω) j M0
  obtain ⟨R', _, _, i', j', li, euler_derivation_extension⟩ := exists_ring_maps_with_nilpotent_images L Ω _ ι (algebraMap L Ω) j g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_right _ tendsto_inv_pow_at_top_zero)) exists_uniform_valuation_bound_of_is_algebraic symmetric_shear_conjugation fun z => by
      obtain ⟨c, ν, m, q⟩ := hM z
      exact hg c ν _ (fun a => hj ⟨_, m a⟩) q
  have hom := ((o.exists_ratio_generators s N d).2 E F exists_iterate_stable_prime_subset.multiadditive_extension).1
  have tm : ∀ φ : E →+* Ω, eval_eq_zero_of_aeval_eq_zero_of_indep φ (exists_ratio_generators d F) = exists_ratio_generators d (map φ F) := fun φ => by
    obtain ⟨ε, -, hε⟩ := (o.exists_ratio_generators s N d).1
    refine funext fun β => MvPolynomial.ext _ _ fun α => ?_
    rw [hε, eval_eq_zero_of_aeval_eq_zero_of_indep, coeff_map, coeff_map, hε]
  obtain ⟨D1, p1⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ i' exists_congruent_lift_of_small_coordinates li
  obtain ⟨D2, p2⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ j' exists_congruent_lift_of_small_coordinates euler_derivation_extension
  rw [tm] at p1 p2
  obtain ⟨δ, hδ⟩ := (o.smooth_hypersurface_condition_1 L Ω).2.1 1 (fun _ => j (algebraMap E L w)) (algebraicIndependent_unique_type_iff.2 t)
  have bounded_polynomial_projection : ∀ (φ : E →+* Ω) α, (derive_matrix_polynomial (δ 0) (map φ F)).coeff α = δ 0 (φ (F.coeff α)) := fun φ α => by
    obtain ⟨-, -, -, -, -, -, -, -, -, m⟩ := o.matrix_action_on_polynomial s N Ω (map φ F)
    rw [(m L (δ 0)).1, coeff_map]
  obtain ⟨Y, hY⟩ := germ_rigidity_of_local_constancy s N n d a b L Ω R' _ _ l l S S _ _ D1 D2 (δ 0) a0 exi_122 (((o.finite_field_condition_2 s N n d a b E F).2 Ω _).2 exists_iterate_stable_prime_subset)
    (((o.finite_field_condition_2 s N n d a b E F).2 Ω _).2 exists_iterate_stable_prime_subset) p1 p2 (MvPolynomial.ext _ _ fun α => (bounded_polynomial_projection _ α).trans ((δ 0).map_algebraMap _))
  letI : Algebra E Ω := (j.comp (algebraMap E L)).toAlgebra
  refine one_ne_zero ((hδ 0 0).symm.trans ((Module.forall_dual_apply_eq_zero_iff E _).1 fun f => ?_))
  obtain ⟨D', hD⟩ := exists_prime_le_of_derivative_det_not_mem (k := Alg_100) (E := E) (δ 0) (fun c => by
    show δ 0 (j (algebraMap E L (algebraMap Alg_100 E c))) = 0
    rw [← IsScalarTower.algebraMap_apply, show j (algebraMap Alg_100 L c) = algebraMap L Ω (algebraMap Alg_100 L c) from hj ⟨_, (UniformBounds_1.Φ Alg_100 ψ ι).algebraMap_mem c⟩,
      Derivation.map_algebraMap]) f
  have z := dyadic_quadratic_valuation_bound D' (Y.map f) (MvPolynomial.ext _ _ fun α => by
    obtain ⟨-, -, -, -, -, m1, dot_product_singleton_words, -, -, ad_cube_apply_eq_ad_apply⟩ := o.matrix_action_on_polynomial s N E F
    obtain ⟨-, -, -, -, -, -, number_field_polynomial_data_2, -⟩ := o.matrix_action_on_polynomial s N Ω (map (j.comp (algebraMap E L)) F)
    have c := bounded_polynomial_projection (j.comp (algebraMap E L)) α
    rw [hY, number_field_polynomial_data_2 Y (fun _ => α) (l, l), (m1 Ω _).2.2.1] at c
    rw [(ad_cube_apply_eq_ad_apply Alg_100 D').1, dot_product_singleton_words (Y.map f) (fun _ => α) (l, l), hD]
    refine (congrArg f c.symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul f _ (Y q.1 q.2))
  exact (hD w).symm.trans (by rw [z]; rfl)
