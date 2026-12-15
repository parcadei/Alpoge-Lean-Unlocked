import P.BihomogeneousAtlasHypotheses_M32477
import P.PolynomialCoordinateBound_M75287
import P.ExistsQuarticDuplicationMatrix_M24513
import P.ExistsQuarticDuplicationMatrix_M50513

set_option autoImplicit false
open MvPolynomial IsLocalRing

theorem ProjectiveVarieties_1.D.finite_indices_of_atlas_ideal : ProjectiveVarieties_1.D.BihomogeneousAtlasHypotheses → ProjectiveVarieties_1.D.homogeneous_representatives_mod_ideal → ProjectiveVarieties_1.D.system_label_condition → ProjectiveVarieties_1.D.polynomial_family_bound_of_fiberwise_presentation → ProjectiveVarieties_1.D.exists_exponential_integrability_bounds := by
  intro o matrix_reduction_of_auxiliary_bounds pr trace_mul_nilpotent_eq_zero N n d a b K _ _ O I m s q G hG rk product_coordinate_model_of_automorphic_norm
  have exists_subst_hom_preserving_constant := o.sat
  by_cases nN : n + 1 ≤ N
  swap
  · refine ⟨0, 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 h => (nN ?_).elim⟩
    obtain ⟨w, i, -⟩ := s.smooth k φ x x0 h
    simpa using i.fintype_card_le_finrank
  obtain ⟨-, p0, elimination_ideal, E, c⟩ := matrix_reduction_of_auxiliary_bounds N n d a b K O I m s
  refine local_section_differentiability_condition.exists_quartic_duplication_matrix p0 (fun f h => (exists_subst_hom_preserving_constant N _ _).1 (Ideal.mem_map_of_mem _ h)) (fun c l => ?_) c exists_subst_hom_preserving_constant o.gen o.cramer o.finite_field_condition_9 o.closure m
    (W.bounded_complex_curve_cover.is_term_prod_1 exists_subst_hom_preserving_constant m) elimination_ideal G hG nN product_coordinate_model_of_automorphic_norm rk (fun k _ φ => ?_) (fun k _ φ e γ ι κ μ l l' S S' => by rw [IntegralMatrixPolynomials_1.polynomial_coordinate_bound o.cramer]; rfl)
    fun k _ φ x x0 => ?_
  · rw [exi_118, Ideal.mem_comap, map_C, (residue_eq_zero_iff c).2 ((O.valuation_lt_one_iff c).2 l), C_0]
    exact zero_mem _
  · have evr_100 := fun J => ((exists_subst_hom_preserving_constant N O J).2.2.2.2.2.2 k φ).2.1
    obtain ⟨e, -, r, -⟩ := (o.gen N O _ G).2.2.2 k φ
    refine (trace_mul_nilpotent_eq_zero N n k _ ((I.comap (map O.subtype)).map (map φ)) (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) ⟨fun F _ ψ => ?_, fun F _ ψ x x0 h => ?_⟩
      (fun j => Ideal.mem_map_of_mem _ (product_coordinate_model_of_automorphic_norm.le ((exists_subst_hom_preserving_constant N O _).1 (Ideal.subset_span ⟨j, rfl⟩)))) ((r _).1 rk) fun F _ ψ x h => ?_).1
    · rw [Ideal.map_map, show (map ψ).comp (map φ) = map (ψ.comp φ) from RingHom.ext (map_map φ ψ)]
      exact s.integral F _
    · have h := (evr_100 _ F ψ x).1.1 ⟨x0, h⟩
      rw [(evr_100 _ F ψ x).2 h]
      exact s.smooth F _ x x0 h.2
    · rw [e] at h
      exact (evr_100 _ F ψ x).1.2 (product_coordinate_model_of_automorphic_norm ▸ ((exists_subst_hom_preserving_constant N O _).2.2.2.1 F _ x).1.2 ((evr_100 _ F ψ x).1.1 h))
  · obtain ⟨k', _, φ', x', x1, h⟩ := pr N O k φ x x0
    refine ⟨k', _, φ'.comp (residue O), x', x1, fun z => ⟨x1, fun f hf => (eval₂_map _ _ _ _).symm.trans ?_⟩, h⟩
    exact (((exists_subst_hom_preserving_constant N _ _).2.2.2.1 k' φ' x').1.2 ((((exists_subst_hom_preserving_constant N O _).2.2.2.2.2.2 _ (residue O)).2.1 k' φ' x').1.2 z)).2 _ hf
