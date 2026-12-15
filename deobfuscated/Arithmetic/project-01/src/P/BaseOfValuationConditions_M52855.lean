import P.RadicalModuleHypotheses_M20782
import P.ExistsSpanningFamiliesOfPowerBound_M55792

set_option autoImplicit false
namespace ProjectiveVarieties_1
open MvPolynomial

theorem base_of_valuation_conditions : RadicalModuleHypotheses → SmoothHypersurfaces_1.valuation_comparison_condition_8 → intermediate_valuation_condition_1 → valued_field_extension_condition_3 → Base := by
  intro exists_map_of_projective_relations aev_100 matrix_transform_bound_mono_1 sl s N c d k K _ _ _ _ F hF
  have exists_subst_hom_preserving_constant := exists_map_of_projective_relations.matrix_action_on_polynomial
  obtain ⟨g, I, hg⟩ := matrix_transform_bound_mono_1 s N c d k (AlgebraicClosure K) ⊤ (map (algebraMap K _) F) (fun _ => ValuationSubring.mem_top _) hF
  clear hF
  have hfix : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (map (algebraMap K (AlgebraicClosure K)) F) =
        map (algebraMap K (AlgebraicClosure K)) F := fun σ => by
    rw [map_map]
    congr 2
    ext x
    exact σ.commutes x
  generalize map (algebraMap K (AlgebraicClosure K)) F = F' at hg hfix ⊢
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ (D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K)) α,
      (derive_matrix_polynomial D (matrix_action_on_polynomial g.val F')).coeff α = D ((matrix_action_on_polynomial g.val F').coeff α) :=
    fun D => ((exists_subst_hom_preserving_constant s N _ (matrix_action_on_polynomial g.val F')).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨p, τ, h1, h2⟩ := SmoothHypersurfaces_1.differential_field_condition_1.derivation_vanishes_on_generated_field (k := k) (K := K) (L := AlgebraicClosure K)
    (fun D y hy => ((aev_100 k _).1 _ y).1 hy D fun _ hs => hs) (matrix_action_on_polynomial g.val F').support
    (fun α => (matrix_action_on_polynomial g.val F').coeff α) (fun D hD α _ σ => by
      have e : matrix_action_on_polynomial (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g).val
          (matrix_action_on_polynomial g.val F') = map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (matrix_action_on_polynomial g.val F') := by
        rw [(exists_subst_hom_preserving_constant s N _ F').2.1, ← Units.val_mul, mul_inv_cancel_left, ((exists_subst_hom_preserving_constant s N _ F').2.2.2.2.2.1 _ _).1, hfix]
        rfl
      have exists_bounded_automorphy_factor_1 : integral_substitution_with_unit_det k ⊤ (matrix_action_on_polynomial g.val F')
          (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g) I := by
        refine ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, fun q => ?_, ?_⟩
        · obtain ⟨a, ha⟩ := hg.2.1 q
          refine ⟨a, ?_⟩
          rw [e, coeff_map, ← ha, IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
          exact (σ.commutes _).symm
        · rw [e, ((exists_subst_hom_preserving_constant s N _ (matrix_action_on_polynomial g.val F')).2.2.2.2.2.1 _ _).2.2.1]
          apply SmoothHypersurfaces_1.differential_field_condition_1.top_valuation_eq_one
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, _root_.map_ne_zero]
          intro h0
          have h3 := hg.2.2
          rw [h0, map_zero] at h3
          exact zero_ne_one h3
      obtain ⟨c, -, hc⟩ := (sl s N k _ ⊤ _ _ I exists_bounded_automorphy_factor_1 fun _ => ValuationSubring.mem_top _).1 α
      have h4 := hc D
      rw [e, coeff_map] at h4
      refine Eq.trans h4 (Finset.sum_eq_zero fun β hβ => ?_)
      rw [hD β hβ, mul_zero])
  have z : ∀ α, (0 : matrix_coordinate_polynomial s N (AlgebraicClosure K)).coeff α = 0 := fun _ => by simp
  refine ⟨p, τ, g, I, h1, hg, fun D => (h2 D).trans ⟨fun h => ?_, fun h α _ => ?_⟩⟩
  · refine MvPolynomial.ext _ _ fun α => (co_mul_vec_eq_map_of_real_mul_vec D α).trans (Eq.trans ?_ (z α).symm)
    by_cases hα : α ∈ (matrix_action_on_polynomial g.val F').support
    · exact h α hα
    · rw [notMem_support_iff.1 hα, map_zero]
  · rw [← co_mul_vec_eq_map_of_real_mul_vec, h, z]

end ProjectiveVarieties_1
