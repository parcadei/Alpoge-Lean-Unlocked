import P.RadicalModuleHypotheses_M20782
import P.RowDependenceOrExistsInvertibleMinor_M81334

set_option autoImplicit false
namespace ProjectiveVarieties_1
open MvPolynomial IsLocalRing

theorem valuation_field_of_radical_module : RadicalModuleHypotheses → iterated_derivative_bound_matrix_action := by
  intro exists_map_of_projective_relations s N c d L _ O F g m hg ⟨F₀, e, r, I, u⟩
  subst e
  obtain ⟨g₀, e⟩ := analytic_section_polynomial_bound.lift O g hg
  have exists_subst_hom_preserving_constant := exists_map_of_projective_relations.matrix_action_on_polynomial
  have m₀ : matrix_polynomial_degree_bound d F₀ := (support_map_of_injective F₀ O.subtype_injective).ge.trans m
  refine ⟨matrix_action_on_polynomial g₀.val F₀, by rw [((exists_subst_hom_preserving_constant s N O F₀).2.2.2.2.2.1 L _).1, e], (exists_map_of_projective_relations.smooth N c O _ _ _ _ g₀ ?_).1 r, ?_⟩
  · rw [← (exists_map_of_projective_relations.move N O ⊥ g₀).2.2.2.2.1]
    exact (Submodule.span_span_of_tower O _ _).symm.trans ((congrArg (fun V : Submodule O (is_polynomial_map N O) => Submodule.span (is_polynomial_map N O) (V : Set (is_polynomial_map N O)))
      (((exists_map_of_projective_relations.exists_ratio_generators s N d).2 O F₀ m₀).2.1 g₀)).trans (Submodule.span_span_of_tower O _ _))
  have dt : ∀ I (H : matrix_coordinate_polynomial s N O), (weighted_partial_coeff_matrix I (map (residue O) H)).det ≠ 0 ↔ IsUnit (weighted_partial_coeff_matrix I H).det := fun I H => by
    rw [((exists_subst_hom_preserving_constant s N O H).2.2.2.2.2.1 _ _).2.2.1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, residue_ne_zero_iff_isUnit]
  have e' : map (residue O) (matrix_action_on_polynomial g₀.val F₀) = matrix_action_on_polynomial (Matrix.GeneralLinearGroup.map (residue O) g₀).val (map (residue O) F₀) :=
    ((exists_subst_hom_preserving_constant s N O F₀).2.2.2.2.2.1 _ _).1 _
  simp only [← dt] at u ⊢
  rw [e']
  generalize Matrix.GeneralLinearGroup.map (residue O) g₀ = h
  generalize map (residue O) F₀ = H at u
  have z0 : ∀ α, (0 : matrix_coordinate_polynomial s N (ResidueField O)).coeff α = 0 := fun _ => by simp
  refine analytic_section_polynomial_bound.row_100 (fun α r => weighted_partial_coeff_matrix (fun _ => α) (matrix_action_on_polynomial h.val H) r r) fun y hy => _root_.funext fun q => ?_
  have a : transform_matrix_polynomial (Matrix.of fun i j => y (i, j)) (matrix_action_on_polynomial h.val H) = 0 := MvPolynomial.ext _ _ fun α =>
    (((exists_subst_hom_preserving_constant s N _ (matrix_action_on_polynomial h.val H)).2.2.2.2.2.2.1 _ (fun _ => α) q).trans (hy α)).trans (z0 α).symm
  have b := congrArg (matrix_action_on_polynomial (h⁻¹).val) a
  rw [(exists_subst_hom_preserving_constant s N _ H).2.2.2.2.2.2.2.1, (exists_subst_hom_preserving_constant s N _ _).2.1, h.mul_inv, (exists_subst_hom_preserving_constant s N _ _).1, show matrix_action_on_polynomial (h⁻¹).val (0 : matrix_coordinate_polynomial s N (ResidueField O)) = 0 from map_zero _] at b
  have t := Matrix.eq_zero_of_mulVec_eq_zero u (v := fun r => (h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val) r.1 r.2)
    (_root_.funext fun p => ((exists_subst_hom_preserving_constant s N _ H).2.2.2.2.2.2.1 _ I p).symm.trans (by rw [b]; exact z0 _))
  have t' : h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val = 0 := Matrix.ext fun i j => congrFun t (i, j)
  rw [Units.mul_left_eq_zero, Units.mul_right_eq_zero] at t'
  exact congrFun (congrFun t' q.1) q.2

end ProjectiveVarieties_1
