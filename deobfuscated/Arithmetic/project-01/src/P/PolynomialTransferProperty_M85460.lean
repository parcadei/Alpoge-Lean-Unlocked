import P.FiniteRelationWitnesses_M99403
import P.ExistsBoundedLocalIdealExpansion_M72673

set_option autoImplicit false
namespace SmoothHypersurfaces_1.EffectiveForm_1
open MvPolynomial

theorem polynomial_transfer_property : finite_relation_witness_surjectivity := by
  intro n d N A _
  refine ⟨fun y => ⟨exists_small_irreducible_factor_set_1.hom _, fun h k _ φ x _ hx => _root_.funext fun i => exists_small_irreducible_factor_set_1.exists_bounded_local_ideal_expansion φ x (h i) hx, fun B _ φ => ?_⟩, fun F G hF hG => ?_⟩
  · have e1 : weighted_eval_linear (φ ∘ y) = map φ (weighted_eval_linear y) := by
      simp only [weighted_eval_linear, map_sum, map_mul, map_prod, map_C, map_X, Function.comp_apply]
    have e2 : ∀ i j, witness_relation_polynomial (φ ∘ y) i j = map φ (witness_relation_polynomial y i j) := fun i j => by
      simp only [witness_relation_polynomial, map_sum, map_mul, map_prod, map_C, exists_small_irreducible_factor_set_1.opt, Function.comp_apply]
    have spe_100 : ∀ i, (X i ^ N = ∑ j, witness_relation_polynomial (φ ∘ y) i j * pderiv j (weighted_eval_linear (φ ∘ y))) ↔
        map φ (X i ^ N) = map φ (∑ j, witness_relation_polynomial y i j * pderiv j (weighted_eval_linear y)) := fun i => by
      simp only [e1, e2, map_sum, map_mul, map_pow, map_X, pderiv_map]
    exact ⟨e1, fun h i => (spe_100 i).2 (congrArg _ (h i)), fun hφ h i => map_injective φ hφ ((spe_100 i).1 (h i))⟩
  · obtain ⟨a, ha⟩ := exists_small_irreducible_factor_set_1.gram_form_eq_quadratic_of_sum hF
    choose b hb using fun i j => exists_small_irreducible_factor_set_1.map_pow_and_aeval_of_map_mul_right (hG i j)
    exact ⟨Sum.elim a fun q => b q.1.1 q.1.2 q.2, ha, _root_.funext fun i => _root_.funext fun j => hb i j⟩

end SmoothHypersurfaces_1.EffectiveForm_1
