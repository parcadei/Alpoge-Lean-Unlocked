import P.FieldValuedPointCoordinateCondition_M08415

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion MvPolynomial

private theorem map_witt_component_transform {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p] (f : S →+* S') (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (witt_component_transform p i ξ) = witt_component_transform p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, witt_component_transform, witt_component_transform, witt_frobenius_iterate_coeff, witt_frobenius_iterate_coeff, map_pow,
    WittVector.map_coeff]

theorem prime_finset_of_fintype (h : polynomial_atlas_condition_14) : gen_residue_character_eq_eval_prod := by
  intro p _ ι _ _ dep c K _ _ A _ _ ν M hc hν hM y
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  simp only [map_prod, h p dep c A hp]
  rw [← relation_term_prod_reindex (fun l i => witt_coordinate_eval_1 c (dep l) (witt_component_transform p i (WittCoordinateLift.map (algebraMap K A) y l)) (ν l i))
    (fun l i hi => by rw [hν l i hi, witt_coordinate_eval_zero_2 hc]) hM, residue_character, map_prod]
  refine Finset.prod_congr rfl fun β _ => (map_witt_coordinate_eval_1 c _ (gen dep K ν : Pol_101 K dep →+* A) _ _).trans ?_
  have hC : ((gen dep K ν : Pol_101 K dep →+* A).comp (C : K →+* Pol_101 K dep)) = algebraMap K A :=
    RingHom.ext fun a => aeval_C _ a
  have hm : ∀ ξ : WittVector p K, WittVector.map (gen dep K ν : Pol_101 K dep →+* A) (WittVector.map C ξ) =
      WittVector.map (algebraMap K A) ξ := fun ξ => by
    ext k
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, ← hC, RingHom.comp_apply]
  rw [hm, map_witt_component_transform, RingHom.coe_coe, gen_variable_apply]
  rfl

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
