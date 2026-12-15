module

public import P.FiniteFieldConditionOfPolynomialData_M50270

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (T : Type) [CommRing T] [Algebra B T]

private theorem adjoin_chart_coordinates_eq_top (y : ι → K) (o : ι) :
    Algebra.adjoin B (Set.range fun a => (⟨y a / y o, div_coordinate_mem_chart_1 y a o⟩ : exists_chart_for_parameter_fiber B y o)) = ⊤ := by
  apply Subalgebra.map_injective (f := (exists_chart_for_parameter_fiber B y o).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
  rfl

private theorem normalized_coordinate_self {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    tensor_coordinate_unit_1 B T hy o o = 1 := by
  have h : coordinate_ratio_unit B hy o o = 1 := Units.ext (Subtype.ext (div_self (hy o)))
  simp [tensor_coordinate_unit_1, h]

private theorem range_eq_coordinate_subalgebra {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    (Algebra.TensorProduct.map (AlgHom.id T T) (chart_base_change B y o)).range =
      coordinate_subalgebra T (tensor_coordinate_unit_1 B T hy o) o := by
  rw [← Algebra.map_top,
    ← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := T) _ (adjoin_chart_coordinates_eq_top y o),
    AlgHom.map_adjoin, Set.image_image, ← Set.range_comp, coordinate_subalgebra, normalized_coordinate_self, inv_one]
  congr 2
  funext a
  simp only [mul_one]
  rfl

theorem polynomial_coordinate_space_holds : polynomial_chart_coordinate_space := by
  intro B K ι T A _ _ _ _ _ _ y hy o x e hc he
  let _ := x.toAlgebra
  let _ : Algebra B A := (x.comp (algebraMap B T)).toAlgebra
  have : IsScalarTower B T A := IsScalarTower.of_algebraMap_eq' rfl
  let g : exists_chart_for_parameter_fiber B y o →ₐ[B] A := { e with commutes' := he }
  let f := (AlgHom.liftEquiv B T (exists_chart_for_parameter_fiber B y o) A g).comp
    ((AlgEquiv.ofInjective _ (hc o)).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (range_eq_coordinate_subalgebra T hy o).symm).toAlgHom)
  exact ⟨f.toRingHom, f.commutes⟩

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
