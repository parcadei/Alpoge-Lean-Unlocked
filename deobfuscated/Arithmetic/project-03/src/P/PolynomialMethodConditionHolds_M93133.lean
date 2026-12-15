module
public import P.LocalDivisorSpaces_M06901

public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 valuation_level_condition

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] {y : ι → K}

private theorem coordinate_unit_ratio_eq_div (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    (((coordinate_ratio_unit B hy o a * (coordinate_ratio_unit B hy o c)⁻¹ : (witt_transform_of_linear_independent B y)ˣ) : witt_transform_of_linear_independent B y) : K) =
      y a / y c :=
  div_mul_div_cancel₀ (hy o)

private theorem chart_eq_witt_image (hy : ∀ a, y a ≠ 0) (o c : ι) :
    (coordinate_subalgebra B (coordinate_ratio_unit B hy o) c).map (witt_transform_of_linear_independent B y).val = exists_chart_for_parameter_fiber B y c := by
  rw [coordinate_subalgebra, AlgHom.map_adjoin, ← Set.range_comp, exists_chart_for_parameter_fiber]
  congr 1
  exact congrArg Set.range (funext fun a => coordinate_unit_ratio_eq_div hy o a c)

theorem polynomial_method_condition_holds : polynomial_method_condition_2 := by
  intro B K ι _ _ _ y hy o
  have hinj : Function.Injective (witt_transform_of_linear_independent B y).val := Subtype.val_injective
  refine ⟨fun c v => ?_, ?_, fun c hc => ?_⟩
  · rw [← chart_eq_witt_image hy o c, Subalgebra.mem_map]
    exact ⟨fun wed_100 => ⟨v, wed_100, rfl⟩, fun ⟨w, hw, hwv⟩ => hinj hwv ▸ hw⟩
  · refine Subalgebra.map_injective hinj ?_
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
    refine le_antisymm (Algebra.adjoin_le fun _ ⟨v, _, wed_100⟩ => wed_100 ▸ v.2) (Algebra.adjoin_le ?_)
    rintro _ ⟨⟨a, c⟩, rfl⟩
    simp only [SetLike.mem_coe]
    rw [← coordinate_unit_ratio_eq_div (B := B) hy o a c]
    exact mul_mem (Algebra.subset_adjoin ⟨_, .inl ⟨a, rfl⟩, rfl⟩)
      (Algebra.subset_adjoin ⟨_, .inr ⟨c, rfl⟩, rfl⟩)
  · exact Algebra.FormallySmooth.of_equiv
      ((Subalgebra.equivMapOfInjective _ _ hinj).trans
        (Subalgebra.equivOfEq _ _ (chart_eq_witt_image hy o c))).symm

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
