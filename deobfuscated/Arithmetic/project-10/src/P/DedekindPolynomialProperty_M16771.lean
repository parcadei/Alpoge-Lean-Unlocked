module
public import P.UniformBoxBounds_M87300

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open FieldExtensionData

private lemma field_extension_of_absolute_value (ext : absolute_value_valuation_condition_1) : arithmetic_field_extension_condition := by
  intro K _ _ κ s T D hT hD E hE
  have h := ext K κ K (Fin s) T hT (E - ∑ j, E (T j) • D j)
    (fun x hx => by simp [hE x hx, hD.1 _ x hx])
    (fun i => by simp [hD.2, Finset.sum_ite_eq'])
  exact sub_eq_zero.mp h

private lemma interfield_integral_of_extension (ext : absolute_value_valuation_condition_1) : derivation_commutes_with_field_embedding := by
  intro K₀ K _ _ _ _ j infinite_place_bounds_1 κ s T₀ D₀ D hT hj h_loc_8654 hD a x
  let _ : Algebra K₀ K := j.toAlgebra
  let d : Derivation ℚ K₀ K :=
    (D a).compAlgebraMap K₀ - (Algebra.linearMap K₀ K).compDer (D₀ a)
  have hd : ∀ y, d y = D a (j y) - j (D₀ a y) := fun y => rfl
  have h := ext K₀ infinite_place_bounds_1 K (Fin s) T₀ hT d
    (fun y hy => by rw [hd, hD.1 a _ (hj y hy), h_loc_8654.1 a y hy, map_zero, sub_zero])
    (fun i => by
      have h1 := hD.2 a i
      simp only [Function.comp_apply] at h1
      rw [hd, h1, h_loc_8654.2 a i]
      split_ifs <;> simp)
  have hx := congrArg (fun e : Derivation ℚ K₀ K => e x) h
  simp only [hd, Derivation.zero_apply] at hx
  exact (sub_eq_zero.mp hx).symm

theorem dedekind_polynomial_property_1 : field_extension_conditions_of_valuation := fun ext => ⟨field_extension_of_absolute_value ext, interfield_integral_of_extension ext⟩

end w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
