import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

theorem polynomial_absolute_value_bound_12 : absolute_height_restriction := by
  intro h_loc_8440 local_measure_eq F K _ _ _ _ _ _ n C X Y g ν l hX hY hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨hc0, hD, hw⟩ := (local_measure_eq K X).2.2 Y
  have hcR : C.cartier_image_condition F (Y.D X.x) := fun γ hγ => by rw [(h_loc_8440 F K n C).1 Y hY γ X.x, hX γ hγ]
  refine ⟨fun w j => G w j * Y.D X.x ^ w, T, fun w exists_norm_reduction => ⟨(hw w).2.2 _ (G w) (h1 w exists_norm_reduction).1, fun j γ hγ => by
    rw [map_mul, map_pow, (h1 w exists_norm_reduction).2 j γ hγ, hcR γ hγ]⟩, fun v wed_100 => ?_⟩
  obtain ⟨hA, hB⟩ := h2 v wed_100
  refine ⟨fun w exists_norm_reduction a U ha harnack_imaginary_part => ?_, fun V hV => ?_⟩
  · obtain ⟨V, hV, hU⟩ := hA w exists_norm_reduction a U ha harnack_imaginary_part
    refine ⟨V, hV, fun u hu => ?_⟩
    have hs : ∑ j, a j • (G w j * Y.D X.x ^ w) = (∑ j, a j • G w j) * Y.D X.x ^ w := by
      rw [Finset.sum_mul]; congr 1; funext j; rw [smul_mul_assoc]
    have e : (Y.D u / u) ^ w / ∑ j, a j • (G w j * Y.D X.x ^ w) = (X.D u / u) ^ w / ∑ j, a j • G w j := by
      rw [hD u, hs, mul_div_assoc, mul_pow, mul_comm (Y.D X.x ^ w),
        mul_div_mul_right _ _ (pow_ne_zero w hc0)]
    rw [e]; exact hU u hu
  · obtain ⟨θ, h_ne_zero_1249, h_mem_679, h_le_5313, h_mem_1135⟩ := hB V hV
    have coefficient_norm_4 := (hw 1).2.1 _ θ h_mem_679
    rw [pow_one] at coefficient_norm_4
    refine ⟨θ * Y.D X.x, mul_ne_zero h_ne_zero_1249 hc0, coefficient_norm_4, fun w exists_norm_reduction j => ?_, fun hT => ?_⟩
    · rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact h_le_5313 w exists_norm_reduction j
    · obtain ⟨h3, h4⟩ := h_mem_1135 hT
      refine ⟨fun w exists_norm_reduction j => ?_, fun j hj => (hw 2).2.1 _ _ (h4 j hj)⟩
      rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact h3 w exists_norm_reduction j

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
