module
public import P.LeFirstIterateOfLeFour_M35415

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 RelativeNumberFields

theorem intermediate_field_product_estimate : relative_height_bound_condition := by
  intro hV G G' hL F K _ _ _ _ P t y D g H hM hD hP h_loc_14008
  obtain ⟨hG, hGG'⟩ := hL
  have mono : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    ((polynomial_presentation_property G hG).2.2.2.1 i 99 g g hi le_rfl).trans (hGG' g)
  have right_monomial_series : ∀ i, i ≤ 99 → (G^[i] g : ℝ) ≤ G' g := fun i hi => by exact_mod_cast mono i hi
  have hH : 0 ≤ H := (coeff_height_le_binary_height P 0 0).1.trans h_loc_14008
  refine ⟨(exceptional_places_encard_le hV hG hM hP hD).trans (by exact_mod_cast mono 6 (by norm_num)), ?_⟩
  intro a b ha hb
  refine ⟨fun f hf => ?_, fun ha0 => ?_, fun h_loc_21159 => ?_⟩
  · rcases hf with rfl | rfl | rfl | rfl
    · exact submodule_limit_model_mono_1 (submodule_limit_model_add hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact submodule_limit_model_mono_1 (submodule_limit_model_mul hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact submodule_limit_model_mono_1 (submodule_limit_model_inv_1 hG hM hP h_loc_14008 ha) (mono 4 (by norm_num))
        (by gcongr; simpa using mono 4 (by norm_num))
    · exact submodule_limit_model_mono_1 (limit_model_normalized_derivation hG hM hP h_loc_14008 hD ha) (mono 12 (by norm_num))
        (by gcongr; simpa using mono 12 (by norm_num))
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((point_value_bound hV hG hM hP h_loc_14008 ha ha0).trans (by exact_mod_cast mono 6 (by norm_num)))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      have : 0 ≤ 1 + H + ht (value_1 O t) + ht (value_1 O y) := by
        have := abc_height_nonneg (value_1 O t); have := abc_height_nonneg (value_1 O y); linarith
      exact mul_le_mul_of_nonneg_right (right_monomial_series 6 (by norm_num)) this
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((limit_model_derivation_bound hV hG hM hP h_loc_14008 ha hb h_loc_21159).trans (by exact_mod_cast mono 20 (by norm_num)))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    have : 0 ≤ 1 + H + ht (value_1 O a) := by have := abc_height_nonneg (value_1 O a); linarith
    exact mul_le_mul_of_nonneg_right (right_monomial_series 20 (by norm_num)) this

end Corollaries_1.Curves_1
