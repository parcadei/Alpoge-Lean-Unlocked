import P.IsDedekindOrder_M64888
import P.Core_M11301

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.PrimeDegreeBounds

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial EffectiveForm_1
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

theorem finite_bound_of_germ_embedding (h_loc_18551 : SmoothCurve_1.curve_base_change_condition) (hPL : AbsoluteValueExtensionLaws) (h_arg_5375 : dedekind_model_condition) (h_loc_8922 : intermediate_field_valuation_condition_1)
    (h_arg_3723 : GermEmbedding) : dedekind_norm_condition_26 := by
  obtain ⟨c₁, t₁, h_arg_5375⟩ := h_arg_5375
  refine ⟨fun p => c₁ (p.1, (p.1 + 1) ^ 2, 1, p.2.1, p.2.2), by fun_prop, fun N₀ g ε hε => ?_⟩
  obtain ⟨A, e₁, hA⟩ := h_arg_5375 N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, e₁, ?_⟩
  clear e₁
  intro F K _ _ _ _ _ _ C j h_arg_12832 n P X s b V h_loc_22492 h_arg_12056 h_loc_19659 h hh
  obtain ⟨f, Z, hf, hlo_136, hV⟩ := h_loc_19659
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f h_arg_12056 hf hlo_136
  obtain ⟨E, _, _, _, hFE, h_loc_11651⟩ := (hPL.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := hPL.ext E
  obtain ⟨γ, γ', h_arg_12458, hei_109⟩ := hZ' E hFE (fun a ha => h_loc_11651 a (by simp [ha])) T
  have height_linear_forms_le := hV E T (fun a ha => h_loc_11651 a (by simp [ha]))
  let _ : Algebra F E := (core_hypothesis_holds_4.exists_map_of_aeval_eq_zero_iff hFE).toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := core_hypothesis_holds_4.map_initial_term hFE
  obtain ⟨⟨C', p, hp⟩, -⟩ := h_loc_18551 F E C
  obtain ⟨j', h_arg_11526, h_loc_8793⟩ := h_arg_3723 F K C j h_arg_12832 n P h_loc_22492 E C' p hcomp hp
  have hXE : P.cartier_image_condition E X.x := by
    intro σ hσ
    apply h_arg_12056.rat σ
    intro a
    obtain ⟨c, hc⟩ := hFE _ ⟨a, rfl⟩
    rw [← hc, hσ c]
  have hX : X.x ∈ Set.range j' := (h_loc_8793 _).1 hXE
  have hvol := (h_loc_8922 E K C' j' h_arg_11526 X 1 (finrank F E * h) hX one_pos).1 (hh E C' p hp)
  have h_loc_4613 : {y | P.cartier_image_condition E y} = Set.range j' := Set.ext h_loc_8793
  rw [h_loc_4613] at h_arg_12458
  have hle := hvol g f γ γ' h_arg_12458
  have hmul : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hpos : (0 : ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  have key : (finrank F E : ℝ) * (finrank ℚ F * V) ≤
      (finrank F E : ℝ) * (h + finrank ℚ F * (ε * ht b + A)) := by
    rw [hmul] at height_linear_forms_le hei_109
    nlinarith
  exact le_of_mul_le_mul_left key hpos

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem.PrimeDegreeBounds

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.ConePolynomialSystem

theorem number_field_integrality_condition_holds_1 : number_field_integrality_condition_30 := fun g l =>
  PrimeDegreeBounds.finite_bound_of_germ_embedding g.change g.place l (ring_property_of_valuation g.has_100 g.place g.scheme_absolute_value_data g.place_condition_1 g.exists_galois_extension_of_solution g.number_field_abs_value_condition_3 g.submodule_independence_1 g.finite_submodule_data
    g.number_field_extension_condition_157 (scheme_property_of_intermediate_field g.scheme_absolute_value_data)) (scheme_property_of_subfield g.scheme_absolute_value_data g.place)

end w_arith.EffectiveForm_1
