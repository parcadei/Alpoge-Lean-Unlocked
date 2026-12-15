import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace core_hypothesis_holds_4

variable {F E : Type} [Field F] [Field E] [Algebra F base_field] [Algebra E base_field]

def exists_independent_subfamily_span_eq (hFE : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E) (a : F) : E := (hFE _ ⟨a, rfl⟩ : GeneratedFunctionAlgebra E (up a)).choose

theorem algebra_map_extension_eq (hFE : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E) (a : F) :
    algebraMap E base_field (exists_independent_subfamily_span_eq hFE a) = algebraMap F base_field a :=
  (hFE _ ⟨a, rfl⟩ : GeneratedFunctionAlgebra E (up a)).choose_spec

def exists_map_of_aeval_eq_zero_iff (hFE : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E) : F →+* E where
  toFun := exists_independent_subfamily_span_eq hFE
  map_one' := (algebraMap E base_field).injective (by rw [algebra_map_extension_eq, map_one, map_one])
  map_mul' a b := (algebraMap E base_field).injective (by
    rw [map_mul, algebra_map_extension_eq, algebra_map_extension_eq, algebra_map_extension_eq, map_mul])
  map_zero' := (algebraMap E base_field).injective (by rw [algebra_map_extension_eq, map_zero, map_zero])
  map_add' a b := (algebraMap E base_field).injective (by
    rw [map_add, algebra_map_extension_eq, algebra_map_extension_eq, algebra_map_extension_eq, map_add])

theorem map_initial_term (hFE : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E) (a : F) : up (exists_map_of_aeval_eq_zero_iff hFE a) = up a := algebra_map_extension_eq hFE a

end core_hypothesis_holds_4

theorem core_hypothesis_holds_4 : admissibility_hypothesis := by
  intro h_loc_18551 hPL h_arg_5375 h_loc_8922 h_arg_3723 N₀ g ε hε
  obtain ⟨A, hA⟩ := h_arg_5375 N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, ?_⟩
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

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
