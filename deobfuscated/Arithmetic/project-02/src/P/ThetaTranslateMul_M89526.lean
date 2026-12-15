import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem theta_translate_mul (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52) {D E : CartierDivisor k F} {a b : F}
    (ha : a ∈ galois_double_theta_translate k D) (hb : b ∈ galois_double_theta_translate k E) : a * b ∈ galois_double_theta_translate k (D + E) := by
  rw [hI k F] at ha hb ⊢
  intro P
  rw [Finsupp.add_apply, neg_add]
  exact P.place_bound_const_mul hM (ha P) (hb P)

private noncomputable def theta_translate_pair_linear_map (B : CartierDivisor k F) (s t : F) : (galois_double_theta_translate k B × galois_double_theta_translate k B) →ₗ[k] F :=
  (LinearMap.mulLeft k s).comp ((galois_double_theta_translate k B).subtype.comp (LinearMap.fst k _ _)) +
    (LinearMap.mulLeft k t).comp ((galois_double_theta_translate k B).subtype.comp (LinearMap.snd k _ _))

omit [IsCurveFunctionField k F] in
private theorem linear_combination_apply (B : CartierDivisor k F) (s t : F) (p : galois_double_theta_translate k B × galois_double_theta_translate k B) :
    theta_translate_pair_linear_map B s t p = s * p.1 + t * p.2 := rfl

private noncomputable def pair_section_mul_linear_map (hI : intermediate_field_polynomial_property) (hM : intermediate_field_polynomial_condition_52) {A B : CartierDivisor k F} {s t : F}
    (hs : s ∈ galois_double_theta_translate k A) (ht : t ∈ galois_double_theta_translate k A) : galois_double_theta_translate k (B - A) →ₗ[k] galois_double_theta_translate k B × galois_double_theta_translate k B :=
  LinearMap.prod
    (LinearMap.codRestrict (galois_double_theta_translate k B) ((LinearMap.mulLeft k t).comp (galois_double_theta_translate k (B - A)).subtype)
      fun w => by
        have h := theta_translate_mul hI hM ht w.2
        rwa [add_sub_cancel] at h)
    (LinearMap.codRestrict (galois_double_theta_translate k B) (-(LinearMap.mulLeft k s).comp (galois_double_theta_translate k (B - A)).subtype)
      fun w => by
        have h := theta_translate_mul hI hM hs w.2
        rw [add_sub_cancel] at h
        exact neg_mem h)

private theorem curve_frame_comparison_at_places (hP : BoundedCurveFrames) (hL : riemann_roch_large_degree_formula) (hN : divisor_space_eq_bot_of_neg) (hI : intermediate_field_polynomial_property)
    (hF : polynomial_extension_condition_10) (hM : intermediate_field_polynomial_condition_52) {A B : CartierDivisor k F} {s t : F} (hs : s ∈ galois_double_theta_translate k A)
    (ht : t ∈ galois_double_theta_translate k A) (hs0 : s ≠ 0) (exc_101 : t ≠ 0)
    (hst : ∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le s + A P = 0 ∨ P.valuation_pow_degree_le_of_total_degree_le t + A P = 0)
    (exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 < (B - A).finrank_adjoin_le_card_of_galois_labels) :
    LinearMap.range (theta_translate_pair_linear_map B s t) = galois_double_theta_translate k (A + B) := by
  have := hF k F B
  have := hF k F (B - A)
  have := hF k F (A + B)
  have hA : 0 ≤ A.finrank_adjoin_le_card_of_galois_labels := by
    by_contra h
    have hbot := hN k F A (by omega)
    rw [hbot, Submodule.mem_bot] at hs
    exact hs0 hs
  have hBA := CartierDivisor.total_degree_aeval_le_of_affine_1 B A
  have hAB := CartierDivisor.support_partial_degree_add A B
  have h_le_1636 := hL k F B (by omega)
  have h_loc_1161 := hL k F (B - A) exists_weighted_homogeneous_monic_relation
  have h_loc_9249 := hL k F (A + B) (by omega)
  have hle : LinearMap.range (theta_translate_pair_linear_map B s t) ≤ galois_double_theta_translate k (A + B) := by
    rintro _ ⟨p, rfl⟩
    rw [linear_combination_apply]
    exact add_mem (theta_translate_mul hI hM hs p.1.2) (theta_translate_mul hI hM ht p.2.2)
  have exists_det_difference_representation : LinearMap.ker (theta_translate_pair_linear_map B s t) =
      LinearMap.range (pair_section_mul_linear_map (B := B) hI hM hs ht) := by
    ext p
    constructor
    · intro hp
      rw [LinearMap.mem_ker, linear_combination_apply] at hp
      obtain ⟨w, hw, h1, h2⟩ := hP k F A B s t p.1 p.2 hs ht hs0 exc_101 hst p.1.2 p.2.2 hp
      refine ⟨⟨w, hw⟩, ?_⟩
      ext
      · exact h1.symm
      · exact h2.symm
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker, linear_combination_apply]
      show s * (t * (w : F)) + t * (-(s * (w : F))) = 0
      ring
  have hinj : Function.Injective (pair_section_mul_linear_map (B := B) hI hM hs ht) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h := congrArg (fun p : galois_double_theta_translate k B × galois_double_theta_translate k B => (p.1 : F)) hw
    change t * (w : F) = 0 at h
    exact Subtype.ext ((mul_eq_zero.mp h).resolve_left exc_101)
  have hrn := LinearMap.finrank_range_add_finrank_ker (theta_translate_pair_linear_map B s t)
  rw [exists_det_difference_representation, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod] at hrn
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h_loc_19079 : (Module.finrank k (LinearMap.range (theta_translate_pair_linear_map B s t)) : ℤ) +
      Module.finrank k (galois_double_theta_translate k (B - A)) = Module.finrank k (galois_double_theta_translate k B) + Module.finrank k (galois_double_theta_translate k B) := by
    exact_mod_cast hrn
  have h : (Module.finrank k (LinearMap.range (theta_translate_pair_linear_map B s t)) : ℤ) =
      Module.finrank k (galois_double_theta_translate k (A + B)) := by omega
  exact_mod_cast h

theorem finsupp_submodule_valuation_bound : valuation_local_condition := by
  intro hP _ hL hN hI hF hM _ k F _ _ _ _ A B s t hs ht hs0 exc_101 hst exists_weighted_homogeneous_monic_relation f hf
  rw [← curve_frame_comparison_at_places hP hL hN hI hF hM hs ht hs0 exc_101 hst exists_weighted_homogeneous_monic_relation] at hf
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩

end w_arith.IntermediateFieldIndependence_2
