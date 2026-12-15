module
public import P.NonzeroCoeffVanishingCriterion_M13269

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Fintype (card)

theorem absolute_value_bound_of_degree_bounds (frame : support_cardinality_bound_1) (types : coordinate_projection_bound) (witt_transform_of_linear_independent : coefficient_bound_7)
    (h_arg_11056 : nonzero_coeff_vanishing_criterion) (push : total_degree_bound) (deg_101 : degree_and_log_size_parameter_bounds) : specialization_condition_2 := by
  intro arithmetic_polynomial_condition_holds_15 h_arg_2186 h_arg_3679 polynomial_family_valid dependent 𝒢 a X L J ι κ β _ _ _ _ f v u ha hle_126
    h_loc_13319 hbasis h_loc_5765 hind h_loc_4271
  obtain ⟨hs, h_ne_zero_72, h_lt_325, hX, m, h_le_2507, h_loc_23171⟩ := hle_126
  obtain ⟨h1, h2, h3, h4, h5⟩ := deg_101 a L m X J ha h_ne_zero_72 hX h_le_2507
  have blo_104 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))) h_le_2507
  have ready : 𝒢.ArithmeticScaleConditions a X L 2 :=
    ((((h_arg_3679 ℚ 𝒢 a X L).2.2.2.2.2.2 (submodule_dimension_bound_of_span a 9 * L) J ⟨hs, h_ne_zero_72, h_lt_325, hX, m, h_le_2507, h_loc_23171⟩).2
      a L (submodule_dimension_bound_of_span a 9 * L) hs h_ne_zero_72 h_lt_325).2.1 2) (by omega)
  obtain ⟨I, P, hI, dif_105, hme_109, hP⟩ :=
    frame h_arg_3679 polynomial_family_valid dependent 𝒢 a X L ι κ β f v u ready h_loc_13319.1 hbasis h_loc_5765 hind
  have hβ : card β ≤ a := le_trans (Fintype.card_le_of_injective I hI) h_loc_13319.1.1
  obtain ⟨H, h_ne_zero_173, h_arg_5562, h_arg_8958⟩ := witt_transform_of_linear_independent arithmetic_polynomial_condition_holds_15 h_arg_2186 types a X (L + submodule_dimension_bound_of_span a 2)
    (2 * (m + 1) * size (One.polynomial_degree_bound_3 (2 * a + 1) a (L + submodule_dimension_bound_of_span a 2) + submodule_dimension_bound_of_span a 1)) J ι β
    (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor u f) I P ha h3 h_loc_13319.1.1 hX blo_104 (fun l => (h_loc_13319.1.2 l).2)
    h_loc_13319.2 hI dif_105 hP h4 h_loc_4271
  obtain ⟨p, hp0, h_arg_7638, h_loc_10117⟩ := push h_arg_3679 h_arg_11056 𝒢 a X L
    (One.polynomial_degree_bound_3 (2 * a + 1) a (L + submodule_dimension_bound_of_span a 2)) (submodule_dimension_bound_of_span a 9 * L) m J β (f ∘ I) H hs hβ h_ne_zero_72
    (by omega) h1 hX (fun b => (h_loc_13319.1.2 (I b)).1) hme_109 h_ne_zero_173 h_arg_5562 h_arg_8958 h5
  exact h_loc_23171 p hp0 h_arg_7638 h_loc_10117

end w_arith.V.number_field_polynomial_2
