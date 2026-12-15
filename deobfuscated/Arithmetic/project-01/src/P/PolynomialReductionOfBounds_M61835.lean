import P.SplitSystemBounds_M61294

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 PolynomialSubstitution_12

theorem polynomial_reduction_of_bounds (hcard : split_system_polynomial_image_condition) (hfb : bounded_mul_prod_pow_sub)
    (valuation_polynomial_data : quadratic_polynomial_bound) (hdb : polynomial_divisibility_condition_2) (hln : auxiliary_complexity_bounds)
    (uniform_point_valuation_bound : split_indexed_coordinate_poly_bound) (hgn : coordinate_poly_bound_of_split_system) (computability_principle_3 : coordinate_complexity_bound) (h_loc_19195 : substitution_and_option_coordinate_bounds)
    (hfe : multivariate_polynomial_condition_21) (hfr : split_system_coefficient_condition) (h_le_7686 : univariate_reduction_1) (twisted_real_part_cosine_bound : univariate_specialization_condition)
    (hul : auxiliary_scalar_identities) (huf : weighted_row_factorization) (h_loc_1141 : polynomial_composition_condition_2)
    (h_ne_zero_489 : specialization_preserves_constraints) (h_loc_5603 : weighted_level_bounded_degree_representation) (h_loc_23147 : scaled_coordinate_evaluation) (hfp : filtered_witt_construction_satisfies_predicate)
    (hfd : subst_eval_nonvanishing_condition) (hfl : normalized_evaluation_identities) (hfc : variable_substitution_eval_div_eq_coordinate) : absolute_value_condition_of_height_conjecture := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have h_loc_4613 : split_system_bounds D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, h_loc_19293⟩ := hdb hL hfb valuation_polynomial_data s r D W T θ e t g φ P 𝓛 h_loc_4613
  obtain ⟨-, -, hu, wed_100, h_loc_16003, h_loc_1568, hloc, hinv, product_index_transfer⟩ := hln hL s r D W T θ e t g φ P 𝓛 h_loc_4613
  obtain ⟨h_loc_576, h_loc_4271⟩ := h_loc_19195 s r D W T θ e t g φ P 𝓛 h_loc_19293 hu wed_100 h_loc_16003 h_loc_1568 hloc hinv product_index_transfer
    (uniform_point_valuation_bound hL s r D W T θ e t g φ P 𝓛 h_loc_4613) (hgn hL s r D W T θ e t g φ P 𝓛 h_loc_4613)
  refine ⟨polynomial_index_family s r φ, inferInstance, finite_family_of_curried_bounds P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => h_loc_576 _ _ _, fun j f => h_loc_4271 _ _, computability_principle_3 hL s r D W T θ e t g φ P 𝓛 h_loc_4613⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 h_loc_4613 R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 h_loc_4613 R c x E hE
    have h_loc_9990 := h_loc_1141 hfe s r D W T θ e t g φ P 𝓛 h_loc_4613 R c x E hE
    have hu' := h_ne_zero_489 hfe hfr h_le_7686 s r D W T θ e t g φ P 𝓛 h_loc_4613 h_loc_19293 R c x E hE
    refine ⟨weighted_level_of_coordinates P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        h_loc_9990 f j⟩⟩⟩, hu'.1, hu'.2,
      h_loc_5603 hfe s r D W T θ e t g φ P 𝓛 h_loc_4613 h_loc_19293 h_loc_576 R c x E hE,
      h_loc_23147 hfe s r D W T θ e t g φ P 𝓛 h_loc_4613 R c x E hE,
      twisted_real_part_cosine_bound s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU blo_104 hE
    have hδ := hfd hfr h_le_7686 s r D W T θ e t g φ P 𝓛 h_loc_4613 F c z hU blo_104
    have h_loc_12753 := hfl hfe hfr h_le_7686 hfd s r D W T θ e t g φ P 𝓛 h_loc_4613 F c z hF hU blo_104
    have hcol := hfc hfe hfr h_le_7686 hfd s r D W T θ e t g φ P 𝓛 h_loc_4613 F c z hF hU blo_104
    refine ⟨filtered_witt_construction z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(h_loc_12753 (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (twisted_real_part_cosine_bound s r φ F 𝓛 c (filtered_witt_construction z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (h_loc_12753 (j.getD 0) f).1 o
      · exact (h_loc_12753 (j.getD 0) f).2.1 l
      · exact (h_loc_12753 (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (h_loc_12753 (j.getD 0) f).2.2.2.1 o
    · simp [exists_geometric_bound_of_generators, filtered_witt_construction, eval_nested_mv_polynomial]
    · simp [distance_sq_extrapolation_bound, filtered_witt_construction, eval_nested_mv_polynomial]

end w_arith.FixedDegree_1
