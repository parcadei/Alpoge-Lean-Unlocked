import P.Core_M22239
import P.GenMemFiltration_M43717
import P.MatrixConditionOfEquivariantContractio_M69985
import P.ExistsIntermediateFieldWithIndepGenera_M82756
import P.ExistsIterateStablePrimeSubset_M33521
import P.CompareLocalMeasureProfiles_M71059
import P.IndexedClassPresentation_M68899

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem exists_odd_auxiliary_parameters (hN : finite_valuation_condition_26) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, polynomial_degree_bound_6 g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, h_loc_24669, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.homogeneous_derivation_estimate κ.coordinate_degree_card_pos
    κ.alpha_nonneg κ.alpha_le_one hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, h_loc_24669, h4.trans ?_⟩
  rw [exponent_vector_bound.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem theta_relations_of_base (hN : finite_valuation_condition_26) (hL : IterateUpperBound) (hS : zmod_finset_condition) (hF : prime_decomposition_condition) : local_bound_on_absolute_values := by
  intro g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := exists_odd_auxiliary_parameters hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have filtered_interpolant := fun (J m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun J m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (filtered_interpolant J m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C h_loc_8429
  obtain ⟨L, X, s, b, e, hX, h_loc_22687⟩ := hSt F K C h_loc_8429
  have h_cont_47 : InvariantPairApproximation X s 1 ((N + 1) ^ 2) := (eventual_invariant_pair_approximation hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_cont_47).1 h_loc_8429 hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_cont_47).2 f hf
  refine ⟨X, s, b, e, V, h_loc_22687, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T int_109 => (hV.2 E T int_109).2.ge⟩, ?_⟩
  intro J m hm r n' p u hu ε hε
  have key := Classical.choose_spec (filtered_interpolant J m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV h_loc_22687.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

theorem done (k : NormalLevelSubgroup) (n : finite_support_field_condition) (v : Val.EquivariantRadialContraction) (p : valued_extension_condition.AbsoluteValueExtensionLaws) (t : RingExpr.EquivariantRadialContraction) (s : IntegralZeroSetBounds.EquivariantRadialContraction)
    (l : valuation_and_linear_form_conditions) (f : lower_bound_of_linear_form_bounds) : local_bound_on_absolute_values :=
  have re := polynomial_elimination_condition_holds k.has_100 v.relation_of_nonmembership
  have chart_linear_comp_eq_transition := intermediate_valuation_law_1 k.has_100 v.valuation_compatibility_16 re (absolute_value_restriction_law k.has_100 v re) (absolute_value_comparison_law k.has_100 v v.absolute_value_compatibility_18 (absolute_value_extension_law v.poly) re)
  have en := real_absolute_value_estimate k.has_100 v.relation_of_nonmembership
  have no := arithmetic_elimination_holds t.exists_complementary_rank_minor chart_linear_comp_eq_transition
  have ce := matrix_condition_of_equivariant_contraction l.1 t chart_linear_comp_eq_transition (radial_estimate_of_regular k.has_100 t re)
  have exists_rational_intertwiner_of_weight_vanishing := interpolation_estimate_of_regular k.has_100 re
  have matrix_reduction_of_auxiliary_bounds := nonnegative_absolute_value_estimate t (global_height_condition_holds t)
  have ta := tangent_of_valuation_conditions t.exists_complementary_rank_minor
  have exists_injective_matrix_extension := height_sum_condition_holds v.valuation_compatibility_16 p
  have exists_uniform_exponent_for_matrix_coefficients := global_height_condition_of_filtration k.has_100 v.relation_of_nonmembership t.exists_complementary_rank_minor
  have local_congruence_of_intertwining := matrix_place_estimate t.exists_complementary_rank_minor (submodule_absolute_value_bound k.has_100 v.relation_of_nonmembership re) (valuation_restriction_condition_holds_6 k.has_100 v v.absolute_value_compatibility_18 re)
  have exi_145 := number_field_valuation_condition_holds_3 s
  theta_relations_of_base l.2.2.2 (generator_index t s en matrix_reduction_of_auxiliary_bounds exists_uniform_exponent_for_matrix_coefficients)
    (integer_submodule_bound p t s (number_field_extension_lemma s (finsupp_valuation_transfer k.has_100 k.place_algebra_condition) local_congruence_of_intertwining) exi_145 (integral_extension_property_3 s local_congruence_of_intertwining exi_145) (valued_field_condition_holds_1 t s chart_linear_comp_eq_transition en matrix_reduction_of_auxiliary_bounds exi_145))
    (finish p s ta (number_field_absolute_value_bound_holds s) (paired_bounds_of_parity_reduction k.valuation_group_data t s exists_injective_matrix_extension (field_bound_of_matrix_reduction t (global_height_condition_holds t) matrix_reduction_of_auxiliary_bounds) ta
      (exists_iterate_stable_prime_subset k n l.1 l.2.2.1 f ce exists_rational_intertwiner_of_weight_vanishing ta (absolute_value_comparison_condition_holds_2 k.has_100) (matrix_valuation_transfer k.valuation_group_data l.2.1 t chart_linear_comp_eq_transition)) (number_field_absolute_value_bound_holds s)) (valuation_extension_law_1 p exists_injective_matrix_extension)
      (compare_local_measure_profiles t.exists_complementary_rank_minor chart_linear_comp_eq_transition no ce exists_rational_intertwiner_of_weight_vanishing exists_injective_matrix_extension exists_uniform_exponent_for_matrix_coefficients) (valuation_height_condition_holds k.has_100 s local_congruence_of_intertwining) (valuation_field_assumption_holds s en no) (signed_coordinate l.1 s chart_linear_comp_eq_transition en no))

end w_arith.ValuedFieldExtensions_5.Data_1.AdmissibleScale
