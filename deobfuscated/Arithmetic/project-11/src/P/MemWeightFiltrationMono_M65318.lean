import P.PolynomialRelationStep_M38861
import P.ExistsCoeffwiseDivision_M52104
import P.TernaryVariableCondition_M44175
import P.DerivativeCoeffEqZeroOfLe_M55147
import P.IsWeightedHomogeneousRename_M99363
import P.RenamePairComp_M67642
import P.MemBinaryPadicWeightFiltrationOfLe_M29601
import P.MemWeightFiltrationMono_M88021

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem mem_weight_filtration_mono_2 {p : ℕ} {K : Type} [CommRing K] {ω : Fin 5 → ℝ} {x y : ℝ} (h : x ≤ y) :
    weight_filtration_1 p five_variable_exponents K ω x ≤ weight_filtration_1 p five_variable_exponents K ω y :=
  MvPolynomial.restrictSupport_mono K fun _ hu => le_trans hu h

private theorem bidegree_expression_le_size_bound {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * polynomial_size_bound_1 a N * (a * N * (N - 1)) + 3 * bidegree_bound a N + 2 +
        (polynomial_size_bound_1 a N * (a * N * (N - 1)) + bidegree_bound a N) ≤
      augmented_bidegree_bound a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [augmented_bidegree_bound, bidegree_bound, polynomial_size_bound_1, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  nlinarith [Nat.mul_le_mul_left a (show M ≤ (M + 1) ^ 2 by nlinarith)]

private theorem constant_substitution_eq_eval {K : Type} [CommRing K]
    (f : MvPolynomial (Fin 2) K) :
    five_variable_algebra_hom K (constant_degree_atlas K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval
        ![MvPolynomial.X (five_variable_relation_term 0 0), MvPolynomial.X (five_variable_relation_term 2 0)] f := by
  have h : (five_variable_algebra_hom K).comp ((constant_degree_atlas K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval
        ![MvPolynomial.X (five_variable_relation_term 0 0), MvPolynomial.X (five_variable_relation_term 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [five_variable_algebra_hom, constant_degree_atlas, triple_index_map]
  exact DFunLike.congr_fun h f

theorem polynomial_condition_of_strong_condition (h : ideal_neighborhood_eval_nonvanishing) : number_field_uniformity := by
  intro a N p _ hp G m0 ζ α β lam hG hD hei_103 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.one_le
  have hN : 2 ≤ N := hD.two_le
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    simp only [augmented_bidegree_bound, bidegree_bound, polynomial_size_bound_1]
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)),
      Nat.zero_le (a ^ 2 * N ^ 4)]
  set GradedFractionGenerators := G.map (MvPolynomial.map (witt_constant_coeff (p := p) (K := padic_matrix_set_transform p)))
  set Δ := w_arith.D.exists_residue_specialization GradedFractionGenerators (derivative GradedFractionGenerators)
  set ξ := witt_coordinate_array_2 ζ
  have hw := flatten_trivariate_weighted_homogeneous hG
  obtain ⟨C0, analytic_geometry, hc0, hc1, h_loc_9808⟩ := exists_weighted_homogeneous_lift_2 (p := p) (K := padic_matrix_set_transform p) hw
  have hL : WittPolynomialWitness_2 p (padic_matrix_set_transform p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, hei_103, analytic_geometry, hc1, h_loc_9808⟩
  obtain ⟨b, hA⟩ := exists_bivariate_of_witness hL
  have h_loc_15054 : Δ.IsHomogeneous (a * N * (N - 1)) := by
    have := homogeneous_residue_specialization hD.singular_etale_chart_2
      (derivative_coeff_homogeneous_1 hD.singular_etale_chart_2)
      (fun _ hi => derivative_coeff_eq_zero_of_le hD.singular_etale_chart_2 hi)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at this
  have hW : witt_polynomial_component_1 p (padic_matrix_set_transform p) G 0 = constant_degree_atlas (padic_matrix_set_transform p) (flatten_trivariate GradedFractionGenerators) := by
    rw [witt_polynomial_component_1, hc0, map_flatten_trivariate]
  have h_ne_zero_699 : MvPolynomial.eval ξ (constant_degree_atlas (padic_matrix_set_transform p) (flatten_trivariate GradedFractionGenerators)) = 0 := by
    rw [← hW]; exact eval_low_witt_coordinate G m0 ζ (hrel 0) 0 (by norm_num)
  have polynomial_condition_6 := eval_low_witt_coordinate G m0 ζ (hrel 0) 1 (by norm_num)
  have hx' : ξ (0, 0) ≠ 0 := hx
  have h_loc_21985 : MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] Δ ≠ 0 := hΔ
  obtain ⟨h_arg_12129, h_loc_18451, h_arg_7061, h_arg_9909, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := flatten_witness_relation hL hw hA h_loc_15054 ξ
  obtain ⟨hat, h_ne_zero_111, hg⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings h_ne_zero_699 hx' h_loc_21985
  obtain ⟨q, qs, definable_chart_fiber_condition, R, R', h_loc_4793, h_loc_22687, eva_108⟩ := bivariate_root_of_discriminant hA h12 hat h_ne_zero_111
    (t1 := MvPolynomial.eval ξ (polynomial_algebra_element p) / ξ (0, 0) ^ (2 * p))
  have h_le_4991 : polynomial_congruence_condition_2 p a N 0 R R' :=
    ⟨h_loc_22687.1.mono (by omega), h_loc_22687.2.mono (by omega)⟩
  obtain ⟨q', h_arg_14021, h_arg_8318, h_arg_11636, hq', h_arg_3990, h_arg_11719⟩ := prime_cutoff_chart_condition hA h12 h_loc_4793 h_le_4991
  obtain ⟨h_loc_6632, h_loc_25165, h_arg_7861⟩ :=
    h p (padic_matrix_set_transform p) a N G C0 b hL h12 hA q' h_arg_14021 h_arg_8318 R R' h_arg_11636 h_loc_22687 hq' h_arg_3990 h_arg_11719
  have h_ne_zero_983 := h_arg_7861 ξ h_ne_zero_699 polynomial_condition_6 hx' h_loc_21985 eva_108
  have hg0 : prime_derivation p (padic_matrix_set_transform p) (constant_degree_atlas (padic_matrix_set_transform p) (flatten_trivariate GradedFractionGenerators)) ≠ 0 := by
    intro h0; apply hg; rw [h0, map_zero]
  obtain ⟨P, A, inverse_matrix_relations, decode_assignment, h_loc_15897, h_arg_14505, h_loc_19951, h_loc_2200, h_arg_1935, h_arg_13049⟩ :=
    prime_derivation_gap_identity ha (by omega) hg0 h_arg_12129 h_loc_18451 h_arg_7061 h_arg_9909 h_loc_6632 h_loc_15054 h_loc_25165
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_loc_17362 := polynomial_components_mem_weight_filtration ha h_loc_15897
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp0.ne'] at h_loc_17362
  have h_loc_11972 : ∀ (e : ℕ) (E : polynomial_algebra (padic_matrix_set_transform p)), E.IsWeightedHomogeneous (exponent_table_1 a p) e →
      e ≤ p * (polynomial_size_bound_1 a N * (a * N * (N - 1)) + bidegree_bound a N) →
      five_variable_algebra_hom (padic_matrix_set_transform p) E ∈ weight_filtration_1 p five_variable_exponents (padic_matrix_set_transform p) 1
        ((polynomial_size_bound_1 a N * (a * N * (N - 1)) + bidegree_bound a N : ℕ) : ℝ) := by
    intro e E hE he
    refine mem_weight_filtration_mono_2 ?_ (polynomial_components_mem_weight_filtration ha hE).2
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have heq := congrArg (five_variable_algebra_hom (padic_matrix_set_transform p)) h_loc_19951
  simp only [map_mul, map_pow, map_add] at heq
  rw [constant_substitution_eq_eval, ← hW, eval_witt_coordinate_coeff G m0,
    eval_witt_coordinate_coeff G m0, pow_mul (five_variable_algebra_hom (padic_matrix_set_transform p) (MvPolynomial.X (0, 0))),
    ← block_generator_eq_pow] at heq
  have h_loc_22109 := five_variable_relation_estimate hm (relation_polynomial_expansion G m0) h_loc_15054 hei_103
    h_loc_17362.2 (h_loc_11972 _ A h_loc_2200 (Nat.sub_le _ _)) (h_loc_11972 _ inverse_matrix_relations h_arg_1935 (Nat.sub_le _ _))
    (h_loc_11972 _ decode_assignment h_arg_13049 (Nat.sub_le _ _)) heq (k := augmented_bidegree_bound a N)
    (by unfold augmented_bidegree_bound; omega) (bidegree_expression_le_size_bound ha hN)
  refine ⟨five_variable_algebra_hom (padic_matrix_set_transform p) P, mem_weight_filtration_mono_2 ?_ h_loc_17362.2, h_loc_17362.1, h_loc_22109, ?_⟩
  · exact_mod_cast (by unfold augmented_bidegree_bound; omega : bidegree_bound a N ≤ _)
  · rw [eval_five_variable_substitution, h_arg_14505 _ h_ne_zero_699]
    exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_ne_zero_983)

end ExplicitBounds_1.Curves_1
