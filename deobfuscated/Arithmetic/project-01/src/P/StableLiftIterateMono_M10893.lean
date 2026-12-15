import P.JumpComputabilityCondition_M54538
import P.FieldCompatibilityCondition_M34928
import P.IsComputable_M56867
import P.DoubleIterateLeLift_M75526
import P.ScalarIntegralityOfIsEmpty_M43755
import P.OneLePrimePowerWindow_M70747
import P.Jump_M35996
import P.UniformParameterBoundsMono_M24045
import P.ZeroFamilyAdmissible_M37779
import P.BlockSizeSpec_M62478

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.E w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

theorem stable_lift_iterate_mono {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop} (hG : Num_100 G) {k n : ℕ} (hk : k ≤ n)
    (h : StableLiftFamily (jump_1^[k] G) P) : StableLiftFamily (jump_1^[n] G) P := fun G' h' => h G' fun b => by
  have := hG.iterate_jump_le_add k (n - k) b
  rw [Nat.add_sub_cancel' hk] at this
  exact this.trans (h' b)

theorem field_bound_of_monomial_transform (gate : field_extension_compatibility_condition) (stable_lift_resolution_of_section_frames : field_generation_compatibility_condition) (all : coset_sequence_bound)
    (quot : number_field_polynomial_sequence_bound) (field : arithmetic_polynomial_sequence_bound) (product : field_embedding_compatibility_condition) (next : field_tower_compatibility_condition)
    (transcendence_basis_derivations : local_absolute_value_sequence_bound) (zero : field_isomorphism_condition_1) (filtered_piece_le_homogeneous_image : field_relation_condition) (exists_finsupp_finite_place_exponents : field_basis_condition_1)
    (selected_monomial_transform : field_element_condition_1) (root : field_compatibility_condition) (lang : is_field_condition) (good : computability_condition_8)
    (computable_prime_zero_specialization : jump_computability_condition) (le : effective_coding_condition) : computable_field_condition := by
  refine ⟨good, computable_prime_zero_specialization, fun G' hG' => ?_⟩
  obtain ⟨h₀, hc⟩ := section_field_1 constantZero_1 blockSize_1 zero_family_admissible block_size_spec
  have above : ∀ b, jump_1^[8] (baseBound_1 constantZero_1 blockSize_1) b ≤ G' b := fun b => (le b).trans (hG' b)
  generalize baseBound_1 constantZero_1 blockSize_1 = G at h₀ hc above
  have h_loc_10620 : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, sequence_bound_condition k P → k ≤ 8 → P G' := fun hP hk =>
    stable_lift_iterate_mono h₀ hk (hP G h₀ hc) G' above
  exact ⟨h_loc_10620 stable_lift_resolution_of_section_frames (by norm_num), h_loc_10620 all (by norm_num), h_loc_10620 quot le_rfl, h_loc_10620 field le_rfl, h_loc_10620 gate (by norm_num),
    h_loc_10620 product le_rfl, h_loc_10620 next le_rfl, h_loc_10620 transcendence_basis_derivations le_rfl, h_loc_10620 zero le_rfl, h_loc_10620 filtered_piece_le_homogeneous_image le_rfl, h_loc_10620 exists_finsupp_finite_place_exponents le_rfl,
    h_loc_10620 selected_monomial_transform le_rfl, h_loc_10620 root le_rfl, h_loc_10620 lang le_rfl⟩

theorem field_computability_of_mono (mono : degree_bound_mono_in_parameters) : computable_field_condition_2 := by
  intro blocks G G' hL quot exists_finsupp_finite_place_exponents selected_monomial_transform d
  have hN := w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1.number_field_polynomial_estimate_45 blocks G G^[99] ⟨hL.1, fun _ => le_rfl⟩ quot exists_finsupp_finite_place_exponents
    selected_monomial_transform
  exact mono d _ _ _ _ (fun n => hL.2 (n + d)) (fun n => hL.2 (n + d))
    (w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1.number_field_polynomial_reduction_8 w_arith.Variants_1.ExplicitInequalities_1.number_field_polynomial_relation_1.number_field_polynomial_criterion_17 _ d
      (hL.1.iterate (by norm_num)) hN)

theorem computable_of_adjoin_and_root (base : computable_map_condition) (computable_prime_zero_specialization : recursive_function_condition) (adjoin : computable_family_condition_1)
    (pole : effective_enumeration_condition_1) (tower_1 : computable_reduction_condition) (all : computability_condition_19) (quot : computable_encoding_condition)
    (field : effective_construction_condition) (pow_dvd_of_mem_sup_span : computable_bound_condition_2) (lang : recursive_predicate_condition) (global_valuation_condition_holds_1 : computable_map_condition_1)
    (root : effective_reduction_condition) (minpoly : computable_sequence_condition) (transfer : recursive_coding_condition) (kernel : computable_selection_condition)
    (relative : effective_construction_condition_1) (push : intermediate_field_indexed_growth) : computable_field_condition_1 := by
  have hconst : field_computation_bound = jump_1^[10] size_bound_1 := rfl
  refine ⟨hconst ▸ base.1.prime_power_window_iterate_jump_1 10, computable_prime_zero_specialization, ?_⟩
  rw [hconst]
  have hA : uniform_growth_bound_1 size_bound_1 := base
  generalize size_bound_1 = A at hA
  intro G hG
  have h_loc_18200 : ∀ {k : ℕ} {P : (ℕ → ℕ) → Prop}, indexed_growth_property k P → k ≤ 10 → P G := fun hP hk =>
    stable_lift_iterate_mono hA.1 hk (hP A hA) G hG
  have signed_prime_index : ∀ {P : (ℕ → ℕ) → Prop}, StableLiftFamily A P → P G := fun hP =>
    stable_lift_iterate_mono (k := 0) hA.1 (Nat.zero_le 10) hP G hG
  exact ⟨signed_prime_index hA.2.1, signed_prime_index hA.2.2.1, h_loc_18200 adjoin (by norm_num), signed_prime_index hA.2.2.2, h_loc_18200 pole (by norm_num),
    h_loc_18200 tower_1 (by norm_num), h_loc_18200 all (by norm_num), h_loc_18200 quot le_rfl, h_loc_18200 field le_rfl, h_loc_18200 pow_dvd_of_mem_sup_span le_rfl,
    h_loc_18200 (P := fun G => Lang_1.arithmetic_degree_bounds G G) lang le_rfl, h_loc_18200 global_valuation_condition_holds_1 (by norm_num), h_loc_18200 root (by norm_num), h_loc_18200 minpoly (by norm_num),
    h_loc_18200 transfer (by norm_num), h_loc_18200 kernel (by norm_num), h_loc_18200 relative (by norm_num), h_loc_18200 push (by norm_num)⟩

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
