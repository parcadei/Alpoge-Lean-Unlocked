import P.CutOutInWeight_M09808
import P.ResidueCongrMul_M50120
import P.ExistsUniformSectionDelta_M47603

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module IntermediateField

theorem intermediate_valuation_condition_54 : birational_of_bounded_height_interpolation := by
  intro hL k F _ _ _ _ E U hU exists_weighted_homogeneous_monic_relation h2
  by_contra eva_108
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u₀, h_arg_713, h_mem_1062⟩ : ∃ u ∈ U, u ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun h => by
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨u₁, h_arg_6970, hu₁⟩ : ∃ u₁ ∈ U, u₁ ∉ Submodule.span k {u₀} := by
    by_contra h
    push Not at h
    have hle := Submodule.finrank_mono (show U ≤ Submodule.span k {u₀} from h)
    rw [finrank_span_singleton h_mem_1062] at hle
    omega
  have h_loc_322 : ∀ u ∈ U, u / u₀ ∈ adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} :=
    fun u hu => subset_adjoin _ _ ⟨u, hu, u₀, h_arg_713, rfl⟩
  have hbot : adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} ≠ ⊥ := by
    intro hb
    have h1 := h_loc_322 u₁ h_arg_6970
    rw [hb, mem_bot] at h1
    obtain ⟨c, hc⟩ := h1
    apply hu₁
    have hu : u₁ = c • u₀ := by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ h_mem_1062]
    rw [hu]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₀)
  set F₀ := adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} with hF₀
  obtain ⟨hme_108, hfin⟩ := hL.integer_intermediate_condition k F F₀ hbot
  have he : 2 ≤ finrank F₀ F := by
    have h1 : 0 < finrank F₀ F := Module.finrank_pos
    have h_loc_21736 : finrank F₀ F ≠ 1 := fun h => eva_108 (finrank_eq_one_iff_eq_top.mp h)
    omega
  set D : CartierDivisor k F := E + hol_100 k u₀ with hD
  have h_loc_16574 : ∀ Q, D Q = E Q + Q.valuation_pow_degree_le_of_total_degree_le u₀ := fun Q => by
    rw [hD, Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hL.algebraic_relation h_mem_1062]
  have h_le_4664 : ∀ u ∈ U, u ≠ 0 → ∀ Q : Place_1 k F, -E Q ≤ Q.valuation_pow_degree_le_of_total_degree_le u := fun u hu hu0 Q =>
    (Q.filtration_iff_le_valuation hu0).mp ((hL.algebraic_extension_condition_1 k F E u).mp (hU hu) Q)
  have h_le_7408 : ∀ Q, 0 ≤ D Q := fun Q => by
    rw [h_loc_16574]
    have := h_le_4664 u₀ h_arg_713 h_mem_1062 Q
    omega
  have h_le_7129 : D.finrank_adjoin_le_card_of_galois_labels = E.finrank_adjoin_le_card_of_galois_labels := by rw [hD, CartierDivisor.support_partial_degree_add, hL.algebra_condition_12 k F u₀ h_mem_1062, add_zero]
  have hinj : Function.Injective (LinearMap.mulRight k u₀⁻¹ : F →ₗ[k] F) :=
    mul_left_injective₀ (inv_ne_zero h_mem_1062)
  set V := U.map (LinearMap.mulRight k u₀⁻¹) with hV
  have h_loc_22982 : finrank k V = finrank k U :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U)).symm
  have h_subset_62 : ∀ v ∈ V, v ∈ F₀ := by
    rintro v ⟨u, hu, rfl⟩
    simpa [div_eq_mul_inv] using h_loc_322 u hu
  have h_loc_10553 : V ≤ galois_double_theta_translate k D := by
    rintro v ⟨u, hu, rfl⟩
    rw [hL.algebraic_extension_condition_1 k F]
    intro Q
    by_cases hu0 : u = 0
    · simp only [hu0, LinearMap.mulRight_apply, zero_mul]
      exact Or.inl rfl
    refine Or.inr ?_
    change -(D Q) ≤ Q.valuation_pow_degree_le_of_total_degree_le (u * u₀⁻¹)
    rw [hL.intermediate_field_polynomial_condition_holds_6 k F Q _ _ hu0 (inv_ne_zero h_mem_1062), Q.valuation_exponent_inv_3 hL.intermediate_field_polynomial_condition_holds_6 h_mem_1062, h_loc_16574]
    have := h_le_4664 u hu hu0 Q
    omega
  obtain ⟨E₀, h_arg_2761, h_arg_5214, h_arg_4752⟩ := SubfieldSpan.exists_uniform_section_delta F₀ hL D h_le_7408
  have h_loc_15241 := SubfieldSpan.submodule_order_bound F₀ hL D E₀ h_arg_5214 V h_subset_62 h_loc_10553
  have hdim := hL.field_algebra_condition_13 k F₀ E₀ h_arg_2761
  have h_le_4150 : (2 : ℤ) * E₀.finrank_adjoin_le_card_of_galois_labels ≤ finrank F₀ F * E₀.finrank_adjoin_le_card_of_galois_labels :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) h_arg_2761
  rw [h_loc_22982] at h_loc_15241
  have h_loc_5112 : (finrank k U : ℤ) ≤ finrank k (galois_double_theta_translate k E₀) := by exact_mod_cast h_loc_15241
  omega

end w_arith.IntermediateFieldIndependence_2.Pair
