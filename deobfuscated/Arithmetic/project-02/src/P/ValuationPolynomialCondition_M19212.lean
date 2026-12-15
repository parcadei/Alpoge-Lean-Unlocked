import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem valuation_polynomial_condition_12 : polynomial_valuation_condition_41 := by
  intro hc hD k F _ _ _ _ X hg Q
  have hM := hc.intermediate_field_polynomial_condition_holds_6
  have hA := hc.to_add_valuation_1
  have hC := hc.field_algebra_condition
  have hV := hc.field_extension_condition_31
  have cancel_mapped_family : Function.Injective Q.j := Q.j.toRingHom.injective
  have derivation_criterion_of_generators : ∀ f : F, f ≠ 0 → Q.j f ≠ 0 := fun f hf h => hf (cancel_mapped_family (h.trans (map_zero Q.j).symm))
  have hilbert_function_bounds : ∀ P' P, Q.UniformSectionFrameBounds P' P → Q.Y.K P' = X.K P ∧ ¬Q.four_term_relation P' ∧
      ∀ f, P.finrank_le_sum_local_contributions 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f) := by
    intro P' P hab
    have hab' : ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (Q.j f) = P.valuation_pow_degree_le_of_total_degree_le f := hab
    have hz := P.rec_101 hc.algebraic_extension_condition_3
    have h_loc_8439 := P.homogeneous_reduction_ne_zero hc.algebraic_extension_condition_3
    have hz' : P'.valuation_pow_degree_le_of_total_degree_le (Q.j P.exists_bounded_homogeneous_reduction) = 1 := (hab' _).trans hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hc.field_extension_condition_11 _ _ Q.Y P' _ hz', Q.frame.2, hab', hc.field_extension_condition_11 k F X P _ hz]
    · intro hm
      have hm' : ∀ f, P'.finrank_le_sum_local_contributions 0 (Q.j f) := hm
      have h1 := hm' P.exists_bounded_homogeneous_reduction⁻¹
      have h2 : P'.valuation_pow_degree_le_of_total_degree_le (Q.j P.exists_bounded_homogeneous_reduction⁻¹) = -1 := by rw [hab', P.valuation_exponent_inv_3 hM h_loc_8439, hz]
      rcases h1 with h1 | h1
      · exact derivation_criterion_of_generators _ (inv_ne_zero h_loc_8439) h1
      · omega
    · intro f hf
      apply P'.transfer_of_surjective_reindexing hM hA hC hV
      have h1 := P.sub_residue_mem_next hV hf
      have he : Q.j f - algebraMap Q.Φ Q.G (algebraMap k Q.Φ (P.val f)) =
          Q.j (f - algebraMap k F (P.val f)) := by
        rw [map_sub, AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G]
      rw [he]
      rcases h1 with h1 | h1
      · left; rw [h1, map_zero]
      · right; rw [hab']; exact h1
  have h_loc_15073 : ∀ P', Q.four_term_relation P' → ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (Q.j f) = 0 := by
    intro P' hm f
    have hm' : ∀ f, P'.finrank_le_sum_local_contributions 0 (Q.j f) := hm
    by_cases hf : f = 0
    · rw [hf, map_zero, P'.valuation_eq_exp_neg_order]
    · have h1 := (P'.filtration_iff_le_valuation (derivation_criterion_of_generators f hf)).1 (hm' f)
      have h2 := (P'.filtration_iff_le_valuation (derivation_criterion_of_generators _ (inv_ne_zero hf))).1 (hm' f⁻¹)
      rw [map_inv₀, P'.valuation_exponent_inv_3 hM (derivation_criterion_of_generators f hf)] at h2
      omega
  have h_le_6504 : ∀ P', Q.four_term_relation P' → 0 ≤ Q.Y.K P' := by
    intro P' hm
    have hm' : ∀ f, P'.finrank_le_sum_local_contributions 0 (Q.j f) := hm
    have hz := P'.rec_101 hc.algebraic_extension_condition_3
    have hDz := Frame.deriv_ne_zero_of_order_one_1 hC hc.continuous_polynomial_eq hc.field_algebra_condition_10 Q.Y P' hz
    have hx : P'.finrank_le_sum_local_contributions 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    have h1 := ((hD Q.Φ Q.G Q.Y P' _ hz).2 Q.Y.x hx).1 1
    have h2 : ((Q.Y.D P'.exists_bounded_homogeneous_reduction)⁻¹ • Q.Y.D)^[1] Q.Y.x = (Q.Y.D P'.exists_bounded_homogeneous_reduction)⁻¹ := by
      rw [Function.iterate_one, Derivation.smul_apply, Q.Y.hD, smul_eq_mul, mul_one]
    rw [h2, P'.filtration_iff_le_valuation (inv_ne_zero hDz), P'.valuation_exponent_inv_3 hM hDz] at h1
    rw [hc.field_extension_condition_11 _ _ Q.Y P' _ hz]
    omega
  obtain ⟨up, height_linear_forms_le⟩ : ∃ up : Place_1 k F → Place_1 Q.Φ Q.G, ∀ P, Q.UniformSectionFrameBounds (up P) P :=
    ⟨fun P => Classical.choose (Q.above P).exists, fun P => Classical.choose_spec (Q.above P).exists⟩
  have polarized_period_transport : ∀ P P', Q.UniformSectionFrameBounds P' P → P' = up P := fun P P' h => (Q.above P).unique h (height_linear_forms_le P)
  have curve_residue_extension_bound : ∀ P' P₁ P₂, Q.UniformSectionFrameBounds P' P₁ → Q.UniformSectionFrameBounds P' P₂ → P₁ = P₂ := by
    intro P' P₁ P₂ h₁ h₂
    have h₁' : ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (Q.j f) = P₁.valuation_pow_degree_le_of_total_degree_le f := h₁
    have h₂' : ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (Q.j f) = P₂.valuation_pow_degree_le_of_total_degree_le f := h₂
    apply Place_1.function_ext
    ext f
    rw [hc.field_algebra_condition_4 k F P₁ f, hc.field_algebra_condition_4 k F P₂ f]
    unfold Place_1.finrank_le_sum_local_contributions
    rw [← h₁' f, ← h₂' f]
  have h_loc_19874 : ∀ P', Q.four_term_relation P' → Q.Y.K P' = 0 := by
    have exists_weighted_homogeneous_monic_relation : Q.Y.K.finrank_adjoin_le_card_of_galois_labels = X.K.finrank_adjoin_le_card_of_galois_labels := by
      rw [hc.algebraic_extension_condition_2 _ _ Q.Y, hc.algebraic_extension_condition_2 k F X, Q.integral_basis_comparison]
    have hsplit := Finset.sum_filter_add_sum_filter_not Q.Y.K.support (fun P' => ∃ P, Q.UniformSectionFrameBounds P' P)
      (fun P' => Q.Y.K P')
    have h_loc_2541 : Q.Y.K.support.filter (fun P' => ∃ P, Q.UniformSectionFrameBounds P' P) = X.K.support.image up := by
      ext P'
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · rintro ⟨h0, P, hP⟩
        refine ⟨P, ?_, (polarized_period_transport P P' hP).symm⟩
        rwa [← (hilbert_function_bounds P' P hP).1]
      · rintro ⟨P, hP, rfl⟩
        exact ⟨by rwa [(hilbert_function_bounds _ P (height_linear_forms_le P)).1], P, height_linear_forms_le P⟩
    have h_mem_828 : X.K.finrank_adjoin_le_card_of_galois_labels = ∑ P ∈ X.K.support, X.K P := rfl
    have h_le_7812 : Q.Y.K.finrank_adjoin_le_card_of_galois_labels = ∑ P' ∈ Q.Y.K.support, Q.Y.K P' := rfl
    have hsum : ∑ P' ∈ X.K.support.image up, Q.Y.K P' = X.K.finrank_adjoin_le_card_of_galois_labels := by
      rw [Finset.sum_image (fun P₁ _ P₂ _ h => curve_residue_extension_bound _ P₁ P₂ (height_linear_forms_le P₁) (by rw [h]; exact height_linear_forms_le P₂)), h_mem_828]
      exact Finset.sum_congr rfl fun P _ => (hilbert_function_bounds _ P (height_linear_forms_le P)).1
    have h_mem_588 : ∑ P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.UniformSectionFrameBounds P' P), Q.Y.K P' = 0 := by
      rw [h_loc_2541, hsum] at hsplit
      linarith
    have hnn : ∀ x ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.UniformSectionFrameBounds P' P), 0 ≤ Q.Y.K x := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      rcases Q.exists_finsupp_finite_place_exponents x with ⟨P, hP⟩ | h
      · exact absurd ⟨P, hP⟩ hx'
      · exact h_le_6504 x h
    intro P' hm
    by_contra eva_108
    have hnot : ¬∃ P, Q.UniformSectionFrameBounds P' P := fun ⟨P, hP⟩ => (hilbert_function_bounds P' P hP).2.1 hm
    have hmem : P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.UniformSectionFrameBounds P' P) :=
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 eva_108, hnot⟩
    exact eva_108 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 h_mem_588 P' hmem)
  refine ⟨hilbert_function_bounds, fun P' hm => ⟨h_loc_19874 P' hm, ?_, h_loc_15073 P' hm, ?_⟩⟩
  · have hm' : ∀ f, P'.finrank_le_sum_local_contributions 0 (Q.j f) := hm
    have hz := P'.rec_101 hc.algebraic_extension_condition_3
    have hDz := Frame.deriv_ne_zero_of_order_one_1 hC hc.continuous_polynomial_eq hc.field_algebra_condition_10 Q.Y P' hz
    have hx : P'.finrank_le_sum_local_contributions 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    obtain ⟨w, hw⟩ : ∃ w, w = Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x) := ⟨_, rfl⟩
    rw [← hw]
    have hw1 : P'.finrank_le_sum_local_contributions 1 w := hw ▸ P'.sub_residue_mem_next hV hx
    have h_le_1648 : Q.Y.D w = 1 := by rw [hw, map_sub, Q.Y.hD, Derivation.map_algebraMap, sub_zero]
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at h_le_1648; exact zero_ne_one h_le_1648
    have hwo : 1 ≤ P'.valuation_pow_degree_le_of_total_degree_le w := (P'.filtration_iff_le_valuation hw0).1 hw1
    have h_loc_21498 : (((Q.Y.D P'.exists_bounded_homogeneous_reduction)⁻¹ • Q.Y.D).restrictScalars ℤ) P'.exists_bounded_homogeneous_reduction = 1 := by
      show (Q.Y.D P'.exists_bounded_homogeneous_reduction)⁻¹ • Q.Y.D P'.exists_bounded_homogeneous_reduction = 1
      rw [smul_eq_mul, inv_mul_cancel₀ hDz]
    have haw : (((Q.Y.D P'.exists_bounded_homogeneous_reduction)⁻¹ • Q.Y.D).restrictScalars ℤ) w = (Q.Y.D P'.exists_bounded_homogeneous_reduction)⁻¹ := by
      show (Q.Y.D P'.exists_bounded_homogeneous_reduction)⁻¹ • Q.Y.D w = _
      rw [h_le_1648, smul_eq_mul, mul_one]
    have h3 := (((hD Q.Φ Q.G Q.Y P' _ hz).1 0 _ (restrict_scalars_lifts_zero _)).2.2 (by rw [h_loc_21498]; exact one_ne_zero)
      (by rw [h_loc_21498, P'.neighborhood_condition_prod hM]) w (by omega)).2
    rw [haw, P'.valuation_exponent_inv_3 hM hDz, ← hc.field_extension_condition_11 _ _ Q.Y P' _ hz, h_loc_19874 P' hm] at h3
    omega
  · have hm' : ∀ f, P'.finrank_le_sum_local_contributions 0 (Q.j f) := hm
    refine ⟨{ toFun := fun f => P'.val (Q.j f)
              map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ },
      fun f => rfl⟩
    · show P'.val (Q.j 1) = 1
      rw [map_one, ← map_one (algebraMap Q.Φ Q.G), P'.constant_mem_and_eval hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a * b)) = P'.val (Q.j a) * P'.val (Q.j b)
      rw [map_mul, P'.residue_congr_mul hM hA hC hV (hm' a) (hm' b)]
    · show P'.val (Q.j 0) = 0
      rw [map_zero, ← map_zero (algebraMap Q.Φ Q.G), P'.constant_mem_and_eval hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a + b)) = P'.val (Q.j a) + P'.val (Q.j b)
      rw [map_add, P'.has_value_at_add hM hA hC hV (hm' a) (hm' b)]
    · intro c
      show P'.val (Q.j (algebraMap k F c)) = algebraMap k Q.Φ c
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G, P'.constant_mem_and_eval hM hA hC hV]

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
