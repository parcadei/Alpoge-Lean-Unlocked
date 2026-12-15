import P.SkolemPositivityCriterion_M16422

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem mem_dominant_indices_of_eq_modulus {i : Fin s}
    (hi : β i = (dominantModulus_1 β : ℂ)) : i ∈ dominantIndices_1 β := by
  have hρ : 0 ≤ dominantModulus_1 β := NNReal.coe_nonneg _
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

theorem conj_ne_self_of_ne_dominant_root (hinj : Function.Injective β)
    (hq : abc_tuple_condition β) {i₀ i : Fin s} (hi₀ : β i₀ = (dominantModulus_1 β : ℂ))
    (hi : i ∈ dominantIndices_1 β) (eva_108 : i ≠ i₀) : starRingEnd ℂ (β i) ≠ β i := by
  intro h
  have hρ : (dominantModulus_1 β : ℂ) ≠ 0 := hi₀ ▸ hq.1 i₀
  have hnorm : ‖β i‖ = dominantModulus_1 β := (Finset.mem_filter.1 hi).2
  have h_lt_505 : 0 ≤ dominantModulus_1 β := hnorm ▸ norm_nonneg _
  have has_fderiv_at_im_of_has_deriv_at : (β i).im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  have hx : β i = ((β i).re : ℂ) := Complex.ext (by simp) (by simp [has_fderiv_at_im_of_has_deriv_at])
  rw [hx, Complex.norm_real, Real.norm_eq_abs] at hnorm
  rcases (abs_eq h_lt_505).1 hnorm with h1 | h1
  · exact eva_108 (hinj (by rw [hx, hi₀, h1]))
  · refine hq.2 i i₀ eva_108 2 two_pos ?_
    rw [hx, hi₀, h1, Complex.ofReal_neg, neg_div, div_self hρ]
    norm_num

theorem dominant_root_degree_criterion (hinj : Function.Injective β)
    (hq : abc_tuple_condition β)
    (nonvanishing_on_closed_ball_of_frequently : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus_1 β : ℂ))
    (h_le_521 : (Q i₀).natDegree = dominantDegree_1 β Q) (hj : j ∈ dominantIndices_1 β)
    (degree_budget : β j ≠ (dominantModulus_1 β : ℂ)) (h_arg_14159 : (Q j).natDegree = dominantDegree_1 β Q) :
    3 * dominantDegree_1 β Q + 3 ≤ dominantCount_1 β Q ∧
      Even (dominantCount_1 β Q - (dominantDegree_1 β Q + 1)) := by
  classical
  choose g hg using nonvanishing_on_closed_ball_of_frequently
  set T := (dominantIndices_1 β).erase i₀
  have exists_weighted_homogeneous_monic_relation : ∀ i, (Q (g i)).natDegree = (Q i).natDegree := fun i => by
    rw [(hg i).2]
    exact natDegree_map_eq_of_injective (starRingEnd ℂ).injective _
  have hgg : ∀ i, g (g i) = i := fun i => hinj (by rw [(hg _).1, (hg i).1]; simp)
  have hmem : ∀ i ∈ T, g i ∈ T := by
    intro i hi
    obtain ⟨eva_108, local_valuation_transfer_of_variable_family⟩ := Finset.mem_erase.1 hi
    refine Finset.mem_erase.2 ⟨fun h => eva_108 (hinj ?_), ?_⟩
    · have h1 : starRingEnd ℂ (β i) = β i₀ := by rw [← (hg i).1, h]
      have h2 := congrArg (starRingEnd ℂ) h1
      rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
      rw [h2, hi₀]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [(hg i).1, Complex.norm_conj]
      exact (Finset.mem_filter.1 local_valuation_transfer_of_variable_family).2
  have hfix : ∀ i ∈ T, g i ≠ i := by
    intro i hi h
    obtain ⟨eva_108, local_valuation_transfer_of_variable_family⟩ := Finset.mem_erase.1 hi
    exact conj_ne_self_of_ne_dominant_root hinj hq hi₀ local_valuation_transfer_of_variable_family eva_108 (by rw [← (hg i).1, h])
  have h_mem_1304 : i₀ ∈ dominantIndices_1 β := mem_dominant_indices_of_eq_modulus hi₀
  have hsplit : dominantCount_1 β Q = ((Q i₀).natDegree + 1) + ∑ i ∈ T, ((Q i).natDegree + 1) :=
    (Finset.add_sum_erase _ _ h_mem_1304).symm
  have h_loc_10535 : j ∈ T := Finset.mem_erase.2 ⟨fun h => degree_budget (h ▸ hi₀), hj⟩
  have h_loc_7251 : 2 * (dominantDegree_1 β Q + 1) ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := by
    have hsub : ({j, g j} : Finset (Fin s)) ⊆ T := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h_loc_10535
      · rw [Finset.mem_singleton.1 hi]; exact hmem j h_loc_10535
    calc 2 * (dominantDegree_1 β Q + 1)
        = ∑ i ∈ ({j, g j} : Finset (Fin s)), ((Q i).natDegree + 1) := by
          rw [Finset.sum_pair (hfix j h_loc_10535).symm, exists_weighted_homogeneous_monic_relation, h_arg_14159]; ring
      _ ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := Finset.sum_le_sum_of_subset hsub
  have heven : Even (∑ i ∈ T, ((Q i).natDegree + 1)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
    refine Finset.sum_involution (fun i _ => g i) (fun i _ => ?_) (fun i hi _ => hfix i hi)
      (fun i hi => hmem i hi) (fun i _ => hgg i)
    rw [exists_weighted_homogeneous_monic_relation]
    exact CharTwo.add_self_eq_zero _
  rw [hsplit, h_le_521]
  refine ⟨by omega, ?_⟩
  rwa [Nat.add_sub_cancel_left]

theorem modular_polynomial_criterion : skolem_sign_condition := by
  intro hcan scaled_root_bound h_loc_7251 k H a u hrec r hr s β Q complex_function_pairing hs hst h_diff_61
  obtain ⟨-, hq, nonvanishing_on_closed_ball_of_frequently⟩ := hcan k H a u hrec r hr s β Q complex_function_pairing
  obtain ⟨i₀, hi₀, h_le_521⟩ := scaled_root_bound k H a u hrec r hr s β Q complex_function_pairing hs h_diff_61
  obtain ⟨he, j, hj, degree_budget, h_arg_14159⟩ := h_loc_7251 k H a u hrec r hr s β Q complex_function_pairing hs hst h_diff_61
  obtain ⟨has_independent_restrictions, t, ht⟩ :=
    dominant_root_degree_criterion complex_function_pairing.1 hq nonvanishing_on_closed_ball_of_frequently hi₀ h_le_521 hj degree_budget h_arg_14159
  omega

end w_arith.Roth_1.Positivity_1
