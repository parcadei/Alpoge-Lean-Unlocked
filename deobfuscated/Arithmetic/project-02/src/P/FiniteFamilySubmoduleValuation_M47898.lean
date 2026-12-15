import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem finite_family_submodule_valuation : polynomial_specialization_condition_42 := by
  intro hm hS hE hV hR hP L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd a a' i ha ha' s hs c y hc hgm hy
  have hl := (hm.chains L Ω F t ht hg X b S M hM hB β hβ).1
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  obtain ⟨l1, submodule_bound_of_uniform_bounds, nat_cast_add_one_ne_zero, exists_compatible_lift_zero, h_arg_9971⟩ := red a β.1
  obtain ⟨exists_square_decomposition_of_quartic, -, -, exists_compatible_lift_of_automorphism, adjoint_intertwining_2⟩ := red a' β.1
  obtain ⟨-, cont_diff_at_transformed_operator, -⟩ := red (a + a' + i) β.1
  have hbc : b.1 c ≠ 0 := by simpa using hc
  have com_102 : M.complex_differentiable_iff_antilinear_zero X (a + a' + i) β.1 (exists_congruent_lift_of_small_coordinates X.D i s) = b.1 c := by rw [hgm, cont_diff_at_transformed_operator, hy, mul_one]
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hbc (by simpa [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero] using com_102.symm)
  obtain ⟨r, r', f, f', γ, c₀, hf, hf', on, finset_condition_4, hc₀, hsum, hγ, ⟨l₀, h_arg_4112, h₀⟩, h_loc_15676⟩ :=
    hS Ω F F b.1 _ _ _ _ _ _ (exists_compatible_lift_zero (by omega)).1 l1 (exists_compatible_lift_of_automorphism (by omega)).1 exists_square_decomposition_of_quartic (exists_compatible_lift_zero (by omega)).2 (exists_compatible_lift_of_automorphism (by omega)).2
      s hs.1 hs0
  have hμ : b.1 c₀ ≠ 0 := by simpa using hc₀
  rw [← Fintype.sum_prod_type' (f := fun l l' => (γ l l' • f l) ⊗ₜ[Ω] f' l')] at hsum
  have h_mem_816 : ∑ p : Fin r × Fin r', (γ p.1 p.2 • f p.1) ⊗ₜ[Ω] f' p.2 ∈ exists_computable_phase_bound X.D i :=
    (Submodule.smul_mem_iff _ hc₀).1 (hsum ▸ hs.2)
  have ist_101 : ∀ p : Fin r × Fin r', M.complex_differentiable_iff_antilinear_zero X a β.1 (γ p.1 p.2 • f p.1) ≤ 1 := fun p => (evaluation_condition_smul on _ _).le.trans (hγ _ _)
  have ite_101 : ∀ p : Fin r × Fin r', M.complex_differentiable_iff_antilinear_zero X a' β.1 (f' p.2) ≤ 1 := fun p => (valuation_basis_eq_one finset_condition_4 _).le
  obtain ⟨v1, v2⟩ := hV L Ω F t ht hg X b S M hM a a' i β.1
  have up : b.1 c ≤ b.1 c₀ := by
    rw [← com_102, hsum, map_smul, cont_diff_at_transformed_operator]
    exact mul_le_of_le_one_right' (v1 _ (sum_mem fun p _ => tmul_mem_tensor_sums (ist_101 p) (ite_101 p)) h_mem_816)
  obtain ⟨E, number_field_polynomial_4, double_block_equiv_1⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a (b.1 c₀) (by omega) hμ
  obtain ⟨E', h_loc_3845, h_loc_16918⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a' (b.1 c₀) (by omega) hμ
  choose g hg' using fun p : Fin r × Fin r' => res _ (hγ p.1 p.2)
  have hrf : ∀ p : Fin r × Fin r', M.cusp_norm_bounds X a (γ p.1 p.2 • f p.1) β.1 = g p • M.cusp_norm_bounds X a (f p.1) β.1 := fun p => by
    simpa using (h_arg_9971 1 fun _ => f p.1).2 (fun _ => γ p.1 p.2) (fun _ => g p) (fun _ => (valuation_basis_eq_one on _).le)
      fun _ => hg' p
  have key := hE L (S.K β.1) (S.X β.1) h1 E E' i _ ⟨sum_mem fun p _ => ?_, v2 _ _ _ ist_101 ite_101 h_mem_816⟩ fun h0 => ?_
  · have shifted_commutator_sandwich_eq_zero : (4 * i : ℝ) ≤ E.finrank_adjoin_le_card_of_galois_labels + E'.finrank_adjoin_le_card_of_galois_labels := by exact_mod_cast key
    have mul_106 := ratio_multiplier_antitone hbc up
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero hl.le
    nlinarith
  · by_cases h : b.1 (γ p.1 p.2) = 1
    · rw [hrf]
      exact tmul_mem_box (Submodule.smul_mem _ _ (double_block_equiv_1 _ (hf _) (valuation_basis_eq_one on _) (h_loc_15676 _ _ h).1))
        (h_loc_16918 _ (hf' _) (valuation_basis_eq_one finset_condition_4 _) (h_loc_15676 _ _ h).2)
    · have : M.cusp_norm_bounds X a (γ p.1 p.2 • f p.1) β.1 = 0 := by
        by_contra h'
        exact h ((evaluation_condition_smul on _ _).symm.trans ((nat_cast_add_one_ne_zero _ (ist_101 p)).1 h'))
      rw [this, zero_tmul]
      exact Submodule.zero_mem _
  · have ind := ((h_arg_9971 r f).1 on).tmul_of_isDomain ((adjoint_intertwining_2 r' f').1 finset_condition_4)
    simp only [hrf, ← smul_tmul'] at h0
    have := Fintype.linearIndependent_iff.1 ind g h0 (l₀, h_arg_4112)
    exact (nat_cast_add_one_ne_zero _ (ist_101 (l₀, h_arg_4112))).2 ((evaluation_condition_smul on _ _).trans h₀) (by rw [hrf, this, zero_smul])

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
