import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem polynomial_relation_of_interpolation : elimination_of_lifted_substitution := by
  intro T hb hI hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E μ k s t hE hP
  have hC := T.exists_map_of_projective_relations.has_100
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have block_diagonal_adjoint := (hb L Ω F t₀ hB X b S M hM k).1
  have id := hI L Ω F t₀ hB X b S M hM
  have weierstrass_invariants_and_torsion_mem := (T.rings L Ω F t₀ hB X b S M hM).2
  have sk := T.loc.skel L S
  have hS := hE.submodule_valuation_law
  have en : ∀ {β}, β ∈ S.level_seven_fiber_relations ↔ β ∈ S.filtration_data_of_injective_cast ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.level_seven_fiber_relations, S.val (S.adj_100 β).1 = 2 ∧ S.nonproportional_of_distinct_unit_residues β ∈ S.level_seven_fiber_relations := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have h_loc_9040 := fun γ => M.algebra_map_mem_of_valuation_le_one hC hM.toCompatibleValuationReductions γ hE.small.2.le
  have cartan_sum_bracket_generators := fun β (h : β ∈ E) => hT L Ω F t₀ hB X b S M hM hS β (hE.mat_110.1 h)
    ((hE.len β h).1.trans_lt (hE.len β h).2) k
  have sh := fun β (h : β ∈ E) => hP.short _ (fa β (hE.mat_110.1 h)).2 ((hE.mat_110.2 β (hE.mat_110.1 h)).mp h)
  have residue_approximation_of_discrete_norm := fun β h => cartan_sum_bracket_generators β h s hP.mem.1 (hP.node β (en.1 (hE.mat_110.1 h)).1).1 (sh β h).1 μ (hE.len β h).1
  have tt := fun β h => cartan_sum_bracket_generators β h t hP.mem.2.1 (hP.node β (en.1 (hE.mat_110.1 h)).1).2 (sh β h).2 μ (hE.len β h).1
  have fl : ∀ γ ∈ S.filtration_data_of_injective_cast, ∀ a, pair_decomposition_compatible_1 X M (S.adj_100 γ) k s t a → pair_decomposition_compatible_1 X M γ k s t a := by
    rintro γ hγ _ ⟨u, hu, v, wed_100, rfl⟩
    rw [M.atlas_invariant_under_adjoint] at hu wed_100
    have m1 : (-1) ^ k ∈ M.ring hC γ := pow_mem (neg_mem (one_mem _)) _
    refine ⟨_, mul_mem m1 hu, _, mul_mem m1 wed_100, ?_⟩
    rw [(T.loc.finite_valuation_condition_8 L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow]
    ring
  have lo : ∀ β ∈ E, ∀ a, comparison_condition_at M β a → pair_decomposition_compatible_1 X M β k s t (μ • a) := by
    rintro β hβ _ ⟨a, ha, a', ha', rfl⟩
    have n1 := (en.1 (hE.mat_110.1 hβ)).1
    obtain ⟨a1, m1, g1, dot_product_singleton_words, -, e1⟩ := (residue_approximation_of_discrete_norm β hβ).2
    obtain ⟨a0, ad_cube_apply_eq_ad_apply, symmetric_shear_conjugation, number_field_polynomial_data_2, u0, e0⟩ := (tt β hβ).2
    obtain ⟨l1, analytic_at_of_local_condition⟩ := hP.long β hβ
    obtain ⟨-, -, -, -, -, ist_101, ite_101, ite_102⟩ := id β
    rw [local_sections_eq_near_of_eq, e1, ite_102 n1 _ m1 _ (ist_101 μ hE.small.2.le _ dot_product_singleton_words)] at l1
    rw [local_sections_eq_near_of_eq, e0, ite_102 n1 _ ad_cube_apply_eq_ad_apply _ (ist_101 μ hE.small.2.le _ number_field_polynomial_data_2)] at analytic_at_of_local_condition
    have x1 := (hM.par β).2.1
    have x0 : M.red β.1 (M.par β) ≠ 0 := fun h => by simp [h, Place_1.valuation_eq_exp_neg_order] at x1
    have v1 : M.ev β a1 ≠ 0 := by
      have tendsto_inv_pow_at_top_zero : M.red β.1 a1 ≠ 0 := fun h => by simp [h, Place_1.valuation_eq_exp_neg_order] at l1
      rw [hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ x0 tendsto_inv_pow_at_top_zero, x1] at l1
      exact (Place_1.value_ne_zero_iff_order_eq_zero _ hC tendsto_inv_pow_at_top_zero (hm.value β _ m1).1).mpr (by omega)
    have v0 : M.ev β a0 = 0 := (Place_1.place_val_eq_zero_iff _ hC (hm.value β _ ad_cube_apply_eq_ad_apply).1).mpr <| by
      by_cases tendsto_inv_pow_at_top_zero : M.red β.1 a0 = 0
      · exact .inl tendsto_inv_pow_at_top_zero
      · rw [Place_1.filtration_iff_le_valuation _ (mul_ne_zero x0 tendsto_inv_pow_at_top_zero), hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ x0 tendsto_inv_pow_at_top_zero, x1] at analytic_at_of_local_condition
        exact .inr (by omega)
    replace m1 : a1 ∈ M.ring hC β := m1
    replace ad_cube_apply_eq_ad_apply : a0 ∈ M.ring hC β := ad_cube_apply_eq_ad_apply
    replace dot_product_singleton_words : g1 ∈ M.ring hC β := dot_product_singleton_words
    replace number_field_polynomial_data_2 : symmetric_shear_conjugation ∈ M.ring hC β := number_field_polynomial_data_2
    have bracket_quadratic_form_le := mul_mem m1 number_field_polynomial_data_2
    have definable_formula_exists_arrays := mul_mem ad_cube_apply_eq_ad_apply (neg_mem dot_product_singleton_words)
    obtain ⟨d0, d1⟩ := ((weierstrass_invariants_and_torsion_mem β).2.2.2 _ (add_mem bracket_quadratic_form_le definable_formula_exists_arrays)).2.2.2.mp (by
      rw [(ite_101 _ bracket_quadratic_form_le _ definable_formula_exists_arrays).1, (ite_101 _ m1 _ number_field_polynomial_data_2).2, (ite_101 _ ad_cube_apply_eq_ad_apply _ (neg_mem dot_product_singleton_words)).2, v0, zero_mul, add_zero]
      exact mul_ne_zero v1 u0)
    refine ⟨_, mul_mem (sub_mem (mul_mem number_field_polynomial_data_2 (mul_mem (h_loc_9040 β) ha)) (mul_mem ad_cube_apply_eq_ad_apply ha')) d1,
      _, mul_mem (sub_mem (mul_mem m1 ha') (mul_mem dot_product_singleton_words (mul_mem (h_loc_9040 β) ha))) d1, ?_⟩
    rw [e1, e0, ← mul_assoc _ _ _⁻¹, ← mul_assoc _ _ _⁻¹, ← add_mul, eq_mul_inv_iff_mul_eq₀ d0]
    simp only [Algebra.smul_def]
    ring
  have exists_integral_commutator_expansion : ∀ γ : S.monodromy_comparison_condition, S.d γ.1 = 0 → S.adj_100 γ ∉ E → ∀ a ∈ M.Pol_101 γ, pair_decomposition_compatible_1 X M γ k s t (μ • a) := fun γ h h' a ha => by
    have v2 := sk.1 γ.1
    rw [h, (hS.1 _).2 h] at v2
    obtain ⟨δ, hδ⟩ := Finset.card_pos.mp (show 0 < S.val γ.1 by omega)
    obtain ⟨h_le_8259, directional_and_weierstrass_derivations⟩ := Finset.mem_filter.mp hδ
    have def_101 : S.adj_100 δ ∈ S.level_seven_fiber_relations := en.2 ⟨S.adjoint_mem_iff.mpr h_le_8259, (hS.2 δ h_le_8259).mp (directional_and_weierstrass_derivations ▸ h)⟩
    obtain ⟨β, hβ, e⟩ : ∃ β ∈ E, γ.1 = (S.adj_100 β).1 := by
      by_cases h2 : S.adj_100 δ ∈ E
      · exact ⟨_, h2, by rw [S.pointwise_refl_eq_1, directional_and_weierstrass_derivations]⟩
      · obtain ⟨f1, -, -, lie_bracket_matrix_intertwine⟩ := fb _ def_101
        exact ⟨_, not_not.mp (mt (hE.mat_110.2 _ def_101).mpr h2), by
          rw [(lie_bracket_matrix_intertwine _ (S.adjoint_mem_iff.mpr f1)).mpr (.inr rfl), S.pointwise_refl_eq_1, directional_and_weierstrass_derivations]⟩
    obtain ⟨u, hu, e'⟩ := (residue_approximation_of_discrete_norm β hβ).1 γ e fun h2 => h' (by rwa [h2, S.pointwise_refl_eq_1])
    exact ⟨_, (M.ring hC γ).mul_mem hu ha, 0, (M.ring hC γ).zero_mem, by rw [Algebra.smul_def, e']; ring⟩
  intro γ a ha blo_104
  by_cases h1 : γ ∈ E
  · exact lo γ h1 a (blo_104 (.inl h1))
  by_cases h2 : S.adj_100 γ ∈ E
  · exact fl γ (S.adjoint_mem_iff.mp (en.1 (hE.mat_110.1 h2)).1) _ (lo _ h2 a (((id γ).1 a).mpr (blo_104 (.inr h2))))
  rcases (hS.1 γ.1).1.eq_or_lt with h3 | h3
  · exact exists_integral_commutator_expansion γ h3.symm h2 a ha
  by_cases h4 : γ ∈ S.filtration_data_of_injective_cast
  · exact fl γ h4 _ (exists_integral_commutator_expansion _ ((hS.2 _ (S.adjoint_mem_iff.mpr h4)).mpr (by rwa [S.pointwise_refl_eq_1])) (by rwa [S.pointwise_refl_eq_1]) a
      (by rwa [M.atlas_invariant_under_adjoint]))
  have m := (id γ).2.2.2.2.2.1 μ hE.small.2.le a ha
  rcases hP.smooth γ h4 h3 with h | h
  · obtain ⟨d0, d1⟩ := ((weierstrass_invariants_and_torsion_mem γ).2.2.2 _ ((block_diagonal_adjoint s).mp hP.mem.1 γ)).2.2.2.mp h
    exact ⟨_, (M.ring hC γ).mul_mem d1 m, 0, (M.ring hC γ).zero_mem, by rw [mul_inv_cancel_left₀ d0]; ring⟩
  · obtain ⟨d0, d1⟩ := ((weierstrass_invariants_and_torsion_mem γ).2.2.2 _ ((block_diagonal_adjoint t).mp hP.mem.2.1 γ)).2.2.2.mp h
    exact ⟨0, (M.ring hC γ).zero_mem, _, (M.ring hC γ).mul_mem d1 m, by rw [mul_inv_cancel_left₀ d0]; ring⟩

end w_arith.ValuedFieldExtensions_5.Loc
