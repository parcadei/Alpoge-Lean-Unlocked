import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_real_estimate : matrix_valuation_condition_12 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS k n hn s hs t ht s0 μ μ1 eval2_smul_of_is_homogeneous f hf
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  have hC := T.exists_map_of_projective_relations.has_100
  have block_diagonal_adjoint := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have id := hI L Ω F t₀ hB X b S M hM
  obtain ⟨⟨extend_with_witnesses, period_function_space, G2⟩, -⟩ := T.discriminant_error_control L Ω F t₀ hB X b S M hM
  have symmetric_shear_conjugation : ∀ γ, M.gen X γ ≠ 0 := fun γ h => extend_with_witnesses.ne γ (by simp [h])
  obtain ⟨assemble_complex_blocks, -, level_subgroup⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ extend_with_witnesses).1 j
  let p : S.monodromy_comparison_condition → F × F → Prop := fun γ w =>
    w.1 * M.gen X γ ^ (k + j) ∈ M.Pol_101 γ ∧ w.2 * M.gen X γ ^ (k + j) ∈ M.Pol_101 γ ∧ f = s * w.1 + t * w.2
  have p1 : ∀ γ, p γ (Classical.epsilon (p γ)) := fun γ => Classical.epsilon_spec <| by
    obtain ⟨u, hu, v, wed_100, e⟩ := hf γ
    have := pow_ne_zero (k + j) (symmetric_shear_conjugation γ)
    refine ⟨(u / M.gen X γ ^ (k + j), v / M.gen X γ ^ (k + j)), by rwa [div_mul_cancel₀ _ this],
      by rwa [div_mul_cancel₀ _ this], mul_right_cancel₀ (pow_ne_zero (k + (k + j)) (symmetric_shear_conjugation γ)) ?_⟩
    rw [e, pow_add _ k (k + j)]
    field_simp
  have p2 : ∀ γ, p (S.adj_100 γ) = p γ := fun γ => by
    by_cases h : γ ∈ S.filtration_data_of_injective_cast
    · have : ∀ w, w * M.gen X (S.adj_100 γ) ^ (k + j) ∈ M.Pol_101 (S.adj_100 γ) ↔ w * M.gen X γ ^ (k + j) ∈ M.Pol_101 γ := fun w => by
        rw [(T.loc.finite_valuation_condition_8 L Ω F t₀ hB X b S M hM γ h).1, M.atlas_invariant_under_adjoint, neg_pow, ← M.mem_of_valuation_tests hC, ← M.mem_of_valuation_tests hC]
        rcases neg_one_pow_eq_or F (k + j) with h | h <;> simp [h]
      simp only [p, this]
    · rw [S.not_mem_iff_fixed.mp h]
  have sz : ∀ i P P', M.v i (M.gen X ⟨i, P⟩) = M.v i (M.gen X ⟨i, P'⟩) := fun i P P' => by
    simpa using extend_with_witnesses.size i P P'
  obtain ⟨φ, hφ⟩ := T.monodromy_comparison_of_scale_bounds L Ω F t₀ hB X b S M hM _ {i | S.d i = 0} assemble_complex_blocks
    ⟨fun β hβ h1 h2 => ((hS.2 β hβ).mp h1).ne' h2, fun i hi => by
      rw [(level_subgroup i).2.1, (G2 i).1, (hS.1 i).2 hi, show S.d i = 0 from hi]
      norm_num, fun i hi => by
      rw [(level_subgroup i).2.1, (G2 i).1]
      have := (hS.1 i).1.lt_of_ne' hi
      nlinarith [show (2 : ℤ) ≤ j by omega]⟩
    (fun γ => μ • (Classical.epsilon (p γ)).2 / s) (fun γ => by
      rw [p2, sub_self, zero_div]
      exact (M.ring hC γ).zero_mem) (fun i P P' => by
      obtain ⟨Q, hQ⟩ := (S.unmarked_fiber_infinite hC.algebraic_field_condition_1 i).nonempty
      obtain ⟨u, hu, v, wed_100, e⟩ := eval2_smul_of_is_homogeneous ⟨i, Q⟩ hQ
      obtain ⟨a1, a2, a3⟩ := p1 ⟨i, P⟩
      obtain ⟨evr_100, blm_100, def_100⟩ := p1 ⟨i, P'⟩
      have mv : ∀ P w, w * M.gen X ⟨i, P⟩ ^ (k + j) ∈ M.Pol_101 ⟨i, P⟩ → M.v i (w * M.gen X ⟨i, Q⟩ ^ (k + j)) ≤ 1 :=
        fun P w h => by
        have := h.2.1
        rw [map_mul, map_pow] at this ⊢
        rwa [sz i Q P]
      rw [((T.one L Ω F t₀ hB X b S M hM _ assemble_complex_blocks).2.1 ⟨i, Q⟩).2.2.1]
      generalize Classical.epsilon (p ⟨i, P⟩) = w at *
      generalize Classical.epsilon (p ⟨i, P'⟩) = w' at *
      have : μ • w.2 / s - μ • w'.2 / s = (u * (w.2 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.2 * M.gen X ⟨i, Q⟩ ^ (k + j)) -
          v * (w.1 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.1 * M.gen X ⟨i, Q⟩ ^ (k + j))) * ((M.gen X)⁻¹ ^ (j : ℤ)) ⟨i, Q⟩ := by
        have := symmetric_shear_conjugation ⟨i, Q⟩
        simp only [Algebra.smul_def, e, Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, pow_add]
        field_simp
        linear_combination v * (def_100 - a3)
      rw [this, map_mul]
      exact mul_le_of_le_one_left' (hM.valuation_sub_le_one (hM.valuation_mul_le_one_1 hu.2.1 (hM.valuation_sub_le_one (mv _ _ a2) (mv _ _ blm_100)))
        (hM.valuation_mul_le_one_1 wed_100.2.1 (hM.valuation_sub_le_one (mv _ _ a1) (mv _ _ evr_100)))))
    (((hC.algebraic_relation Ω F s s0).union extend_with_witnesses.fin).subset fun x hx => by
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      refine hx ?_
      have a1 := ((id _).2.2.2.2.2.1 μ μ1 _ (p1 (M.sp x)).2.1).1 x (M.over_specialization x)
      have a2 := x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 a1 (x.place_condition_pow hC (.inr h.2.ge) (k + j)))
        (x.inverse_local_contribution hC s0 h.1)
      have := symmetric_shear_conjugation (M.sp x)
      rw [add_zero, add_zero] at a2
      convert a2 using 1
      simp only [Algebra.smul_def, Pi.inv_apply, inv_pow]
      field_simp)
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at hφ
  refine ⟨(μ • f - t * (s * φ)) / s, (block_diagonal_adjoint _ _).mpr fun γ => ?_, s * φ, (block_diagonal_adjoint _ _).mpr fun γ => ?_, by field_simp; ring⟩
  · obtain ⟨a1, -, a3⟩ := p1 γ
    rw [← M.mem_of_valuation_tests hC]
    convert (M.ring hC γ).sub_mem ((id γ).2.2.2.2.2.1 μ μ1 _ a1) ((M.ring hC γ).mul_mem ((block_diagonal_adjoint _ _).mp ht γ) (hφ γ))
      using 1
    generalize Classical.epsilon (p γ) = w at *
    simp only [Algebra.smul_def, a3, pow_add]
    field_simp
    ring
  · rw [← M.mem_of_valuation_tests hC]
    convert (M.ring hC γ).add_mem ((id γ).2.2.2.2.2.1 μ μ1 _ (p1 γ).2.1)
      ((M.ring hC γ).mul_mem ((block_diagonal_adjoint _ _).mp hs γ) (hφ γ)) using 1
    simp only [Algebra.smul_def, pow_add]
    field_simp
    ring

end w_arith.ValuedFieldExtensions_5.Loc
