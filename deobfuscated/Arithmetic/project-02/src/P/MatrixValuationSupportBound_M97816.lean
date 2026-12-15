import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_support_bound : local_scalar_congruence_of_growth_duality := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn h hh μ hμ
  have hC := T.exists_map_of_projective_relations.has_100
  have cont_diff_at_smul_fderiv_apply := (hI L Ω F t₀ hB X b S M hM β).2.2.2.2.2.1
  by_cases mu_ne_zero : μ = 0
  · refine ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, ?_⟩
    simpa [mu_ne_zero] using hμ
  obtain ⟨n, e, c, c', u, -, c1, hu, rfl⟩ := T.laurent L Ω F t₀ hB X b S M hM β h hh
  obtain ⟨d, d0, -, d2⟩ := (hM.par β).2.2 hn
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have mixed_anticommutator_eq_scaled_delta : M.par (S.adj_100 β) ∈ M.ring hC β := by
    have := (hM.par (S.adj_100 β)).1
    rwa [M.atlas_invariant_under_adjoint] at this
  have hG := ((T.loc.vertex L Ω F t₀ hB X b S M hM (S.adj_100 β).1).1 _ mixed_anticommutator_eq_scaled_delta.2.2 fun l hl => by
    have := (hM.par (S.adj_100 β)).2.1
    by_cases analytic_at_of_local_condition : l = 0
    · simp [hl, analytic_at_of_local_condition, Place_1.valuation_eq_exp_neg_order] at this
    · simp [hl, hC.field_algebra_condition _ _ _ l analytic_at_of_local_condition] at this).1
  have binary_component : M.par β = d • (M.par (S.adj_100 β))⁻¹ := by
    rw [Algebra.smul_def, ← d2, mul_inv_cancel_right₀ hG.local_factor_congruence]
  let f : ℤ →₀ Ω := .single 0 e + ∑ k ∈ Finset.range n, (.single (-(k + 1 : ℕ)) (c k * d ^ (k + 1)) +
    .single (k + 1 : ℕ) (c' k))
  have f1 := T.loc.gaussSum L Ω F t₀ hB X b _ _ hG f.support f
  have f2 : ∑ k ∈ f.support, f k • M.par (S.adj_100 β) ^ k =
      e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.adj_100 β) ^ (k + 1)) := by
    refine (Finsupp.linearCombination_apply Ω (v := fun k : ℤ => M.par (S.adj_100 β) ^ k) f).symm.trans ?_
    simp only [f, map_add, map_sum, Finsupp.linearCombination_single, zpow_zero, zpow_neg, zpow_natCast, binary_component, smul_pow,
      mul_smul, inv_pow]
  rw [map_mul, hu.valuation_eq_one_of_one, mul_one, ← f2, f1, Finset.sup_le_iff] at hμ
  have map_ring_bifiltration_exp_mul_exp : ∀ k, b.1 (f k / μ) ≤ 1 := fun k => by
    rw [map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le
    by_cases h : k ∈ f.support
    · exact hμ k h
    · simp [Finsupp.notMem_support_iff.mp h]
  have lie_bracket_matrix_intertwine : f 0 = e := by
    simp only [f, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finset_sum_apply, add_eq_left]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero]
  have bracket_eq_zero_of_fixed : ∀ k ∈ Finset.range n, f (k + 1 : ℕ) = c' k := fun k hk => by
    simp only [f, Finsupp.add_apply, Finsupp.finset_sum_apply]
    rw [Finsupp.single_eq_of_ne (by omega), zero_add, Finset.sum_eq_single_of_mem k hk fun j _ hj => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero],
      Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same, zero_add]
  refine ⟨((e / μ) • 1 + ∑ k ∈ Finset.range n, (c' k / μ) • M.par (S.adj_100 β) ^ (k + 1)) * u,
    (M.ring hC β).mul_mem (add_mem (cont_diff_at_smul_fderiv_apply _ (lie_bracket_matrix_intertwine ▸ map_ring_bifiltration_exp_mul_exp 0) _ (M.ring hC β).one_mem) (sum_mem fun k hk =>
      cont_diff_at_smul_fderiv_apply _ (bracket_eq_zero_of_fixed k hk ▸ map_ring_bifiltration_exp_mul_exp _) _ (pow_mem mixed_anticommutator_eq_scaled_delta _))) hu.local_section_valuation_estimate, (∑ k ∈ Finset.range n, c k • M.par β ^ k) * u,
    (M.ring hC β).mul_mem (sum_mem fun k _ => cont_diff_at_smul_fderiv_apply _ (c1 k).1 _ (pow_mem x1 _)) hu.local_section_valuation_estimate, ?_⟩
  rw [← smul_mul_assoc, ← mul_assoc, ← add_mul, smul_add, Finset.smul_sum, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  simp only [smul_smul, mul_div_cancel₀ _ mu_ne_zero, mul_smul_comm, ← pow_succ', add_comm]

end w_arith.ValuedFieldExtensions_5.Loc
