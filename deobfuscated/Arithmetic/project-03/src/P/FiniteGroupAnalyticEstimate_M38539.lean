module

public import P.AnalyticMatrixBoundTransfer_M01925

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

private theorem eq_sum_smul_of_sum_mul_eq_one {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {n : ℕ} (a J : Fin n → K) (w : Fin n → W) (ω : W)
    (hw : ∀ k, w k = J k • ω) (hsum : ∑ k, a k * J k = 1) : ω = ∑ k, a k • w k := by
  simp_rw [hw, smul_smul, ← Finset.sum_smul, hsum, one_smul]

theorem finite_group_analytic_estimate : arithmetic_analytic_bound_2 := by
  intro h_loc_8282 g
  obtain ⟨M₀, h_loc_3537, h⟩ := h_loc_8282 g
  refine ⟨M₀, h_loc_3537, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm b => ?_⟩
  obtain ⟨n, a, J, I, hk, hsum⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm b
  exact ⟨n, a, I, fun k => (hk k).1,
    eq_sum_smul_of_sum_mul_eq_one a J _ _ (fun k => (hk k).2.2) hsum⟩

end w_arith.AbelianHeights_1
