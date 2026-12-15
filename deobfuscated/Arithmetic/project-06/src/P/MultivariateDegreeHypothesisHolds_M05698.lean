module
public import P.CoordinateRelationTerm_M49725

@[expose] public section

namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open Fintype (card)

theorem multivariate_degree_hypothesis_holds : multivariate_degree_hypothesis := by
  intro hU hlo_166 eva_108 h_mem_816 h_loc_17562 hch h_loc_18314 hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (reindex_witt_polynomial e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold reindex_witt_polynomial
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, h_loc_6048, h_mem_2276⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (reindex_witt_polynomial e ρ) hf
  obtain ⟨q, tan_101, hc, ht, hw, h_arg_11417, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 h_loc_18314 η h_loc_6048 hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (block_coordinate_index p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨reindex_integral_polynomial_model p K e (2 ^ l) (l + 10 * g + 10) q, eva_108 p K _ _ e _ _ q ht' tan_101,
    hlo_166 p K _ _ e _ _ q hc ht', h_mem_816 p K σ ν ρ l y _ _ e η h_mem_2276 q ht' hw hk, ?_⟩
  exact h_loc_17562 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw h_arg_11417

end w_arith.V.CoprimeSumHypotheses
