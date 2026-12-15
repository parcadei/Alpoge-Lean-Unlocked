import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
open MvPolynomial NumberField Module Matrix Height w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2
open Fintype (card)

private theorem sq_le_polynomial_size_bound (a β : ℕ) : a ^ 2 ≤ polynomial_size_bound_4 a β := by
  unfold polynomial_size_bound_4
  have h₁ : a ^ 2 ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) h₁)

private theorem valuation_bound_sq_le_quadratic_growth (a β : ℕ) : valuation_exponent_bound 0 (polynomial_size_bound_4 a β) ^ 2 ≤ quadratic_growth_sequence a β := by
  unfold quadratic_growth_sequence
  have h : 1 ≤ valuation_exponent_bound 0 (polynomial_size_bound_4 a β) := Nat.one_le_two_pow
  exact Nat.pow_le_pow_right h (by norm_num)

private theorem empty_derivation_jacobian_ne_zero (K : Type) [Field K] [CharZero K] (x : Fin 0 → K) :
    der_108 (Fin.elim0 : Fin 0 → Derivation ℚ K K) x ≠ 0 := by
  unfold der_108
  simp [Matrix.det_isEmpty]

theorem finite_number_field_condition_3 : arithmetic_reconstruction_condition := by
  intro hlift h_le_2285 hreg ring_hom_ext_of_surjective_mod hrows hbasis F σ _ _ _ a β X L r 𝒢 𝒢' ε c ξ hX hs hσ hR hT hc he hU halg
  have hcard : 𝒢'.s ≤ 𝒢.s := by
    simpa using Fintype.card_le_of_surjective _ he
  have hy : ∀ k, 𝒢'.EquivariantDomainMap X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) ((ε.j ∘ c) k) ∧
      ∃ q : ℚ, 𝒢'.z.val ((ε.j ∘ c) k) = q := by
    intro k
    refine ⟨(hreg F 𝒢' 0 X L).1 _ _ _ (by omega) le_rfl (Nat.le_add_right _ _)
      (ring_hom_ext_of_surjective_mod.1 ℚ F 𝒢 𝒢' ε X L _ (hc k)), 𝒢.z.val (c k), ?_⟩
    rw [Function.comp_apply, (ε.val _ (hc k).1).2, eq_ratCast]
  have height_bihomogeneous_le : LinearIndependent F (𝒢'.exists_complementary_rank_minor (𝒢'.D ∘ ε.e) (ε.j ∘ c)).row := by
    refine hrows F 𝒢' (Fin 𝒢.s) _ ε.e (ε.j ∘ c) ε.e.injective fun k => ?_
    obtain ⟨m, hm⟩ := hT k
    exact ⟨m, by simp [hm, ε.coord]⟩
  have h_loc_1699 : bounded_algebraic_relation_1 (polynomial_size_bound_4 a β) (ε.j ∘ c) (ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r)) ξ := by
    have h : ξ ∘ (Fin.elim0 : Fin 0 → σ ⊕ Fin r) = Fin.elim0 := funext fun i => i.elim0
    rw [h]
    exact halg
  exact hlift F 𝒢' (polynomial_size_bound_4 a β) (quadratic_growth_sequence a β) X (L + submodule_dimension_bound_of_span (quadratic_growth_sequence a β) 1) 0 (σ ⊕ Fin r)
    (σ × Fin (finrank ℚ F)) (Fin 𝒢.s) ξ (ε.j ∘ c) Fin.elim0 Fin.elim0 (𝒢'.D ∘ ε.e)
    (valuation_bound_sq_le_quadratic_growth a β) (hcard.trans (hs.trans (sq_le_polynomial_size_bound a β)))
    (h_le_2285 F 𝒢 𝒢' ε _ X _ 6 he hR) hU (hbasis hreg ℚ F 𝒢 𝒢' ε X _ he hX)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact hσ.trans (sq_le_polynomial_size_bound a β)) hy
    (fun k => k.elim0) (fun i => i.elim0) (empty_derivation_jacobian_ne_zero _ _) height_bihomogeneous_le h_loc_1699

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
