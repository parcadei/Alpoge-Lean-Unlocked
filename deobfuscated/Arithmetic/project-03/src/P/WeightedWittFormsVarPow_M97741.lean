module
public import P.CoeffZeroAeval_M08028
public import P.CompatiblePresentationOfGapBasis_M18940

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial valuation_level_condition.SquareZeroPolynomials

theorem weighted_witt_forms_var_pow {p : ℕ} [Fact p.Prime] {k D : Type} [Field k]
    (x : D → WittCoordinateLift p (standard_cone.θ ⊕ standard_cone.η) k) (g w : ℕ)
    (hx : ∀ j, (x j (.inl ())).coeff 0 ^ w ≠ 0) :
    standard_cone.WeightedWittForms x g w fun _ => rename (constant_degree_atlas standard_cone) (X (.inl ()) ^ w) where
  homogeneous _ := rename_weighted_homogeneous p <| by
    simpa [Cone.weighted_norm_mul_le] using (isWeightedHomogeneous_X k standard_cone.weighted_norm_mul_le (.inl ())).pow w
  polynomial_cost_le_iterate _ := by
    refine le_trans (Finset.sup_le fun d hd => ?_) (Nat.zero_le g)
    exact (rename_weight_zero _ (mem_support_iff.mp hd)).le
  exists_ne_zero j := ⟨(), (eval_rename_constant_degree (𝒞 := standard_cone) (x j) _).trans_ne (by
    simpa only [map_pow, aeval_X] using hx j)⟩
  cross _ _ _ _ _ _ _ := rfl
  scale _ _ _ y _ _ t ht := by
    refine (eval_rename_constant_degree (𝒞 := standard_cone) _ _).trans
      (Eq.trans ?_ (eval_rename_constant_degree (𝒞 := standard_cone) y _).symm)
    simp only [coeff_zero_pow_mul ht]

theorem jacobian_level_one : standard_cone.jacobian_level_condition 1 := by
  have bounded_field_representation_one : ∀ a, |(1 : MvPolynomial (standard_cone.θ ⊕ standard_cone.η) ℤ).coeff a| ≤ ((1 : ℕ) : ℤ) := by
    intro a
    rw [coeff_one]
    split_ifs <;> simp
  refine ⟨∅, Empty.elim, by simp, by simp, by simp, fun y => y.elim, by simp, by simp, by simp,
    by simp, fun y => y.elim, by simp, fun _ => ⟨by simp, bounded_field_representation_one⟩, fun _ => ⟨by simp, bounded_field_representation_one⟩,
    fun _ i => by simp⟩

theorem degree_growth_zero (g : ℕ) : standard_cone.polynomial_degree_growth_condition g 0 0 fun _ => 0 := by
  intro d p _ _ x _
  have h := weighted_witt_forms_var_pow x g 0 (by simp)
  exact ⟨_, fun f => ⟨by simpa using h.homogeneous f, by simp, h.polynomial_cost_le_iterate f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem not_degree_growth_zero_one (g : ℕ) (p₀ : ℕ → ℕ) :
    ¬ standard_cone.polynomial_degree_growth_condition g 0 1 p₀ := by
  intro h
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (p₀ 1 + 1)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨P, hP, eva_108, -⟩ := h 1 p hp (fun _ _ => 0)
    fun _ => ⟨fun G hG => by rw [Ideal.mem_bot.1 hG, map_zero], (), by simp⟩
  obtain ⟨f, hf⟩ := eva_108 0
  refine hf ?_
  have h0 : (P f).coeff 0 = 0 := by
    by_contra hc
    simpa using (hP f).1 hc
  have hz : (fun v : RelationTerm standard_cone.depth =>
      (0 : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)).coeff v.1.2) = fun _ => 0 := by
    funext v
    simp
  rw [ev, hz, aeval_zero', constantCoeff_eq, h0, map_zero]

end w_arith.AbelianHeights_1.ExplicitInequalities_1
