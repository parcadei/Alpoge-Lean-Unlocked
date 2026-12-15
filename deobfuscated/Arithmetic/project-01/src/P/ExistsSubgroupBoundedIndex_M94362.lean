import P.TorsionBound_M63091
import P.TorsionLatticeCriterion_M37848

namespace NumberFieldEmbeddings_1

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module finite_place_sum finite_place_sum.ControlledFiberMap IdealMatrices

open private exists_matrix_and_linear_forms torsion_lattice_criterion from P.TorsionLatticeCriterion_M37848

theorem exi_125 {t : ℕ} {K : Eff_100.Equ_100} [NumberField K] (A : Eff_100.Abe_100 K)
    (ht : Eff_100.dim A + finrank ℚ K ≤ t) : ∃ (Γ : _) (X : ComplexTorusAction (8 * Eff_100.dim A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ torsion_growth_bound t ∧
        {P : Eff_100.TranslatedThresholdFamily A | IsOfFinAddOrder P ∧ ∀ s : Eff_100.compatible_group_actions K, s • P = P}.encard ≤ X.nor_100.encard := by
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨_, _, X, π, k⟩ := torsion_uniformization (g := Eff_100.dim A) (commuting_span_involution_bound A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := exists_matrix_and_linear_forms (n := Fin (8 * Eff_100.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, log_106, -⟩ := exi_133 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_loc_9582 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := indexed_polynomial_row.finite_torsion_kernel is_dependent_over_set.encard_ge_of_short_vector (commuting_span_involution_bound A) h_loc_9582
  obtain ⟨L, _, le₂, logarithmic_constant_1, fix⟩ := torsion_action_of_finite_stabilizer
    ((DistribMulAction.toAddMonoidEnd (compatible_group_actions K) (PairedCoreHypotheses.TranslatedThresholdFamily (commuting_span_involution_bound A))).comp (int_106.exists_residue_specialization le₁)) fin
    ((is_dependent_over_set.encard_ge_of_short_vector _ (commuting_span_involution_bound A) _ h_loc_9582).2.le.trans (Nat.pow_le_pow_right h_loc_9582.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((indexed_polynomial_row.exists_finite_fixing_set_of_finite fin).imp fun S k γ => k (int_106.exists_residue_specialization le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.lifted_constraint_subspace (le₁.trans le₂) fun γ => lift _ ⟨(fix (int_106.exists_residue_specialization le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, exists_kernel_vector_or_bounded_multiplier, int_109⟩ := torsion_lattice_criterion Y
  choose! a ha using k.exists_theta_mem_mul_with_smul_identity
  refine ⟨_, Z, index_ne_zero_and_le_finrank.1, index_ne_zero_and_le_finrank.2.trans (logarithmic_constant_1.trans (Nat.mul_le_mul_left _ (log_106.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => int_109 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, exists_kernel_vector_or_bounded_multiplier, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end NumberFieldEmbeddings_1
