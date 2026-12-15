module

public import P.ExistsResidueSpecialization_M69465

@[expose] public section

open Finset

namespace Ari_102.FiniteIntegralSum.ResidueDerivationData
open bombieri_lang_height_hypothesis FiniteModularCombinatorics

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] [Inhabited P]
  (D : ResidueDerivationData P Z Ω)

theorem exists_bounded_germ_functional : ∃ ψ : HomogeneousDerivationPolynomial ℚ (P ⊕ Z) → ℝ, GermExpressionBound ψ ∧ (∀ W : HomogeneousDerivationPolynomial ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : IsCompatibleSplitIndex P, x.T ≠ 0 → Real.exp (D.F.val x / D.G) ≤ ψ (first_factor_relation_of_product (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : HomogeneousDerivationPolynomial ℚ (P ⊕ Z), tensor_growth_comparison D.O S.f T.f → ψ S ≤ ψ T := by
  have drop : ∀ U : HomogeneousDerivationPolynomial ℚ (P ⊕ Z), Ari_102.BasedComparisonFamily U.f (1 * U).f := fun U =>
    Ari_102.BasedComparisonFamily.sub' (fun _ a => ((), a)) fun _ => (one_mul _).symm
  have pad : ∀ U : HomogeneousDerivationPolynomial ℚ (P ⊕ Z), Ari_102.BasedComparisonFamily (1 * U).f U.f := fun U =>
    Ari_102.BasedComparisonFamily.sub' (fun _ => Prod.snd) fun _ => one_mul _
  obtain ⟨ψ, hψ, H⟩ := (weighted_filtration_of_integral (D := D)).map_aeval_eq_zero_of_ker_le valuation_one_1
    {r | (∃ W : HomogeneousDerivationPolynomial ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)) ∨
      (∃ x : IsCompatibleSplitIndex P, x.T ≠ 0 ∧ r = (Real.exp (D.F.val x / D.G), 1, 1, first_factor_relation_of_product (push (Sum.inl ∘ x.y) x.T))) ∨
      ∃ S T : HomogeneousDerivationPolynomial ℚ (P ⊕ Z), tensor_growth_comparison D.O S.f T.f ∧ r = (1, S, 1, T)} (by
      rintro _ (⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨S, T, h, rfl⟩) U <;> simp only [one_mul]
      · exact measure_le_of_scaled_inclusion (D.log_weight_eq_of_ne_zero hW ▸ Real.exp_pos _) fun r hr => (hr.exists_residue_specialization (drop U)).subgroup_condition_tensor_mul W.f
      · have hφ : D.φ (push x.y x.T) = Real.exp (D.F.val x / D.G) := by rw [φ, D.F.push']; rfl
        have move : Ari_102.BasedComparisonFamily (push Sum.inl (push x.y x.T)) (push (Sum.inl ∘ x.y : x.V → P ⊕ Z) x.T) :=
          Ari_102.BasedComparisonFamily.sub' (fun _ a v => a (x.y v) v) fun _ => rfl
        rw [← hφ, ← le_inv_mul_iff₀ (D.functional_pos _)]
        exact measure_le_of_scaled_inclusion (inv_pos.2 (D.functional_pos _)) fun r hr =>
          ((hr.exists_residue_specialization (move.exists_bounded_integer_kernel_generators (Ari_102.BasedComparisonFamily.exists_root_reflection_matrix U.f))).subgroup_condition_cancel (push_ne_zero hx _)).exists_residue_specialization (pad U)
      · exact le_subgroup_minimum fun r hr => homogeneous_derivation_estimate (subgroup_ideal_condition.subgroup_condition_mono_1 h hr))
  refine ⟨ψ, hψ, fun W hW => ?_, fun x hx => ?_, fun S T h => ?_⟩
  · simpa [hψ.one] using H _ (.inl ⟨W, hW, rfl⟩)
  · simpa [hψ.one] using H _ (.inr (.inl ⟨x, hx, rfl⟩))
  · simpa using H _ (.inr (.inr ⟨S, T, h, rfl⟩))

theorem exists_extension_le_projection_coloring : ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.dist_le_of_observable_family_close D.O ∧ G.exi_108 Sum.inl = D.F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hφ, orbit_height⟩ := D.exists_bounded_germ_functional
  obtain ⟨G, hG⟩ := MonotoneTensorFunctional.pushforward_factor_comparison hψ
  have hpos : ∀ x : IsCompatibleSplitIndex (P ⊕ Z), x.T ≠ 0 → 0 < ψ (first_factor_relation_of_product (push x.y x.T)) := fun x hx =>
    let ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hx x.y)
    one_pos.trans_le (hψ.one_le_log_norm_discr_sum _ t ht)
  have hne_106 : ∀ {Q : Type} (H : MonotoneTensorFunctional Q) (x : IsCompatibleSplitIndex Q), x.T = 0 → H.val x = 0 := fun H x hx =>
    (congrArg (fun T => H.val (is_term_eval_section T x.y)) hx).trans (H.zero _)
  have upper : ∀ x, (G.eval_weighted_homogeneous_scale _ D.growth_constant_pos.le).val x ≤ mul_volume_ball_le_lintegral_of_circle_average D.F D.w D.σ x := fun x => by
    by_cases hx : x.T = 0
    · exact (hne_106 _ x hx).trans_le (projection_action_nonneg _ _ D.nonneg x)
    rw [MonotoneTensorFunctional.weighted_scale_apply, hG, ← le_div_iff₀' D.growth_constant_pos, ← projection_coloring_push, Real.log_le_iff_le_exp (hpos x hx)]
    exact (hu _ (push_ne_zero hx _)).trans_eq (D.log_weight_eq_of_ne_zero (push_ne_zero hx _))
  refine ⟨G.eval_weighted_homogeneous_scale _ D.growth_constant_pos.le, MonotoneTensorFunctional.dist_le_of_observable_family_close.eval_weighted_homogeneous_scale (fun {V} _ _ _ _ _ _ S T y _ _ hS hT h => ?_) _ _,
    MonotoneTensorFunctional.ext (funext fun x => le_antisymm ((upper _).trans_eq (D.projection_action_section x)) ?_), upper⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.number_field_polynomial_of_local_data S y fun v => isEmptyElim v, G.number_field_polynomial_of_local_data T y fun v => isEmptyElim v]
    rw [hG, hG]
    exact Real.log_le_log (hpos (is_term_eval_section S y) hS) (orbit_height _ _ (h.push y))
  · by_cases hx : x.T = 0
    · exact (hne_106 _ x hx).trans_le (MonotoneTensorFunctional.nonneg_of_invariant_approximation _ x)
    show _ ≤ D.G * G.val (is_term_eval_section x.T (Sum.inl ∘ x.y))
    rw [hG, ← div_le_iff₀' D.growth_constant_pos, Real.le_log_iff_exp_le (hpos (is_term_eval_section x.T (Sum.inl ∘ x.y)) hx)]
    exact hφ x hx

end Ari_102.FiniteIntegralSum.ResidueDerivationData
