module

public import P.ExistsResidueSpecialization_M69465

@[expose] public section

open Finset

namespace Ari_102.FiniteIntegralSum.ResidueDerivationData
open bombieri_lang_height_hypothesis FiniteModularCombinatorics

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  [Inhabited P] (D : ResidueDerivationData P Z Ω)

private theorem push_ne_zero_1 {V V' : Type} {X : V → Type} (h : V → V') {T : (∀ v, X v) → ℚ}
    (hT : T ≠ 0) : Ari_102.push h T ≠ 0 := fun e =>
  hT (funext fun t => by simpa [Ari_102.push] using congrFun e fun _ => t)

theorem exists_bounded_germ_functional : ∃ ψ : HomogeneousDerivationPolynomial ℚ (P ⊕ Z) → ℝ, GermExpressionBound ψ ∧
    (∀ W : HomogeneousDerivationPolynomial ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : IsCompatibleSplitIndex P, x.T ≠ 0 →
      Real.exp (D.F.val x / D.G) ≤ ψ (first_factor_relation_of_product (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : HomogeneousDerivationPolynomial ℚ (P ⊕ Z), tensor_growth_comparison D.O S.f T.f → ψ S ≤ ψ T := by
  obtain ⟨ψ, hψ, hR⟩ := (weighted_filtration_of_integral (D := D)).map_aeval_eq_zero_of_ker_le (valuation_one_1 (D := D))
    ({r | ∃ W : HomogeneousDerivationPolynomial ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)} ∪
      {r | ∃ x : IsCompatibleSplitIndex P, x.T ≠ 0 ∧
        r = (D.φ (push x.y x.T), 1, 1, first_factor_relation_of_product (push (Sum.inl ∘ x.y) x.T))} ∪
      {r | ∃ S T : HomogeneousDerivationPolynomial ℚ (P ⊕ Z), tensor_growth_comparison D.O S.f T.f ∧ r = (1, S, 1, T)}) (by
    rintro _ ((⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨S, T, hST, rfl⟩) U <;> dsimp only <;>
      rw [one_mul]
    · exact measure_le_of_scaled_inclusion (by rw [ResidueDerivationData.u, if_neg hW]; exact Real.exp_pos _) fun r h =>
        (h.exists_residue_specialization (BasedComparisonFamily.sub' (fun _ x => ((), x)) fun _ => (one_mul _).symm)).subgroup_condition_tensor_mul W.f
    · rw [← le_inv_mul_iff₀ (D.functional_pos _)]
      exact measure_le_of_scaled_inclusion (inv_pos.2 (D.functional_pos _)) fun r h =>
        (subgroup_ideal_condition.subgroup_condition_cancel (push_ne_zero_1 x.y hx) (h.exists_residue_specialization (BasedComparisonFamily.sub'
          (fun w a => (a.1 (Sum.elim id (fun _ => default) w), a.2)) fun _ => rfl))).exists_residue_specialization
            (BasedComparisonFamily.sub' (fun _ z => z.2) fun _ => one_mul _)
    · exact measure_le_of_scaled_inclusion one_pos fun r h => by rw [one_mul]; exact h.subgroup_condition_mono_1 hST)
  exact ⟨ψ, hψ, fun W hW => by simpa [hψ.one] using hR _ (Or.inl (Or.inl ⟨W, hW, rfl⟩)),
    fun x hx => by
      simpa [hψ.one, ResidueDerivationData.φ, D.F.push _ _ _ hx] using hR _ (Or.inl (Or.inr ⟨x, hx, rfl⟩)),
    fun S T h => by simpa using hR _ (Or.inr ⟨S, T, h, rfl⟩)⟩

theorem exists_extension_le_projection_coloring : ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.dist_le_of_observable_family_close D.O ∧ G.exi_108 Sum.inl = D.F ∧
    ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hF, orbit_height⟩ := D.exists_bounded_germ_functional
  obtain ⟨F, h_loc_15202⟩ := MonotoneTensorFunctional.pushforward_factor_comparison hψ
  have up : ∀ x : IsCompatibleSplitIndex (P ⊕ Z), D.G * F.val x ≤ mul_volume_ball_le_lintegral_of_circle_average D.F D.w D.σ x := by
    rintro ⟨V, X, T, y⟩
    by_cases hT : T = 0
    · subst hT
      exact (mul_eq_zero_of_right _ (F.zero (X := X) y)).trans_le (projection_action_nonneg _ _ D.nonneg _)
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero_1 y hT)
    have h2 := hu (first_factor_relation_of_product (push y T)) (push_ne_zero_1 y hT)
    rw [ResidueDerivationData.u, if_neg (push_ne_zero_1 y hT)] at h2
    rw [h_loc_15202, ← projection_coloring_push]
    exact (le_div_iff₀' D.growth_constant_pos).1
      ((Real.log_le_iff_le_exp (one_pos.trans_le (hψ.one_le_log_norm_discr_sum _ t ht))).2 h2)
  refine ⟨F.eval_weighted_homogeneous_scale D.G D.growth_constant_pos.le, fun {V} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, ?_, up⟩
  · refine mul_le_mul_of_nonneg_left ?_ D.growth_constant_pos.le
    cases isEmpty_or_nonempty V
    · rw [F.number_field_polynomial_of_local_data S y fun u => isEmptyElim u, F.number_field_polynomial_of_local_data T y fun u => isEmptyElim u]
    rw [h_loc_15202, h_loc_15202]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero_1 y hS)
    exact Real.log_le_log (one_pos.trans_le (hψ.one_le_log_norm_discr_sum _ t ht)) (orbit_height _ _ (h.push y))
  have ext : ∀ A B : MonotoneTensorFunctional P, A.val = B.val → A = B := by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  refine ext _ _ (funext fun x => le_antisymm ((up _).trans_eq (D.projection_action_section x)) ?_)
  rcases x with ⟨V, X, T, y⟩
  by_cases hT : T = 0
  · subst hT
    exact (D.F.zero (X := X) y).trans_le (mul_nonneg D.growth_constant_pos.le (F.nonneg_of_invariant_approximation _))
  have h_loc_2522 := hF (is_term_eval_section T y) hT
  show _ ≤ D.G * F.val (is_term_eval_section T (Sum.inl ∘ y))
  rw [h_loc_15202, ← div_le_iff₀' D.growth_constant_pos, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h_loc_2522)]
  exact h_loc_2522

end Ari_102.FiniteIntegralSum.ResidueDerivationData
