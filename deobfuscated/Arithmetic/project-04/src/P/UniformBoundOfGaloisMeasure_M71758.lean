import P.StableLiftOfDegreeHeightBounds_M86467
import P.ModelLiftingPrinciples_M74950
import P.ModelLiftingPrinciples_M98665
import P.ModelLiftingPrinciples_M15044
import P.EffectiveFormBombieriLangHeight_M29224
import P.ExistsBoundedQuotientFamily_M11575
import P.NumberFieldValuationBound_M37790
import P.ExistsChartForParameterFiber_M09790
import P.NumberFieldValuationEstimate_M74373
import P.ValuationSubringEqTopOfDimZero_M62411
import P.ExistsCartierDivisorData_M72097

namespace w_arith.HeightTransfer_1

open V.EffectiveForm_1 PolynomialLinearAlgebra_1 PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

theorem degree_height_condition_mono {G₀ G : ℕ → ℕ} (h₀ : Num_100 G) (h_le_7118 : ∀ b, G₀ b ≤ G b) (v : polynomial_submodule_integrality_condition.degree_height_condition_1 G₀) :
    StableLiftFamily (jump_1^[11] G) fun H => height_bound_condition H ∧ polynomial_eval_log_height_bound H := by
  have t := valuation_criterion_of_polynomial_bounds_1 (h₀.prime_power_window_iterate_jump_1 3) fun _ h => effective_bound_condition_holds _ _ ⟨h₀, h⟩
  have le := fun b => ((h_le_7118 b).trans (h₀.iterate_jump_le_add 0 3 b)).trans ((h₀.prime_power_window_iterate_jump_1 3).le_jump_of_two_iterate_bounds b)
  have h_loc_7841 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [h_loc_7841]
  generalize jump_1 (jump_1^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jump_1.jump_1.jump_1.jump_1
  have up := fun b => (((h₄.le_jump_of_two_iterate_bounds b).trans (h₄.jump_1.le_jump_of_two_iterate_bounds b)).trans (h₄.jump_1.jump_1.le_jump_of_two_iterate_bounds b)).trans
    (h₄.jump_1.jump_1.jump_1.le_jump_of_two_iterate_bounds b)
  have small := Cone.stable_lift_family_of_lifting_principles t residue_model_polynomial_vector_condition.model_lifting_principles_1 Cone.model_lifting_principles_1
  have exists_bihomogeneous_coordinates := (((t.exists_bihomogeneous_coordinates.next h₄).next h₄.jump_1).next h₄.jump_1.jump_1).next h₄.jump_1.jump_1.jump_1
  generalize jump_1 (jump_1 (jump_1 (jump_1 H))) = K at h₈ up small exists_bihomogeneous_coordinates
  have is_term_sum := h₈.stable_lift_family_succ 0 fun _ h => number_field_valuation_bound_22 G₀ _ _ (fun b => (le b).trans (up b)) h (exists_bihomogeneous_coordinates.at h₈ 0) v
  have cont_diff_at_smul_fderiv_apply := h₈.stable_lift_family_succ 1 fun _ h => local_valuation_bound_holds _ _ h (exists_bihomogeneous_coordinates.at h₈ 1) (small.at h₈ 1)
  have theta_valuation_criterion := (h₈.stable_lift_family_succ 2 fun _ h => number_field_valuation_estimate_16 _ _ h (is_term_sum.at h₈ 2) (cont_diff_at_smul_fderiv_apply.at h₈ 2)).next h₈
  have h₉ := h₈.jump_1
  have h_loc_21993 := (exists_bihomogeneous_coordinates.next h₈).at h₉ 0
  have tr := h₉.jump_1.stable_lift_family_succ 0 fun _ h => core_hypothesis_23 _ _ _ h₉ h h_loc_21993
    (number_field_height_bound_holds _ _ (polynomial_relation_of_dedekind_hypotheses t.lift t.etale t.dual t.ext _ h₉ h_loc_21993)) (theta_valuation_criterion.at h₉ 0)
  exact fun H' h => ⟨((theta_valuation_criterion.next h₉).next h₉.jump_1) H' h, (tr.next h₉.jump_1) H' h⟩

theorem uniform_bound_of_galois_measure : ExplicitInequalities_1 := by
  have eq : const = jump_1^[11] polynomial_submodule_integrality_condition.iterated_degree_bound_2 := by
    rw [const, polynomial_submodule_integrality_condition.iterated_degree_bound_2, V.EffectiveHeightBounds.field_computation_bound, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump_1^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact effective_form_bombieri_lang_height _ ih
  have h := degree_height_condition_mono (G := polynomial_submodule_integrality_condition.iterated_degree_bound_2) (Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1.computability_principle_1.1.prime_power_window_iterate_jump_1 3) (fun _ => le_rfl)
    polynomial_submodule_integrality_condition.uniform_bound_of_galois_measure.2.2.1
  rw [ExplicitInequalities_1, eq]
  exact ⟨all _ polynomial_submodule_integrality_condition.uniform_bound_of_galois_measure.2.1 11, h _ fun _ => le_rfl⟩

end w_arith.HeightTransfer_1
