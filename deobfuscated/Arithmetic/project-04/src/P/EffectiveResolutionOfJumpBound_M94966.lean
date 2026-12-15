import P.IsComputable_M56867
import P.PolynomialLiftingPrinciples_M69451
import P.NumberFieldPolynomialConditionHolds_M47933

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds Moc_101

private theorem effective_resolution_of_jump_bound {A G : ℕ → ℕ} (base : uniform_growth_bound_1 A) (k : ℕ)
    (hG : ∀ b, jump_1^[k] A b ≤ G b) : EffectiveResolutionBounds G :=
  base.2.1 G fun b => by
    have h := base.1.iterate_jump_le_add 0 k b
    rw [Nat.zero_add] at h
    exact h.trans (hG b)

private theorem lift_iterate_of_jump_le {K G : ℕ → ℕ} (hK : Num_100 K) (hG : ∀ b, jump_1 K b ≤ G b) :
    Lift K^[99] G := by
  refine ⟨hK.iterate (by norm_num), fun b => ?_⟩
  have e : 99 * 99 = 99 ^ 2 := by norm_num
  rw [← Function.iterate_mul, e]
  exact (hK.iterate_pow_le_jump (by norm_num) b).trans (hG b)

theorem computable_bound_of_effective_heights : computability_condition_19 → w_arith.V.EffectiveHeightBounds.computable_field_condition_2 → computable_bound_condition_2 := by
  intro all pow_dvd_of_mem_sup_span A base G' hG'
  have hK : Num_100 (jump_1^[9] A) := base.1.prime_power_window_iterate_jump_1 9
  have uniform_paired_coordinate_condition_of_lifting : minimal_polynomial_growth_condition (jump_1^[9] A) := all A base _ fun _ => le_rfl
  have h_loc_12937 : EffectiveResolutionBounds (jump_1^[9] A) := effective_resolution_of_jump_bound base 9 fun _ => le_rfl
  have h_loc_2232 : EffectiveResolutionBounds (jump_1^[9] A)^[99] :=
    effective_resolution_of_jump_bound base 9 fun b => by
      have h := hK.iterate_le_size_add_mul (i := 1) (j := 99) (b := b) (b' := b) (by norm_num) le_rfl
      rw [Function.iterate_one] at h
      exact h
  have h_loc_2126 : log_height_discriminant_estimate (jump_1^[9] A)^[99] :=
    AlgebraicComputation.adjoin_height_bounds.quot _ _ ⟨hK, fun _ => le_rfl⟩ h_loc_12937.stable_lift_resolution_of_section_frames.2.2.1 uniform_paired_coordinate_condition_of_lifting.1
  have lift : Lift (jump_1^[9] A)^[99] G' := lift_iterate_of_jump_le hK fun b => by
    have h := hG' b
    rw [Function.iterate_succ_apply'] at h
    exact h
  exact pow_dvd_of_mem_sup_span w_arith.V.ValuationIntegralityCriterion.number_field_polynomial_condition_holds_11 _ _ lift h_loc_2126 h_loc_2232.exists_finsupp_finite_place_exponents h_loc_2232.selected_monomial_transform

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
