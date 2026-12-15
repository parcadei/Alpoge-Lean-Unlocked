module
public import P.MultivariateEliminationCondition_M58381
public import P.EffectiveFormBoundMono_M85713

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.polynomial_relation_condition_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace multivariate_elimination_condition_3

theorem cubic_le_siegel_generator_step {a : ℕ} {G G' : ℕ → ℕ} (hS : w_arith.V.CoprimeSumHypotheses.SiegelGeneratorStep a G G') (g : ℕ) :
    4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := by
  have h_le_3110 : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold w_arith.V.CoprimeSumHypotheses.power_growth_bound
      calc b ≤ a + b + 2 := by omega
        _ = (a + b + 2) ^ 1 := (pow_one _).symm
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega)))
      (hS.1.2 b)
  have local_valuation_transfer_of_variable_family : ∀ n b, b ≤ G^[n] b := fun n => Function.id_le_iterate_of_id_le h_le_3110 n
  have rational_field_compatibility : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact hS.1.1 (local_valuation_transfer_of_variable_family 8 g)
  have h4 : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ 4 := by
    calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
  have period_pairing_add_left_1 : (g + 2) ^ 4 ≤ w_arith.V.CoprimeSumHypotheses.power_growth_bound a g := by
    unfold w_arith.V.CoprimeSumHypotheses.power_growth_bound
    calc (g + 2) ^ 4 ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
          (by have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2; omega)
  exact h4.trans (period_pairing_add_left_1.trans ((hS.1.2 g).trans (rational_field_compatibility.trans (hS.2 g))))

end multivariate_elimination_condition_3

open multivariate_elimination_condition_3 effective_coset_transfer in
theorem polynomial_elimination_condition_holds_9 : multivariate_elimination_condition_3 := by
  intro a G G' hS g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (complement_jacobian ρ).det ≠ 0 := by rw [pderiv_det_eq_coordinate_det]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := cubic_le_siegel_generator_step hS g
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have h_loc_16671 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, effective_form_bound_mono h_loc_16671 (cleared_numerator_bounded hρ s l),
    effective_form_bound_mono h_loc_16671 (bounded_det_complement_jacobian hρ), hD, jacobian_det_mul_tangent_eq_eval hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((jacobian_det_mul_tangent_eq_eval hT' s l).trans (jacobian_det_mul_tangent_eq_eval hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, bounded_zero_1 _, bounded_of_variable_or_constant _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, coordinate_minor]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, effective_form_bound_mono ?_ (bounded_det_2 _ fun s t => cleared_numerator_bounded hρ s (I t)),
    effective_form_bound_mono ?_ (bounded_finset_prod Finset.univ _ fun t _ => mv_polynomial_mul_bounded_add (bounded_det_complement_jacobian hρ) (degree_coeff_bound_variable (I t))),
    ?_, jacobian_product_mul_coordinate_minor hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end w_arith.Variants_1.PrimeFamilyCompatibility.polynomial_relation_condition_1
