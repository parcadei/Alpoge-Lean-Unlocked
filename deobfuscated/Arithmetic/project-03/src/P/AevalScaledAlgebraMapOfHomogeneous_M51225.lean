module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.ExistsRatioOfLinearCombinations_M04434

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual

open MvPolynomial Filter DifferentialCoordinateSystem

namespace derivation_rank_realization

theorem aeval_scaled_algebra_map_of_homogeneous {σ A : Type} [CommRing A] [Algebra base_field A] {P : MvPolynomial σ base_field} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    aeval (fun c => a * v c) P = a ^ d * aeval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hs]
  ring

end derivation_rank_realization

open derivation_rank_realization in
public theorem intermediate_field_criterion_2 : core_condition_upsilon := by
  intro hP _ g M hM τ hEven hτ
  obtain ⟨-, -, -, -, -, hθ⟩ := hP g M hM τ hEven hτ
  obtain ⟨z, hz'⟩ := (dense_of_mem_residual (eventually_residual_theta_condition (J := Unit) τ fun c => (hθ c).1)).nonempty
  have hz : theta_parameter_condition_1 M τ z := hz'
  have h0 : the_102 M τ (z ()) (standard_derivation_conditions hM) ≠ 0 := hz.theta_value_ne_zero_of_exists (hθ _).2 ()
  let F := IntermediateField.adjoin base_field (Set.range (DifferentialCoordinateSystem.evaluation_coordinate hM τ (z ())))
  let x : Der_100 g M → F := fun c => ⟨DifferentialCoordinateSystem.evaluation_coordinate hM τ (z ()) c, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩
  refine ⟨F, inferInstance, inferInstance, x, ?_, ?_, ?_⟩
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  · apply Subtype.ext
    rw [OneMemClass.coe_one]
    exact div_self h0
  · intro P d h_loc_13041
    have hcoe := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := base_field) (f := x) F.val) P
    have h_loc_12721 : (fun c => F.val (x c)) =
        fun c => (the_102 M τ (z ()) (standard_derivation_conditions hM))⁻¹ * the_102 M τ (z ()) c := by
      funext c
      exact div_eq_inv_mul _ _
    rw [h_loc_12721, aeval_scaled_algebra_map_of_homogeneous h_loc_13041] at hcoe
    rw [← map_eq_zero_iff F.val Subtype.val_injective, AlgHom.comp_apply] at *
    rw [show F.val (aeval x P) = _ from hcoe, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero h0)),
      mem_period_ideal_iff]
    constructor
    · intro h w
      rcases hz (rename (fun c => ((), c)) P) with h' | h'
      · simpa [aeval_rename, Function.comp_def, DifferentialCoordinateSystem.period_derivative_value] using h' fun _ => w
      · exact absurd (by simpa [aeval_rename, Function.comp_def, DifferentialCoordinateSystem.period_derivative_value] using h) h'
    · intro h
      exact h (z ())

end w_arith.AbelianHeights_1.Dual
