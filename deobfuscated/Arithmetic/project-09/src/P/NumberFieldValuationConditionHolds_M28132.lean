module
public import P.PoleBoundData_M68380
public import P.SumSmulDerivationApply_M67277
public import P.NumberFieldEvaluationBound_M80681
public import P.PolynomialRepresentationHeightBound_M79912

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights
open MvPolynomial lifted_basis_number_field_valuation_condition

theorem number_field_valuation_condition_holds_5 : lifted_basis_number_field_valuation_condition := by
  intro G G' hL h_loc_2020 h_arg_10365 h_arg_10377
  refine ⟨fun h_loc_9818 => ?_, fun h_loc_9818 => ?_⟩ <;>
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    obtain ⟨b, δ, hδ, hD, h_loc_2086⟩ := exists_derivation_basis_jacobian P T hB.1
    have hq' : ∀ i, q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i) := fun i => by
      rw [← hq i]
      field_simp
    first
      | exact lift_pair_polynomial_size_bound hL h_loc_2020 h_arg_10365 h_arg_10377 h_loc_9818 g (pair_with_derivation_basis P b) T m k N _ p _ hD
          (jacobian_scaling_height h_loc_2086 hB) (matrix_convexity_change_basis h_loc_2086 hF) hq' F y hy
      | exact lift_pair_auxiliary_estimate hL h_loc_2020 h_arg_10365 h_arg_10377 h_loc_9818 g (pair_with_derivation_basis P b) T m k N _ p _
          hD
          (jacobian_scaling_height h_loc_2086 hB) (matrix_convexity_change_basis h_loc_2086 hF) hq' F y hy

end w_arith.NumberFieldProjectiveHeights
