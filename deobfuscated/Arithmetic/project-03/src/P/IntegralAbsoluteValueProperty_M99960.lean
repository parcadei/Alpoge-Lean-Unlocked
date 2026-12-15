module
public import P.FiniteIndexData_M81242
import P.EquivariantDomainMapMono_M14132
import P.SizedCoordinate_M17076
import P.SumSmulDerivationApply_M25826
import P.MultivariatePolynomialCondition_M15226
import P.CoefficientHeightOptionCoeffLe_M34626
import P.ComplementExponentNone_M97265
import P.IterateProductLeIterate_M93488
import P.DerivationMvPolynomialAeval_M20786
import P.IteratedGrowthLowerBound_M74743
import P.NegligibleHeightMono_M16168
import P.NatAbsCoeffLeOfUnitTorusBound_M14345

@[expose] public section

namespace w_arith.V.number_field_polynomial_2

theorem integral_absolute_value_property : integral_absolute_value_condition_6 := by
  intro h_arg_3723 h_loc_10313 F _ _ 𝒢 a X L
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := polynomial_coefficient_condition_holds h_arg_3723
  have exists_mvpolynomial_of_bivariate := multivariate_polynomial_condition_46 h_loc_10313
  refine ⟨fun X' L' f h₁ h₂ h₃ hf ↦ equivariant_domain_map_mono_2 F 𝒢 X L X' L' f h₁ h₂ h₃ hf,
    fun hX ↦ polynomial_degree_upper_bound F 𝒢 X L hX, parabolic_lie_automorphism_exp_of_nilpotent_ad F 𝒢,
    fun ι _ y P h₁ h₂ h₃ h₄ h₅ h₆ ↦ exists_mvpolynomial_of_bivariate F 𝒢 a X L ι y P h₁ h₂ h₃ h₄ h₅ h₆, ?_,
    fun f v h₁ h₂ h₃ ↦ polynomial_specialization_8 equivariant_domain_map_mono_2 polynomial_degree_upper_bound parabolic_lie_automorphism_exp_of_nilpotent_ad exists_mvpolynomial_of_bivariate polynomial_variable_estimate
      equivariant_domain_map_inv_of_nonvanishing polynomial_specialization_9 polynomial_support_estimate_2 F 𝒢 a X L f v h₁ h₂ h₃, ?_⟩
  · intro f hR hf
    have hX : 1 ≤ X := le_trans (by norm_num) hR.2.2.1
    have eva_108 := polynomial_variable_estimate F 𝒢 a X L f hR hf
    exact ⟨eva_108, equivariant_domain_map_inv_of_nonvanishing F 𝒢 X L f hX hf eva_108⟩
  · intro L' J hD
    refine ⟨(proof_of_polynomial_degree_bound F 𝒢 a X L L' J hD).1, fun a₁ L₁ L₁' h₁ h₂ h₃ ↦
      ⟨fun h₄ ↦ (proof_of_polynomial_degree_bound F 𝒢 a X L L' J hD).2 a₁ L₁ L₁' h₁ h₂ h₃ h₄,
        fun k hk ↦ (polynomial_specialization_theorem F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).1 hk,
        fun k hk ↦ (polynomial_specialization_theorem F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).2 hk⟩⟩

end w_arith.V.number_field_polynomial_2
