module
public import P.BinaryFormEqZeroOfEval_M70360
public import P.TopComponentDvdOfDvd_M38845

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

theorem prime_field_condition_11 : binary_map_forms_rel_prime := fun F _ δ f =>
  rel_prime_of_no_common_projective_zero_1 F (f.form 0) (f.form 1) δ δ (f.homogeneous 0) (f.homogeneous 1)
    fun x h₀ h₁ => f.coprime x fun e => by fin_cases e <;> assumption

end w_arith.uniform_boundedness_of_preperiodic_points
