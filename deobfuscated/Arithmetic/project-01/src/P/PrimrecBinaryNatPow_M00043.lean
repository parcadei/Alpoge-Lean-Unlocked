module
public import P.PolynomialDegreeCondition_M07693
public import P.CoreCondition_M32452

@[expose] public section

namespace w_arith.AbelianHeights_1

theorem primrec_binary_nat_pow : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_polynomial_encoding : Primrec scale_bound_1 :=
  primrec_binary_nat_pow.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 2)

theorem primrec_polynomial_encoding_1 : Primrec polynomial_degree_scale :=
  Primrec.nat_mul.comp (Primrec.const 8)
    (primrec_binary_nat_pow.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 3))

theorem primrec_polynomial_operation_3 : Primrec polynomial_size_cutoff_1 :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_binary_nat_pow.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 4))

theorem primrec_binary_polynomial_operation : Primrec₂ separating_element_degree_bound :=
  Primrec.nat_mul.comp Primrec.snd
    (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_polynomial_operation_3.comp Primrec.fst)
      Primrec.fst) (Primrec.const 1))

theorem primrec_polynomial_bound_3 : Primrec₂ polynomial_variable_bound :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp (primrec_polynomial_operation_3.comp Primrec.fst) Primrec.fst)
              (Primrec.const 1))
            primrec_binary_polynomial_operation)
          Primrec.snd)
        Primrec.snd))
    (Primrec.nat_mul.comp Primrec.snd Primrec.fst)

theorem computable_iterated_bound {T : ℕ → ℕ} (hT : Computable T) :
    Computable₂ (iterated_degree_bound_of_nat_map T) :=
  Primrec.nat_add.to_comp.comp Computable.snd
    (Primrec.nat_mul.to_comp.comp (hT.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp primrec_binary_polynomial_operation.to_comp (Computable.const 1)))

theorem computable_combined_bound {T C : ℕ → ℕ} (hT : Computable T)
    (hC : Computable C) : Computable₂ (two_function_iteration_bound T C) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.snd primrec_polynomial_bound_3.to_comp)
      Computable.fst)
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp primrec_binary_polynomial_operation.to_comp (Computable.const 1))
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.fst (hT.comp Computable.fst))
        (hC.comp Computable.fst)))

theorem polynomial_encoding_spec (h₁ : polynomial_degree_condition_18)
    (h₂ : polynomial_coefficient_bound_4) (h₃ : eq_zero_of_low_degree_vanishing_on_system) (h₄ : multivariate_degree_condition_14) :
    polynomial_growth_condition_10 scale_bound_1 polynomial_degree_scale :=
  h₄ h₁ h₂ h₃

theorem polynomial_relation_of_bounds (h₁ : polynomial_degree_condition_18)
    (h₂ : polynomial_coefficient_bound_4) (h₃ : eq_zero_of_low_degree_vanishing_on_system) (h₄ : multivariate_degree_condition_14) :
    polynomial_relation_14 :=
  ⟨scale_bound_1, polynomial_degree_scale, primrec_polynomial_encoding.to_comp,
    primrec_polynomial_encoding_1.to_comp, polynomial_encoding_spec h₁ h₂ h₃ h₄⟩

theorem polynomial_recursion_zero (h₁ : polynomial_degree_condition_18)
    (h₂ : polynomial_coefficient_bound_4) (h₃ : eq_zero_of_low_degree_vanishing_on_system) (h₄ : multivariate_degree_condition_14)
    (h₅ : core_condition) :
    polynomial_parameter_bounds (iterated_degree_bound_of_nat_map scale_bound_1)
      (two_function_iteration_bound scale_bound_1 polynomial_degree_scale) (fun _ _ => 0) :=
  h₅ _ _ (polynomial_encoding_spec h₁ h₂ h₃ h₄)

theorem computable_bound_of_polynomial_hypotheses (h₁ : polynomial_degree_condition_18)
    (h₂ : polynomial_coefficient_bound_4) (h₃ : eq_zero_of_low_degree_vanishing_on_system) (h₄ : multivariate_degree_condition_14)
    (h₅ : core_condition) : exists_computable_polynomial_parameters :=
  ⟨_, _, _, computable_iterated_bound primrec_polynomial_encoding.to_comp,
    computable_combined_bound primrec_polynomial_encoding.to_comp
      primrec_polynomial_encoding_1.to_comp,
    (Primrec₂.const 0).to_comp,
    polynomial_recursion_zero h₁ h₂ h₃ h₄ h₅⟩

end w_arith.AbelianHeights_1
