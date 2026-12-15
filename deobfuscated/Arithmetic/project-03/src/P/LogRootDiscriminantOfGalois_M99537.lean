module
public import P.LogRootDiscriminantEstimate_M12235
public import P.HeightOneExtensionCriterion_M78948
public import P.IntermediateFieldGaloisCriterion_M77850
public import P.IntegersGaloisSmulComm_M22954
public import P.SumLogNormLe_M50704
public import P.DedekindExtensionConditionHolds_M98417

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem log_root_discriminant_of_galois (h : galois_extension_condition_1) : log_root_discriminant_bound :=
  log_root_discriminant_estimate height_one_extension_criterion intermediate_field_galois_criterion
    finite_place_bound_holds archimedean_height_condition_holds dedekind_extension_condition_holds_7 h

theorem dedekind_arithmetic_of_galois_extension (hT : number_field_arithmetic_condition_5) (hA : normalized_place_dedekind_condition)
    (h : galois_extension_condition_1) : theta_height_bound_by_prime_set_height :=
  dedekind_of_discriminant_bound hT hA (log_root_discriminant_of_galois h)

end w_arith.AbelianHeights_1
