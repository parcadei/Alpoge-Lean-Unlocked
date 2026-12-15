module
public import P.ExistsCompatiblePeriodEvaluation_M05176
public import P.FormallyEtaleDerivationExtension_M36704
public import P.ExtendedMeasureBound_M48884
public import P.IsFractionRingOfLe_M68239
public import P.PlaceOrderNonnegOfValuationLeOne_M45043
public import P.NumberFieldPrimeBound_M22862
public import P.FunctionFieldModelCriterion_M12947
public import P.BaseChangeSmulCompatibility_M18769
public import P.ExistsPowMulValuationLeOne_M28461
public import P.DedekindFieldConditionHolds_M29730
public import P.HeightOnePrimeBound_M86545
public import P.ProdEmbeddingNormEqAbsNorm_M13918
public import P.MatrixDifferentialEstimate_M39149
public import P.ThetaSeriesTermNormBound_M08770
public import P.MemThetaIdealIff_M84338
public import P.AnalyticDedekindEstimate_M85321

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain MvPolynomial

theorem period_relation_ideal_prime : number_field_integrality_condition_6 :=
  analytic_dedekind_estimate matrix_differential_estimate_1

theorem dedekind_matrix_field_criterion : arithmetic_lattice_condition_1 :=
  matrix_field_property

theorem dedekind_matrix_field_property : period_variable_not_mem_relation_ideal :=
  matrix_field_property_1

theorem exists_compatible_period_evaluation {g : ℕ} (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel_1 τ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
      period_evaluation_compatible L i τ M F ρ :=
  exists_compatible_period_evaluation_1 period_relation_ideal_prime M L i τ hτ

theorem dedekind_domain_condition_holds : relative_prime_height_set_nonempty :=
  dedekind_order_bound height_one_valuation_condition_1

namespace AffineFunctionFieldModel

variable {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

theorem lang_silverman_constant_smul (hs : local_height_change_by_place_order) (m : AffineFunctionFieldModel L K g) (c : L) (hc : c ≠ 0)
    (hfin : (Function.support m.local_height_contribution).Finite)
    (com_102 : ∀ w, m.local_height_contribution w ≠ ⊤ ∧ m.local_height_contribution w ≠ ⊥) (hreg : m.Regular_1) :
    (m.smul c hc).lang_silverman_constant = m.lang_silverman_constant :=
  local_height_sum_of_finite_support height_one_prime_bound_7 sum_log_embedding_norm_eq_log_abs_norm
    number_field_prime_bound_4 extended_measure_bound_1 hs m c hc hfin com_102 hreg

theorem lang_silverman_constant_eq_1 (hc : archimedean_contribution_eq_of_compatible) (m m' : AffineFunctionFieldModel L K g)
    (h_loc_19963 : m.compatible_model_relation m') : m.lang_silverman_constant = m'.lang_silverman_constant :=
  lang_silverman_constant_eq_of_compatible number_field_model_theorem field_algebra_result
    (dedekind_specialization_condition_holds dedekind_field_condition_holds_4) hc m m' h_loc_19963

end AffineFunctionFieldModel

theorem exists_embedded_theta_coordinates (hR : number_field_local_hypothesis_1) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
        embedded_coordinate_condition i (theta_value_at_level M τ) y →
        ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
          period_evaluation_compatible L i τ M F ρ ∧ ∃ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 :=
  embedded_theta_coordinate_condition period_relation_ideal_prime hR g

end w_arith.AbelianHeights_1
