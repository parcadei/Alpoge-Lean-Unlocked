module
public import P.DedekindPrimeCondition_M84706
public import P.PeriodCoordinateLocus_M72827
public import P.PeriodRelationIdealPrime_M90532
public import P.StableUnderBaseChangedEndomorphism_M99292
public import P.DedekindLocalConditionHolds_M02187

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem polynomial_of_arithmetic_analytic (hD : theta_ratio_derivative_polynomial) (hT : period_function_algebra_trdeg_bound)
    (hG : period_coordinate_rank_of_nonvanishing) (blo_104 : period_locus_analytic_of_rank) (hK : period_locus_local_of_analytic)
    (hO : analytic_field_condition_of_local_period_loci) (hAn : matrix_function_bound_1) (h_loc_10636 : algebraic_linear_relation_condition)
    (h_loc_392 : arithmetic_analytic_condition) : analytic_number_field_condition_3 := by
  refine hO hAn h_loc_10636 fun g => ?_
  obtain ⟨M₁, hM₁, h₁⟩ := hG hD hT g
  obtain ⟨M₂, hM₂, h₂⟩ := h_loc_392 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hd τ hτ b z₀ => ?_⟩
  obtain ⟨I, hI⟩ := h₂ M hM ((Dvd.intro_left M₁ rfl).trans hd) τ hτ b z₀ z₀.2
  exact hK hAn g M τ hτ b z₀
    (blo_104 hAn g M τ hτ b z₀ I hI (h₁ M hM ((Dvd.intro M₂ rfl).trans hd) τ hτ b z₀ I hI))

theorem polynomial_conditions_of_threshold (h_arg_7791 : dedekind_prime_condition_31)
    (h_arg_4676 : ideal_norm_condition_12) (hL : finite_place_local_height_lower_bound)
    (hAlg : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      uniform_model_condition g M hM) :
    dedekind_field_hypothesis_6 ∧ eventually_nonneg_local_height_condition :=
  ⟨h_arg_7791 hL dedekind_arithmetic_condition_holds_7 number_field_base_change_1 dedekind_local_condition_holds hAlg,
    h_arg_4676 hL dedekind_arithmetic_condition_holds_7 number_field_base_change_1 dedekind_local_condition_holds hAlg⟩

end w_arith.AbelianHeights_1
