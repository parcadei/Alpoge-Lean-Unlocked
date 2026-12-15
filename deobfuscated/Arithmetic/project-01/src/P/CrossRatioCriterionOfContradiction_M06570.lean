import P.PullPowAdd_M16985
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial IntermediateField E291425
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators)
variable {κ : Type} [Field κ]

theorem cross_ratio_criterion_of_contradiction (false_of_generating_weights : ∀ {κ : Type} [Field κ] {f : DifferentialLieComparison κ 2} {Y : Set (polynomial_jacobian_condition_1 → κ)}, cross_ratio_in_subfield f → LieGeneratingWeights Y → differential_locus_condition f Y → False) : analytic_extension_of_field_generators := fun trace_minimizer_condition mem h_arg_10047 h_arg_12712 h_arg_7627 κ Ω _ _ _ _ _ _ f d2 P p φ e N Z₂ O kt Y nu cont_diff_at_smul_fderiv_apply cl exi_145 tt fx => by
  have valuation_eq_uniformizer_pow_2 := fun h => false_of_generating_weights h exi_145 fx
  have exi_136 := fun h => (h_arg_7627 κ f d2 kt Y cl h exi_145 tt).resolve_right valuation_eq_uniformizer_pow_2
  have fj := (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous f.section_derivative_matrix_homogeneous f.section_derivative_matrix_ne_zero).1
  by_cases h : respects_degree_bound f f.exists_section_derivative_matrix
  · exact exi_136 ((trace_minimizer_condition κ f d2 h).resolve_right valuation_eq_uniformizer_pow_2)
  obtain ⟨E, hE, deriv_adjoint_exponential, prime_power_coordinate_2⟩ : ∃ E, Prime E ∧ E ∣ f.exists_section_derivative_matrix ∧ ¬ respects_degree_bound f E := by
    by_contra! c
    exact h ⟨fj, fun E a b => (c E a b).2 E a dvd_rfl⟩
  by_cases v : ∀ j, N j {a | aeval (p j a) E = 0}
  swap
  · obtain ⟨j, v⟩ := not_forall.1 v
    obtain ⟨b, hb⟩ := h_arg_12712 κ Ω f d2 P p φ e N Z₂ E j nu hE deriv_adjoint_exponential prime_power_coordinate_2 v
    exact exi_136 ((mem κ f d2 b E hb).resolve_left prime_power_coordinate_2)
  have k : ∀ i j, N j {a | aeval (p j a) ((f.pow i).pull E) = 0} := fun i => by
    induction i with
    | zero => rwa [DifferentialLieComparison.pow_zero_eq_valuation_unit, DifferentialLieComparison.pull_identity]
    | succ i ih =>
      refine fun j => nu.mono j _ _ (fun a ha => ?_) ((nu.pre j _).1 (ih (j + 1)))
      obtain ⟨c, hc⟩ := nu.app j a
      rw [add_comm i 1, pull_pow_add_1, f.pow_one_1] at ha
      exact (congrArg (aeval · _) hc).trans ((aeval_smul_of_homogeneous_3 ((f.pow i).is_homogeneous_pull (fj.integral_condition_of_dvd deriv_adjoint_exponential).2) c _).trans
        (mul_eq_zero_of_right _ ((f.aeval_pull _ _).symm.trans ha)))
  have k' : ∀ u j, N j {a | aeval (p j a) (∏ i ∈ Finset.range u, (f.pow i).pull E) = 0} := fun u j => by
    induction u with
    | zero => exact nu.mono j _ _ (fun a ha => absurd ((map_one _).symm.trans ha) one_ne_zero) (v j)
    | succ u ih =>
      rw [Finset.prod_range_succ]
      exact nu.mono j _ _ (fun a ha => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ha)) (nu.union j _ _ ih (k u j))
  exact (valuation_eq_uniformizer_pow_2 (h_arg_10047 κ f d2 _ O E cont_diff_at_smul_fderiv_apply hE (fj.integral_condition_of_dvd deriv_adjoint_exponential) prime_power_coordinate_2 fun A n u ⟨w, hw⟩ j => nu.mono j _ _ (fun a ha => eq_zero_of_pow_eq_zero
    (n := n) ((map_pow _ _ _).symm.trans ((congrArg _ hw).trans ((map_mul _ _ _).trans (mul_eq_zero_of_left ha _))))) (k' u j))).elim


end AlgebraicCoordinates_1.admissible_local_sections
