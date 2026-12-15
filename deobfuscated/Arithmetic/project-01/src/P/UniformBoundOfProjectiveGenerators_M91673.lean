import P.DifferentialWeierstrassCoordinates_M32608
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.LeMulPowSuccOfDivLe_M19072
import P.ValuedMatrixCriterion_M03370

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.PolynomialSubmodule_1
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (DifferentialGeneratingSystem exists_section_derivative_matrix)
open DynamicalSetting_1 (base_field)

theorem uniform_bound_of_projective_generators (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_locally_bounded_ratio : UniformBounds_1.valuation_comparison_principle_1) (finite_bound_of_analytic_condition : UniformBounds_1.etale_solution_closure_laws) : UniformBounds_1.paired_orbit_test_and_nontriviality := by
  intro W R L σ _ _ _ _ _ z s r G H s0 evaluate_relation_family bounded_degree_functions D exists_valuation_comparison_family
  have fr : ∀ {z : σ → L} {D}, OrthogonalTripotentDecomposition (k := base_field) z D → DifferentialGeneratingSystem (k := base_field) z D := fun h => ⟨h.dual, h.tb.1, h.fin, h.coefficient_property_of_finite_expansion⟩
  obtain ⟨M, weighted_polynomial_value, polynomial_size_bound_5, exi_136⟩ := exists_local_analytic_factorization (fun M : Submodule base_field L => ValuedFieldExtensions_3.valuation_tuple_relation.Num_100 W z s G {r} (fun _ => H) M)
    (ValuedFieldExtensions_3.valuation_tuple_relation.estimate_of_single_depth_weight ValuedFieldExtensions_3.valuation_tuple_relation.exists_map_of_projective_relations ValuedFieldExtensions_3.valuation_tuple_relation.valuation_lifting_condition_holds_1 W R L σ z D s G {r} (fun _ => H) (fr exists_valuation_comparison_family) s0 evaluate_relation_family fun _ => bounded_degree_functions)
  refine ⟨M, weighted_polynomial_value, polynomial_size_bound_5, fun Ω _ _ _ _ _ U fU h_loc_10033 => ?_, fun O bounded_complexity_of_uniform_implication a β hβ hy g hg => ?_⟩
  · have h := ValuedFieldExtensions_3.valuation_tuple_relation.mat_100 W R L σ z D s G {r} (fun _ => H) (fr exists_valuation_comparison_family) s0 evaluate_relation_family (fun _ => bounded_degree_functions) M Ω U weighted_polynomial_value fU polynomial_size_bound_5 h_loc_10033
    by_contra hc
    refine exi_136 (M ⊓ U.restrictScalars base_field) (lt_of_le_of_ne inf_le_left fun e => hc fun x hx => ?_) h
    have : x ∈ M ⊓ U.restrictScalars base_field := by rw [e]; exact hx
    exact this.2
  rcases dvd_of_locally_bounded_ratio base_field L exists_valuation_comparison_family.fg σ z D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication with h | ⟨u, i, exists_monic_division_degree_bound, un⟩
  · have := (((h 1).pow a).mul (h (g / β))).smul (g' := β) (γ' := O.valuation β) (by simp)
    rwa [mul_one, one_pow, one_mul, mul_div_cancel₀ _ hβ] at this
  obtain ⟨⟨D', h_loc_15331, -⟩, ch⟩ := exists_homogeneous_of_bounded_polynomial base_field L exists_valuation_comparison_family.fg σ u exists_monic_division_degree_bound.1
  obtain ⟨blo_104, ch⟩ := ch z D exists_valuation_comparison_family
  have e1 : eval_complexity_bound D z = 1 := by
    rw [eval_complexity_bound, ← Matrix.det_one (n := σ) (R := L)]
    exact congrArg _ (Matrix.ext fun a b => (exists_valuation_comparison_family.dual a b).trans Matrix.one_apply.symm)
  have e2 : exists_section_derivative_matrix D' z = (eval_complexity_bound D u)⁻¹ := eq_inv_of_mul_eq_one_right ((ch D' h_loc_15331 z).symm.trans e1)
  have is_term_eval_section := fun m g γ => (finite_bound_of_analytic_condition base_field L exists_valuation_comparison_family.fg σ z D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication).2.1 u i m g γ exists_monic_division_degree_bound un
  have lift_eq_neg_adjoint_transpose := (map_ne_zero O.valuation).2 blo_104
  have h_loc_9393 := (map_ne_zero O.valuation).2 hβ
  have automorphic_relation_bound : ValuedFieldExtensions_3.valuation_tuple_relation.Isr_100 base_field O u i := ⟨bounded_complexity_of_uniform_implication.2, exists_monic_division_degree_bound.2.1, fun P hP => by
    have := exists_monic_division_degree_bound.2.2 (MvPolynomial.rename Subtype.val P) (fun e => hP (MvPolynomial.rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => by
      obtain ⟨j, -, hj⟩ := MvPolynomial.mem_vars_rename _ _ m
      exact j.2 hj
    rwa [MvPolynomial.aeval_rename] at this⟩
  have := ValuedFieldExtensions_3.valuation_tuple_relation.val base_field ValuedFieldExtensions_3.valuation_tuple_relation.exists_map_of_projective_relations ValuedFieldExtensions_3.valuation_tuple_relation.valuation_lifting_condition_holds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 ValuedFieldExtensions_3.DifferentialGeneratingSystem.homogeneous_relations_change_basis ValuedFieldExtensions_3.DifferentialGeneratingSystem.exists_maximal_ideal_of_valuation W R L σ z D s G {r} (fun _ => H) (fr exists_valuation_comparison_family) s0 evaluate_relation_family (fun _ => bounded_degree_functions)
    M O u i D' (eval_complexity_bound D u ^ (s * a) * β ^ s) weighted_polynomial_value polynomial_size_bound_5 (fr h_loc_15331) automorphic_relation_bound (mul_ne_zero (pow_ne_zero _ blo_104) (pow_ne_zero _ hβ)) ?_ g hg
  · rcases this with h | ⟨M', l, p⟩
    · rw [e2] at h
      simp only [map_mul, map_pow, map_inv₀] at h
      have h2 := un.2.2 (g * (eval_complexity_bound D u)⁻¹ * u i / (eval_complexity_bound D u ^ a * β)) (by
        simp only [map_mul, map_pow, map_inv₀, map_div₀]
        exact ratio_lt_one_of_pow_lt lift_eq_neg_adjoint_transpose h_loc_9393 h)
      simp only [map_mul, map_pow, map_inv₀, map_div₀] at h2
      exact (is_term_eval_section _ _ _).2 (le_mul_pow_succ_of_div_le lift_eq_neg_adjoint_transpose h_loc_9393 ((map_ne_zero O.valuation).2 un.1) h2)
    · exact (exi_136 M' l p).elim
  · rw [e2]
    simp only [map_mul, map_pow, map_inv₀]
    rcases hy with ⟨γ, l, h⟩ | ⟨h, h'⟩
    · exact .inl fun g hg => valuation_bound_of_derivation_basis lift_eq_neg_adjoint_transpose l ((is_term_eval_section _ _ _).1 (h g hg))
    · refine .inr ⟨fun g hg => ((is_term_eval_section _ _ _).1 (h g hg)).trans_eq (mul_comm _ _), fun r' hr η hη => ?_⟩
      rw [Finset.mem_singleton.1 hr]
      exact pow_lt_of_scaled_bound lift_eq_neg_adjoint_transpose h_loc_9393 un.2.1 s0 ((is_term_eval_section _ _ _).1 (h' η hη))
end UniformBounds_1.PolynomialSubmodule_1
