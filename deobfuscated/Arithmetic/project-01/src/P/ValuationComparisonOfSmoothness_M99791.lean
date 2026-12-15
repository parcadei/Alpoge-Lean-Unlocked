import P.AtlasReductionPrinciple_M45366
import P.FgAdjoinAndIsTranscendenceBasis_M16427
import P.ExistsValuationComparisonFamily_M79693
import P.ExistsChartForParameterFiber_M10042
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces_1 w_arith w_arith.Hyperbolic_1

namespace ProjectiveVarieties_1.B

theorem valuation_comparison_of_smoothness : Log_1.valuation_subalgebra_condition → SmoothHypersurfaces_1.valuation_comparison_condition_8 → valuation_cover_by_derivation_stable_algebras := by
  intro lm adjoin_bound_of_polynomial_relation k E _ _ _ _ T t sum_vanishes_iff_on_uniqueness_sets
  have fg : (⊤ : IntermediateField k E).FG := sum_vanishes_iff_on_uniqueness_sets ▸ IntermediateField.fg_adjoin_of_finite t
  obtain ⟨p, τ, tb⟩ := ProjectiveVarieties_1.FiniteGenerators_1.exists_integer_basis_of_coeff_bound fg
  obtain ⟨M, x, x0, definable_bounded_exists, conditional_height_data, complex_cross_ratio, lie_congruence_specialization⟩ := ValuedFieldExtension.exists_nonzero_generators_with_one t sum_vanishes_iff_on_uniqueness_sets
  obtain ⟨δ, hδ⟩ := (adjoin_bound_of_polynomial_relation k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm k E ⟨M, x, x0, definable_bounded_exists, conditional_height_data⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (definable_bounded_exists 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.exists_chart_for_parameter_fiber b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, (x 0 / x (b₀ b))⁻¹ = x (b₀ b) := fun b => by rw [x0, one_div, inv_inv]
  choose S s commuting_span_involution_bound using fun b => spanning_family_vanishing_criterion.integral_coordinate_specialization (A := Y.exists_chart_for_parameter_fiber b) (P := fun σ => ValuedFieldExtension.differential_generation_condition δ (fun i => Y.x i / Y.x b) (Y.exists_chart_for_parameter_fiber b) σ) fun q u => by
    obtain ⟨z, a, l, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := h b q u
    exact ValuedFieldExtension.mab_100 (γ := fun i => Y.x i / Y.x b) (A := Y.exists_chart_for_parameter_fiber b) (fun l => Algebra.subset_adjoin (Set.mem_range_self l)) (spanning_family_vanishing_criterion.map_coefficients_of_algebra_compatibility Y.integral_comparison_eq Y.x_zero (Y.x_ne b)) hδ q (fun i => (map_zeta_ratio_inv_action i).1) determinant_product_equations_of_fintype
  choose z D d1 d2 d3 using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  obtain ⟨B, hB⟩ : ∃ B : (Σ b, S b) → Subalgebra k E, ∀ ν, B ν = Algebra.adjoin k (Set.range (fun i => Y.x i / Y.x ν.1) ∪ {((ν.2.1 : Y.exists_chart_for_parameter_fiber ν.1) : E)⁻¹, (x 0 / x (b₀ ν.1))⁻¹}) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨q, p, fun ν => B (e.symm ν), fun ν => z (e.symm ν), fun ν => D (e.symm ν), fun ν => ?_, fun O o relative_submodule_measure_3 => ?_⟩
  · beta_reduce
    generalize e.symm ν = ν
    obtain ⟨r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := ValuedFieldExtension.ring (γ := fun i => Y.x i / Y.x ν.1) (A := Y.exists_chart_for_parameter_fiber ν.1) rfl (s ν.1 ν.2.1 ν.2.2).1 ν.2.1.2 (m ν.1 0) (hB ν)
    refine ⟨Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union (Set.toFinite _), (hB ν).symm⟩, fun a u => ?_, ⟨fg, AnalyticExtension_3.exists_integer_basis_of_coeff_bound (adjoin_bound_of_polynomial_relation k E).1 δ τ _ tb hδ (d1 ν), d2 ν⟩,
      fun i => ⟨add_le_mul_add_div _ (d3 ν i).1, add_le_mul_add_div _ (d3 ν i).2.1, mul_pow_add_sq_le _ (d3 ν i).2.2⟩⟩
    rcases eq_or_ne a 0 with rfl | n
    · exact zero_mem _
    · obtain ⟨i, rfl⟩ := complex_cross_ratio a u n
      rw [w] at r2
      have := mul_mem (r1 (m ν.1 i)) r2
      rwa [div_mul_cancel₀ (x i) (definable_bounded_exists (b₀ ν.1))] at this
  · obtain ⟨b, c⟩ := spanning_family_vanishing_criterion.valuation_polynomial_family_bound Y.x_ne O o
    obtain ⟨σ, u, v⟩ := commuting_span_involution_bound b O c
    refine ⟨e ⟨b, σ, u⟩, ?_⟩
    beta_reduce
    rw [e.symm_apply_apply, hB]
    refine fun a => ValuedFieldExtension.fg_adjoin_and_is_transcendence_basis O o ?_ a
    rintro a (t | rfl | rfl)
    · exact c a (Algebra.subset_adjoin t)
    · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])
    · rw [w]
      exact (lie_congruence_specialization (b₀ b)).elim (fun g => g.symm ▸ O.one_mem) fun g => relative_submodule_measure_3 g

end ProjectiveVarieties_1.B
