import P.RelationCoefficientEqPhasePow_M99475

noncomputable section
namespace w_arith.AbelianHeights_1.Dual

open ComplexArithmetic.K int_106 PairedCoreHypotheses DualLieFrames.T is_dependent_over_set PlaneCurveParametrizationData finite_place_sum Matrix NumberFieldEmbeddings_1 exists_period_map_with_matching_kernel

theorem matrix_algebra_identity : number_field_matrix_condition_17 := by
  intro _ g Ω c ε θ dyadic_quadratic_valuation_bound
  refine ⟨dyadic_quadratic_valuation_bound.sg, fun M q hM => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : auxiliary_index_type (Fin g), Sum.elim a.1 a.2 = q :=
    ⟨(q ∘ Sum.inl, q ∘ Sum.inr), Sum.elim_comp_inl_inr q⟩
  obtain ⟨κ, -, hκ⟩ := normalized_point_identity (M := M) dyadic_quadratic_valuation_bound.sg (chain_of_injective_reindexing a)
  have val (b) : exi_110 M Ω (chain_of_injective_reindexing ((M : ℚ)⁻¹ • a)) b = c * algebraMap base_field ℂ (exists_homogeneous_polynomial_over_algebra M ε θ ((M : ℚ)⁻¹ • a) b) := by
    rw [← SchemeDifferentials.reindex_reduction_eq, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, map_mul, dyadic_quadratic_valuation_bound.ex, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, mul_left_comm]
  have sc : (M : ℝ) • chain_of_injective_reindexing ((M : ℚ)⁻¹ • a) = chain_of_injective_reindexing a := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [chain_of_injective_reindexing] <;> field_simp
  choose r hr using fun b : FiniteRelationWitnesses (Fin g) M => relation_coefficient_eq_phase_pow b
  refine ⟨fun b => ε (r b) * exists_homogeneous_polynomial_over_algebra M ε θ ((M : ℚ)⁻¹ • a) b, κ * c, funext fun b => ?_⟩
  have complex_coordinate_components : exi_109 M Ω (chain_of_injective_reindexing a) b = exi_110 M Ω (chain_of_injective_reindexing ((M : ℚ)⁻¹ • a)) b := by
    rw [generic_point_eq_orbit_eval dyadic_quadratic_valuation_bound.sg, ← sc]
    rfl
  rw [← period_matrix_mul_reindexed_pair, hκ, complex_coordinate_components, val, hr, ← dyadic_quadratic_valuation_bound.ex]
  simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

end w_arith.AbelianHeights_1.Dual
