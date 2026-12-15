import P.DerivationEmbeddingInvariance_M42459
import P.ExistsUniformValuationBoundOfIsAlgebra_M47427
import P.TrdegOfIndependentCoordinatePolynomial_M73764
import P.TrdegOfIndependentCoordinatePolynomial_M73764
import P.ExistsLatticeReprOfMem_M83603
import P.ReductionEqScaledSubstitution_M66285
set_option autoImplicit false

theorem CanonicalHeights_1.P.canonical_height_condition : CanonicalHeights_1.homogeneous_elimination_and_addition_laws := by
  intro h e W c ε θ dyadic_quadratic_valuation_bound T _ x τ ρ P
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := CanonicalHeights_1.P.FiniteProductContinuity.exists_quartic_duplication_matrix e (F := ComplexArithmetic.K.exi_110 4 W)
    (continuous_pi fun b => (ComplexArithmetic.K.DifferentiablePointGerm.continuous_of_power_perturbation_bound (ComplexArithmetic.K.DifferentiablePointGerm.trdeg_of_independent_coordinate_polynomials dyadic_quadratic_valuation_bound.sg (ComplexArithmetic.K.Adj_101.integral_of_derivation_valuation_bounds dyadic_quadratic_valuation_bound.sg) (ComplexArithmetic.K.field_range_le_of_ratios_generate b))).comp (continuous_const_smul _)) (DualLieFrames.T.bihomogeneous_addition_of_orbit_approximation dyadic_quadratic_valuation_bound.sg).ne (r := is_dependent_over_set.chain_of_injective_reindexing)
    (CanonicalHeights_1.P.FiniteProductContinuity.den (Fin h)) (fun a b => ⟨Prod.ext (funext fun i => Rat.cast_add _ _) (funext fun i => Rat.cast_add _ _),
      Prod.ext (funext fun i => Rat.cast_sub _ _) (funext fun i => Rat.cast_sub _ _)⟩) (fun t v => ρ t = v)
    (fun t => (QuotientAddGroup.mk_surjective (ρ t)).imp fun _ k => k.symm)
    (fun a b v v' p q => ⟨(map_add ρ a b).trans (congrArg₂ (· + ·) p q), (map_sub ρ a b).trans (congrArg₂ (· - ·) p q)⟩) P.val
    (fun a b v v' s p q k => P.inj (by
      obtain ⟨l, rfl⟩ := DualLieFrames.T.SchemeDifferentials.inj dyadic_quadratic_valuation_bound.sg k
      exact (p.trans (QuotientAddGroup.mk_add_of_mem _ (AddSubgroup.subset_closure ⟨l, rfl⟩))).trans q.symm)) P.tor
    (ξ := is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 ε θ) (c := c) fun a => funext (finite_place_sum.MatrixParameterBounds.reduction_eq_scaled_substitution dyadic_quadratic_valuation_bound a)
  have k : ∀ (L : CanonicalHeights_1.AdicLiftingConditions (ComplexArithmetic.K.FiniteRelationWitnesses (Fin h) 4)) y y', CanonicalHeights_1.exists_computable_theta_level L y y' = fun q => ∑ w, L q w * ((∏ i, y (w.1 i)) * ∏ i, y' (w.2 i)) := fun L y y' => funext fun q => by
    simp only [CanonicalHeights_1.exists_computable_theta_level, Matrix.mulVec, dotProduct, CanonicalHeights_1.exists_ring_model_of_product_independence, CanonicalHeights_1.compare_compatible_matrix_images]
  refine ⟨a1, a2, fun b n p t => a3 b n p fun a => t _ ⟨a, rfl⟩, fun L t => ⟨le_one_sub_inv_mul, fun a b => ?_⟩⟩
  rw [k]
  exact iterate_two_pow_le_ack L (fun a b => congrFun ((k L _ _).symm.trans (t a b))) a b
