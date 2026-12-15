import P.DerivationEmbeddingInvariance_M42459
import P.ExistsLatticeReprOfMem_M83603
import P.ReductionEqScaledSubstitution_M66285
import P.SubstitutionReindex_M10951
import P.ExistsQuarticDuplicationMatrix_M36398
set_option autoImplicit false

open ComplexArithmetic.K

theorem CanonicalHeights_1.PolynomialTopology_1.continuous_at_gram_of_coordinates {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 W) : Continuous (exi_110 4 W) := by
  have d : Differentiable ℂ (weierstrass_root_parameters 4 W) := differentiableOn_univ.1
    (differentiable_period_family (Ω := fun _ => W) (z := fun u : Fin g → ℂ => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 4).differentiableOn
  refine continuous_pi fun b => DifferentiablePointGerm.continuous_of_power_perturbation_bound (Ω := W) (k := ((4 : ℕ) : ℝ) ^ 2) ⟨fun z => weierstrass_root_parameters 4 W z b, differentiable_pi.1 d b, fun a => ?_⟩
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  exact congrFun (h.four_tuple_congr 4 a) b

theorem CanonicalHeights_1.P.homogeneous_system_of_integral_extension : CanonicalHeights_1.etale_solution_specialization_lift := by
  intro h e W c ε θ dyadic_quadratic_valuation_bound
  obtain ⟨⟨L, hL⟩, T, x, τ, h1, h2, h3⟩ := CanonicalHeights_1.PolynomialTopology_1.exists_quartic_duplication_matrix e (AddMonoidHom.mk' is_dependent_over_set.chain_of_injective_reindexing PlaneCurveParametrizationData.reindex_add_1) PlaneCurveParametrizationData.dense_range_reindexing (CanonicalHeights_1.PolynomialTopology_1.continuous_at_gram_of_coordinates dyadic_quadratic_valuation_bound.sg) (DualLieFrames.T.bihomogeneous_addition_of_orbit_approximation dyadic_quadratic_valuation_bound.sg).ne (finite_place_sum.MatrixParameterBounds.reduction_eq_scaled_substitution dyadic_quadratic_valuation_bound)
    (fun i i' => by
      obtain ⟨P, p, q⟩ := (DualLieFrames.T.bihomogeneous_addition_of_orbit_approximation dyadic_quadratic_valuation_bound.sg).law i i' Fin.elim0
      obtain ⟨M, hM⟩ := CanonicalHeights_1.PolynomialTopology_1.exists_biquadratic_expansion p
      exact ⟨M, fun a b => (hM _ _).symm.trans ((q a b).trans (mul_one _))⟩)
    (DualLieFrames.T.BranchedFiberData h) fun v l m => by
      obtain ⟨l, rfl⟩ := DualLieFrames.T.SchemeDifferentials.exists_lattice_repr_of_mem.1 m
      exact ⟨_, dyadic_quadratic_valuation_bound.sg.even_theta_lattice_translate (by decide) v l⟩
  exact ⟨⟨L, fun a b => funext (hL a b)⟩, T, inferInstance, x, τ, T.subtype, Subtype.val_injective, h1, h2, fun v c η q => ⟨⟨_, h3 v c η q⟩, rfl⟩⟩
