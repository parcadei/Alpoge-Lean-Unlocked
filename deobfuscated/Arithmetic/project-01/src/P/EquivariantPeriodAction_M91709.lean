import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607
import P.EvalWeightedHomogeneousScale_M32016
import P.PeriodMapGaloisCompatibility_M61778
import P.DifferentiableGermPow_M61672

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71

open ComplexArithmetic.K is_dependent_over_set Eff_100 CategoryTheory AlgebraicGeometry Matrix

open private period_map_galois_compatibility from P.PeriodMapGaloisCompatibility_M61778

variable {K : Equ_100} [NumberField K] {A : Abe_100 K} {e : Alg_100 →+* ℂ} {m k : ℕ} {c : AffineRatioCover A.X (Fin m)}
  {U : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100))}

omit [NumberField K] in
theorem abelian_uniformization_consequence (hu : AbelianUniformizationCondition (U := U) t u) (Z : PeriodCoverData c u k) : finite_place_sum.ControlledFiberMap.PeriodUniformization (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) Z.Ω Z.cover :=
  ⟨rfl, Z.exi_130, ⟨fun a z => DualLieFrames.T.mem_lattice_iff_exists_embedding.2 (Z.kernel a z), k, Z.ne_zero, fun _ hl =>
    (DualLieFrames.T.mem_lattice_iff_exists_embedding.1 hl).elim fun l' h => h ▸ Z.exponent l'⟩, U, t, u, Z.linear, ⟨hu.1, hu.2, hu.3, hu.4⟩,
    Z.det_ne_zero, Z.coordinate_pow_eq_sum⟩

omit [NumberField K] in
theorem equivariant_period_action (Z : PeriodCoverData c u k)
    {φ : int_106.bou_100 (e '' K) →* Module.End ℤ (WittCoordinateLift A (e.comp (algebraMap K Alg_100)))} (ga : PlaneCurveParametrizationData.J.EquivariantPeriodMap Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).derivation_compatibility_of_realizations = specMap_1 (σ.1 : ℂ →+* ℂ) ≫ P.derivation_compatibility_of_realizations) (σ : int_106.bou_100 (e '' K)) :
    ∃ F, DifferentiablePointGerm Z.Ω 1 F ∧ (∀ l, Z.cover l = 0 → trdeg_of_independent_coordinate_polynomials 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A))) (d : ℂ), ∀ a, Z.cover (n • a) = 0 →
        φ σ (Z.cover a) = Z.cover (U a) ∧ σ.1 (EvenAutomorphicFunctionConditions Z.Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, Z.cover (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have exists_valuation_comparison_family : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨B, F, int, integral_of_derivation_valuation_bounds, law⟩ := PlaneCurveParametrizationData.J.Dua_101.conj ga exists_valuation_comparison_family
  have pr := PlaneCurveParametrizationData.J.Dua_101.integral_realization_of_pairing exists_valuation_comparison_family int fun n n₀ => (law n n₀).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩
  obtain ⟨w, hw, period, conj⟩ := small_range_convex_hull Z ga mor exists_valuation_comparison_family
  have pair := period_map_galois_compatibility ga exists_valuation_comparison_family hw period conj
  obtain rfl := PlaneCurveParametrizationData.J.Dua_101.integral_realization_unique ga exists_valuation_comparison_family pr pair
  have eq (a b) : DualLieFrames.T.GeometricMatrix.exists_subst_hom_preserving_constant (dim A) a b = 16 * sym a b := rfl
  refine ⟨F, (integral_of_derivation_valuation_bounds eq).1, (integral_of_derivation_valuation_bounds eq).2, fun n n₀ => (law n n₀).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem uniform_bound_on_compact_flats (hu : AbelianUniformizationCondition (U := U) t u) (Z : PeriodCoverData c u k) :
    ∃ X : SeparatingFormFamily (dim A) k (WittCoordinateLift A (e.comp (algebraMap K Alg_100))) (bou_100 (e '' K)), X.Ω = Z.Ω ∧ X.map = Z.cover ∧
      ∀ σ P, (X.action σ P).derivation_compatibility_of_realizations = specMap_1 (σ.1 : ℂ →+* ℂ) ≫ P.derivation_compatibility_of_realizations := by
  obtain ⟨φ, ga, mor, -⟩ := exists_equivariant_period_action (abelian_uniformization_consequence hu Z)
  have sta_101 : Eff_100.bou_100 (e '' K) = int_106.bou_100 (e '' K) := by ext; rfl
  let f := (MulEquiv.subgroupCongr sta_101).toMonoidHom
  let X : SeparatingFormFamily (dim A) k (WittCoordinateLift A (e.comp (algebraMap K Alg_100))) (Eff_100.bou_100 (e '' K)) :=
    { Ω := Z.Ω
      map := Z.cover
      action := φ.comp f
      exi_130 := Z.exi_130
      ne_zero := Z.ne_zero
      surjective := (abelian_uniformization_consequence hu Z).exists_theta_mem_mul_with_smul_identity
      integral := Z.kernel
      exponent := Z.exponent
      conjugate := fun σ => equivariant_period_action Z ga mor (f σ) }
  exact ⟨X, rfl, rfl, fun σ P => mor (f σ) P⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.dedekind_arithmetic_condition_71
