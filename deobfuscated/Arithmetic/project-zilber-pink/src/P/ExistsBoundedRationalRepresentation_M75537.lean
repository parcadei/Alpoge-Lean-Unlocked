import P.SymplecticSimilitudeProductTransport_M23189
import P.ThetaValuationCondition_M60290
import P.IsAdaptedFamily_M69168

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Set finite_scale_index.RationalBoxApproximation
open SiegelGeometry (HomogeneousEliminationData)

theorem projective_specialization_bound {ι : Type} [Finite ι] (K : Subfield ℂ) {x : ι → ℂ} (a : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧ ∀ i, x i ∈ E :=
  ⟨IntermediateField.adjoin K (range x), IntermediateField.finiteDimensional_adjoin
    (forall_mem_range.2 fun i => ((a i).tower_top K).isIntegral), fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
theorem rational_function_valuation_criterion (v : RationalMatrixAlgebraConditions) (bounded_polynomial_projection : form_zero_locus_characterization) (definable_coordinate_bounds : theta_valuation_condition) (D : IsHypersurfacePresentation) {Γ} {M : ℕ} (ar : is_arithmetic_subgroup D.L D.y₀ Γ) (M0 : 0 < M) (le : D.norm_kronecker_eq_mul M ≤ Γ) :
    ∃ c : uniform_derivation_property D.L D.y₀ Γ, ∀ S, dyadic_derivation_condition D.L D.y₀ Γ S → dim D.L D.y₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.PolynomialGrowthFiltration ∅ d J := by
  have h := field_tower_polynomial_criterion v ar
  obtain ⟨r, k, u, c, b, a⟩ := definable_coordinate_bounds D Γ M M0 le h.g1
  obtain ⟨B, -, d2, d3⟩ := bounded_polynomial_projection D
  choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.dyadic_quadratic_valuation_bound i).1.1 (c.dyadic_quadratic_valuation_bound i).2 (b i)
  have q : ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → HomogeneousEliminationData (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
    ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
  have z : ∀ y F, IntegralDifferentialBasis D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
    e ▸ smul_ne_zero s0 (c.ne y t.1)
  refine ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (z y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (div_eq_of_homogeneous_elimination_1 (q x F t)
    (div_eq_of_homogeneous_elimination_1 (homogeneous_relation_of_cross_products_eq (z x F t) (z y G t') m) (polarization_symm (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩,
    fun T i d y j => ?_⟩
  unfold dim exists_convex_interpolation_data matrix_domain_condition at d
  rw [h.e] at d
  have w := differential_continuity_condition.ControlledDifferentialFactorization.closed_subset_cone ((h.snd v).1 T i).1 j
  obtain ⟨E, e1, e2⟩ := projective_specialization_bound (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)) fun p : Fin r × Fin r =>
    a y (((v.polynomial_continuity_condition_holds_1 D).2.1 y w).2 (Nat.le_zero.1 ((h.linearized_chart_bound v i j).trans_eq d))) p.1 p.2
  refine ⟨_, w, E, e1, le_rfl, fun F t i j => ?_⟩
  obtain ⟨s, s0, e⟩ := q y F t
  change f i F / f j F ∈ E
  rw [show f i F = s * u y i from congrFun e i, show f j F = s * u y j from congrFun e j, mul_div_mul_left _ _ s0]
  exact e2 (i, j)
theorem exists_bounded_rational_representation (v : RationalMatrixAlgebraConditions) (bounded_polynomial_projection : form_zero_locus_characterization) (definable_coordinate_bounds : theta_valuation_condition) : is_adapted_family := fun n L J _ M m ar M0 le =>
  rational_function_valuation_criterion v bounded_polynomial_projection definable_coordinate_bounds ⟨n, L, J, m⟩ ar M0 fun γ g => let t := ((v.lv _ M).1 γ).1 g; le γ t.1 t.2

end finite_scale_index.WeightedAutomorphyFactor
