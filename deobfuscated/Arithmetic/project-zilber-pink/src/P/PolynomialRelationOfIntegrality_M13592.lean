import P.LocalOrbitComparison_M85855
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.EventualPrimeDeterminantBound_M26411
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.N
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration RankedValueSpace.K
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over)
open MvPolynomial (eval₂Hom)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L L' L'' d : ℕ} {a : OrthogonalParitySystem e L} {b : OrthogonalParitySystem e L'} {c : OrthogonalParitySystem e L''}
  {α β : transform_compatible D.n ℚ} {T : weighted_degree e} (κ : X.PrimeAdicLiftingHypotheses e)
include κ
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
omit κ ha hb o
theorem polynomial_relation_of_integrality (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (e1 : analytic_polynomial_family_condition_2) (spe_100 : mv_polynomial_integrality) : exists_compatible_power_series_amalgamation := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( (eventual_prime_determinant_bound exists_bounded_degree_coefficients).mono fun {D _ p _} e κ M scaled_observable_family a ha M' cM' b hb => by
  have w := exists_nonarchimedean_approximation exists_bounded_degree_coefficients e.toLoc
  refine ⟨fun η g β U x ⟨d, cd, h⟩ o nb => ⟨ring_hom_condition κ ha hb o, (map_aeval_matrix (X.valuation_transform_of_over o) x).1, induced_homology_map (X.bifiltration_of_over o) x,
    (MonotoneOrbitBounds.exists_lift_of_mem e ha).elim fun _ l => bounded_lie_filtration_of_prime_base_change (MonotoneOrbitBounds.affine_relations_of_lift e ha l) o U.pad x,
    fun B _ φ z G G' P l u v => κ.map_mem_compatible_locus ha P l hb cd h o u v, fun z j => ?_⟩,
    fun β U V x x' y E E' z s z' s' ⟨d, cd, h⟩ nb h_ne_zero_16 u u' M₀ c₀ => ?_⟩
  · obtain ⟨y, E, u⟩ := nb.2 z j
    obtain ⟨E', u', v⟩ := X.polynomial_transform_eq_1 κ.binary_cubic_covariant_holds (dvd_mul_right _ _) o u
    exact ⟨y, E, E', u, u', v⟩
  have cN := (scaled_observable_family.mul_left c₀).mul_left (cM'.mul_left (cd.pow_left 2))
  obtain ⟨c, m, η, g, η', g', ζ, E₁, o, o', t, t', v⟩ := local_orbit_comparison κ (ξ := z.comp x) ha hb cM' cd h cN
    (mul_dvd_mul_left 3 ((dvd_mul_right _ _).mul_right _)) (dvd_mul_left _ _) u u'
  obtain ⟨B, y₀, matrix_condition_of_principal_part, q⟩ := polynomial_sum_range_bound (W := e.W) eval_eq_zero_of_aeval_eq_zero_of_indep w.1 ⟨b.aeval_mem_span_of_quotient_span, b.tendsto_of_completion_fixed⟩ b.exists_unique_adic_variable_lift
  obtain ⟨π₀, ⟨rfl, j₀⟩, -⟩ := q _ V.j x' V.pad.2
  obtain ⟨B₁, _, i₁, y₁, P₁, f₁, k₁, r₁⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep p _ _ U.S η w.1 ⟨c.aeval_mem_span_of_quotient_span, c.tendsto_of_completion_fixed⟩ (ring_hom_condition κ m ha o) x U.pad.1
  obtain ⟨w₁, ⟨rfl, rfl⟩, -⟩ := r₁ _ z ζ w.2.1.2 t
  obtain ⟨π₁, ⟨k, j₁⟩, -⟩ := q _ (i₁.comp U.j) (y₁.comp η') P₁.2
  obtain ⟨B₂, _, i₂, y₂, P₂, f₂, k₂, r₂⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep p _ _ B₁ π₀ w.1 V.pad ((spe_100 p _ _ B w).1 V π₀
    ⟨j₀, fun i => (congrArg π₀ (matrix_condition_of_principal_part i)).symm.trans (h_ne_zero_16.1 i)⟩) π₁ P₁.1
  obtain ⟨w₂, ⟨rfl, rfl⟩, -⟩ := r₂ _ w₁ z' w.2.1.2 ((q _ (.id _) ((z'.comp π₀).comp y₀) w.2.1.2).unique ⟨rfl, (congrArg z'.comp j₀).trans s'⟩
    ⟨(congrArg w₁.comp k).trans (RingHom.ext fun f => loc_embedding_injective _ (DFunLike.congr_fun t' f)), (congrArg w₁.comp j₁).trans s⟩)
  obtain ⟨T, π, w₃, hm, mollify_support_and_fderiv, rfl⟩ := power_series_map_of_derivations (U := U.up _ P₂ (f₁.comp f₂)) w e1 w.2.1.2 w.2.2.1.isPrime w₂
  have k₁ := congrArg (π.comp i₂).comp k₁
  have k₃ := (congrArg (π.comp i₂).comp k).symm.trans (congrArg (fun f => (π.comp f).comp y₀) k₂).symm
  have t : ∀ i, (π.comp i₂).comp y₁ (η (a.t i)) = T.t i := fun i =>
    (DFunLike.congr_fun k₁ _).trans ((congrArg (π.comp (i₂.comp i₁)) (nb.1 i)).trans (hm.2 i))
  refine ⟨_, cN, (dvd_mul_left _ _).mul_right _, c, m, η, g, η', g', E₁, T, π.comp (i₂.comp i₁), π.comp y₂, (π.comp i₂).comp y₁, w₃,
    (hm.sec_103 w₃).symm.trans s, o, o', hm, mollify_support_and_fderiv, ?_, ?_, ring_hom_condition_eval κ m m X.over_refl spe_100 t, k₁, k₃, rfl, rfl, v⟩
  · exact (congrArg (π.comp y₂).comp j₀).symm.trans ((congrArg (fun f => (π.comp f).comp B.j) k₂).trans
      ((congrArg (π.comp i₂).comp j₁).trans hm.1))
  · convert ring_hom_condition_eval κ m hb o' spe_100 t using 3 with i
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (h_ne_zero_16.1 i))).symm)
end finite_scale_index.period_coordinate_list.N
