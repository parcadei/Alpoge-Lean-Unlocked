import P.ValuationBoundOfDerivationStability_M09883

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.N
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration RankedValueSpace.K
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over)
open MvPolynomial (eval₂Hom)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L L' L'' d : ℕ} {a : OrthogonalParitySystem e L} {b : OrthogonalParitySystem e L'} {c : OrthogonalParitySystem e L''}
  {α β : transform_compatible D.n ℚ} {T : weighted_degree e} (κ : X.PrimeAdicLiftingHypotheses e)
include κ

theorem over_comp (ha : a ∈ e.𝒜 L) (l : 3 ∣ L) {η g θ h} (o : Over c a η g α) (o' : Over a b θ h β) :
    Over c b (η.comp θ) (GeneralLinearGroup.map η h * g) (β * α) := by
  obtain ⟨φ, u⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha
  rw [integral_matrix_polynomial_bound.Over, show (GeneralLinearGroup.map η h * g).1 = h.1.map η * g.1 from rfl]
  refine ⟨fun i => ?_, (X.ring_bifiltration_iff e.toHomogeneousMonomialCircuit).2 (exists_leibniz_correction (induced_homology_map (X.bifiltration_of_over o') η) (X.bifiltration_of_over o)), fun x => (one_smul _ _).trans
    (e.hH.2.1 ▸ (siegel_arithmetic_action_mul (map_aeval_matrix (X.valuation_transform_of_over o') η) (X.valuation_transform_of_over o)).1.2 x), fun x y E h => ?_⟩
  · have := finite_scale_index.SelfAdjointLieProjection.differential_transition_mul (X.compatible_matrix_images o (.id _) φ i) (bounded_lie_filtration_of_prime_base_change (MonotoneOrbitBounds.affine_relations_of_lift e ha u) o' ⟨c.aeval_mem_span_of_quotient_span, c.tendsto_of_completion_fixed⟩ η φ (.id _) (c.d i))
    rw [← e.hH.2.1, ← X.exists_equivariant_coordinate_algebra (a := c) i]
    exact this
  · obtain ⟨F, F', u, u', v⟩ := o.2.2.2 x y E h
    obtain ⟨F'', w, w'⟩ := X.polynomial_transform_eq_1 κ.binary_cubic_covariant_holds l o' u'
    rw [Nat.cast_one, one_smul] at v
    refine ⟨F, F'', u, action_iff_mul_action β α y ▸ w, ?_⟩
    rw [Nat.cast_one, one_smul, matrix_lift_mul_2, ← Matrix.mul_assoc, w', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
    exact congrArg (· * F) (Matrix.map_mul (f := e.w.V.subtype.comp x)).symm
theorem local_orbit_comparison {M N : ℕ} {b : OrthogonalParitySystem e (3 * M)} (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 _) (scaled_observable_family : M.Coprime p) (cd : d.Coprime p) (h : WeightedPullbackData D D d β)
    (cN : N.Coprime p) (l : L ∣ 3 * N) (l' : M * d ^ 2 ∣ N) {ξ coordinate_values y E E'} (o : a.power_series_evaluation_condition (e.ι.comp ξ) y E) (o' : b.power_series_evaluation_condition coordinate_values (trdeg_of_independent_coordinate_polynomials β y) E') :
    ∃ c ∈ e.𝒜 (3 * N), ∃ η g η' g', ∃ ζ : c.R →+* e.W, ∃ E₁, Over c a η g 1 ∧ Over c b η' g' β ∧ ζ.comp η = ξ ∧
      (e.ι.comp ζ).comp η' = coordinate_values ∧ c.power_series_evaluation_condition (e.ι.comp ζ) y E₁ := by
  obtain ⟨b₁, m₁, x₁, η₁, g₁, ⟨_, u₁⟩, rfl, o₁⟩ := e.integral_matrix_bound_data.exists_pullback_evaluation M d β y b hb coordinate_values E' scaled_observable_family cd h (X.target_mem_of_evaluation o) o'
  obtain ⟨b₂, m₂, x₂, η₂, g₂, ⟨_, finite_index_system_data⟩, rfl, o₂⟩ := e.integral_matrix_bound_data.up _ N (mul_assoc 3 M _ ▸ mul_dvd_mul_left 3 l') cN b₁ m₁ _ y _ u₁
  obtain ⟨a₂, m₃, x₃, η₃, g₃, ⟨_, u₃⟩, t, residue_measure_scale⟩ := e.integral_matrix_bound_data.up _ N l cN a ha _ y _ o
  obtain ⟨c, m, η, η', g, g', ζ, v, v', rfl, rfl, E₁, u⟩ := e.integral_matrix_bound_data.meet _ a₂ m₃ b₂ m₂ _ _ y _ _ u₃ finite_index_system_data
  have v := over_comp κ m₃ (dvd_mul_right _ _) v residue_measure_scale
  have v' := over_comp κ m₂ (dvd_mul_right _ _) v' (over_comp κ m₁ ((dvd_mul_right _ _).mul_right _) o₂ o₁)
  simp only [mul_one] at v v'
  obtain ⟨ζ, rfl⟩ := κ.exists_basis_of_independent_span m ha v t
  exact ⟨c, m, _, _, _, _, ζ, E₁, v, v', RingHom.ext fun f => loc_embedding_injective _ (DFunLike.congr_fun t f), rfl, u⟩
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
theorem ring_hom_condition : ring_hom_condition_1 p η := derivation_transfer_of_unit_jacobian ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ a.exists_unique_adic_variable_lift ⟨b.aeval_mem_span_of_quotient_span, b.tendsto_of_completion_fixed⟩ b.exists_unique_adic_variable_lift a.dt (κ.exists_section_derivative_matrix ha hb o)
theorem ring_hom_condition_eval (spe_100 : mv_polynomial_integrality) {x : a.R →+* T.S} {f : _ → a.R} (t : ∀ i, x (f i) = T.t i) : ring_hom_condition_1 p (eval₂Hom T.j fun i => x (η (b.t i))) := by
  obtain ⟨-, δ, d1, -, d3⟩ := spe_100 p _ _ T (exists_nonarchimedean_approximation κ.exists_bounded_degree_coefficients _)
  have k : ∀ f : Fin e.s.m → a.R, (of fun i l => δ i (x (f l))) = (of fun i l => δ i (x (a.t l))) * x.mapMatrix (of fun j l => a.d j (f l)) :=
    fun f => Matrix.ext fun i l => (differential_span_of_derivation_stability ha T.pad.2.toIsHausdorff x _ _).trans (by simp [Matrix.mul_apply])
  refine d3 _ ?_
  rw [k, det_mul, ← x.map_det]
  exact (isUnit_det_of_right_inverse ((k f).symm.trans (Matrix.ext fun i l => (congrArg _ (t l)).trans ((d1 i).2 l)))).mul
    ((κ.exists_section_derivative_matrix ha hb o).map x)
omit κ ha hb o

theorem is_unit_of_specialized_block_matrix (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (e1 : analytic_polynomial_family_condition_2) (spe_100 : mv_polynomial_integrality) : number_field_valuation_criterion := (exists_adic_lifting_threshold exists_bounded_degree_coefficients).mono fun {D _ p _} e κ M scaled_observable_family a ha M' cM' b hb => by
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
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (h_ne_zero_16.1 i))).symm

end finite_scale_index.period_coordinate_list.N
