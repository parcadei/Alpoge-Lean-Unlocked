import P.IntertwiningOperatorComparison_M23441

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration IsLocalRing MvPowerSeries
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L M N d : ℕ} {r : BoundedProductRing e.toLoc} {𝔞 : period_map_absolute_value_bound r N}
  {P P' Q Q' Q₁ Q₂ : WittCoordinateLift e} {γ : matrix_transformation_group D.n}
variable (𝔞) in
structure ReductionCompatible (i : BasePointFreeForms 1 e.W →+* r.A d) (I : Ideal (r.A d)) (π : r.A d) : Prop where
  hi : (r.A d).subtype.comp i = r.ι
  pd : BoundedMatrixComparison p I π
  ex : ∃ t ev, r.IntegralMatrixHypotheses d t ev
  sep : ∀ y : r.A d, (∀ t ev, r.IntegralMatrixHypotheses d t ev → ev y = 0) → y = 0
  ev : ∀ t ev, r.IntegralMatrixHypotheses d t ev → ev π ∈ maximalIdeal _ ∧ ev.comp (i.comp C) = e.ι ∧ dist_le_of_observable_family_close (maximalIdeal _) (e.ι.comp constantCoeff) (ev.comp i)
  valuation_eq_one_and_power_bound : ∀ L : ℕ, L.Coprime p → ∀ a ∈ e.𝒜 (3 * L), ∀ a' ∈ e.𝒜 (3 * L), ∀ κ f f' k k' G G',
    power_series_matrix_condition a a' r N κ f f' (k'⁻¹ * coordinate_bounds_double_dim r.φ₁ 𝔞.G 𝔞.Γ N * k) → matrix_endomorphism_condition a r.φ₁ G f k → matrix_endomorphism_condition a' r.φ₁ G' f' k' →
    ∃ x' Y, dist_le_of_observable_family_close (Ideal.span {π}) (i.comp f') x' ∧ matrix_lift_condition a' I (i.comp f') x' Y ∧ subspace_weight e N a a' κ (r.ι.comp C) (r.ι.comp f)
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * coordinate_bounds_double_dim r.φ₁ 𝔞.G 𝔞.Γ N * k).map i).map (r.A d).subtype) ∧ ∀ t ev, r.IntegralMatrixHypotheses d t ev →
      ∃ α y, IndicatorDecomposition e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * coordinate_bounds_double_dim r.φ₁ 𝔞.G 𝔞.Γ N * k).map i).map ev)
variable (e) in
structure PrimeMatrixBounds : Prop extends AdicRelationLifting e where
  zero_free_polydisc_iff_ring_bifiltration : LaurentSeriesSpecialization e
  prime_ideal_condition_of_lifting : integral_matrix_algebra_condition (rfl : subspace_weight_descent = IntegralMatrixHypotheses _) e
  pow_100 : ∀ r N (𝔞 : period_map_absolute_value_bound (e := e) r N), ∃ d i I π, ReductionCompatible (d := d) 𝔞 i I π
theorem prime_bounds_of_laurent_specialization (k : IntegralMatrixHypotheses AdicRelationLifting) (prime_ideal_condition_of_lifting : subspace_weight_descent) (valuation_eq_one_and_power_bound : ideal_reduction_condition) (ideal_condition_of_translation : prime_ideal_lifting_condition_1) (den : prime_ideal_congruence_condition) : IntegralMatrixHypotheses fun e => LaurentSeriesSpecialization e → PrimeMatrixBounds e :=
  (k.eve_100 (IntegralMatrixHypotheses.eve_100 prime_ideal_condition_of_lifting ((integral_hypotheses_of_uniform_bound valuation_eq_one_and_power_bound).eve_100 ((residue_weighted_subobject ideal_condition_of_translation).eve_100 (residue_weighted_subobject (den 0)))))).mono
  fun {_ _ p _} e ⟨κ, u, ⟨_, valuation_eq_one_and_power_bound⟩, ⟨_, ideal_condition_of_translation⟩, _, den⟩ zero_free_polydisc_iff_ring_bifiltration => ⟨κ, zero_free_polydisc_iff_ring_bifiltration, u, fun r N 𝔞 => by
    obtain ⟨j, pl, -⟩ := den r ⊤ N _ _ _ _ _ _ 𝔞.ok
    obtain ⟨-, mem, -, ideal_condition_of_translation⟩ := ideal_condition_of_translation r
    obtain ⟨u, π, hu, hπ, pd, ex, sep⟩ := ideal_condition_of_translation (2 * j) j le_rfl
    have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast prod_vars_is_homogeneous.one_lt)
    refine ⟨2 * j, r.ι.codRestrict _ (mem _), _, π, rfl, pd, ?_, sep, fun t ev ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ => ?_,
      fun L c a ha a' ha' _ f f' k k' _ _ l ⟨_, _, F⟩ ⟨_, _, F'⟩ => valuation_eq_one_and_power_bound r zero_free_polydisc_iff_ring_bifiltration L c a ha a' ha' N _ f f' _ k k' j _ l
        ((κ.g_of_lefschetz_and_symmetric_operators κ.pS).pair_double (κ.exists_primitive_element_over_basis r N 𝔞).1).up (by rintro _ (rfl | rfl); exacts [⟨F.1, F.2.1⟩, ⟨F'.1, F'.2.1⟩]) pl le_rfl _ u π rfl hu hπ⟩
    · obtain ⟨t, h⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (2 * j).succ_pos
      have q := congrArg e.v.ν h
      rw [map_pow, e.v.hp.2] at q
      have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) (2 * j).succ_ne_zero).1 (q ▸ p1)
      exact ⟨⟨t, (e.valuation_le_pow_of_mem_pow t).2 l.le⟩, ex _ l (q ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos fun z => prod_vars_is_homogeneous.ne_zero
        (Nat.cast_eq_zero.1 (h.symm.trans (by rw [z]; exact zero_pow (2 * j).succ_ne_zero)))) l (Nat.lt_succ_self _))⟩
    have x : ev ⟨r.ι (X 0), mem _ _⟩ = t := (congrArg ev (Subtype.ext r.exists_uniform_valuation_bound_of_is_algebraic.2.2.symm)).trans (integral_base_of_positive_level (r.exists_uniform_valuation_bound_of_is_algebraic.2.2 ▸ mem _ _))
    refine ⟨(homogeneous_relation_matrix _ _).2 ?_, RingHom.ext fun c => matrix_submodule_bound_combined c _, fun s => ?_⟩
    · have : π * ⟨r.ι (X 0), mem _ _⟩ ^ j = p := Subtype.ext (by
        simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hπ, ← r.exists_uniform_valuation_bound_of_is_algebraic.2.2, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
        rfl)
      have := congrArg (fun z => e.v.ν (ev z).1) this
      simp only [map_mul, map_pow, x, map_natCast, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
      refine lt_of_mul_lt_mul_right (a := e.v.ν t.1 ^ j) ?_ (pow_nonneg (e.v.ν.nonneg _) j)
      rw [this, one_mul]
      exact (e.v.hp.2.trans_lt t2).trans_le (pow_le_pow_of_le_one (e.v.ν.nonneg _) t1.le (by omega))
    · obtain ⟨g, h⟩ := variable_dvd_sub_constant_1 s
      have := congrArg (ev.comp (r.ι.codRestrict _ (mem _))) h
      rw [map_sub, map_mul] at this
      exact (congrArg (_ - ·) (matrix_submodule_bound_combined _ _).symm).trans this ▸ Ideal.mul_mem_right _ _ (x.symm ▸ (homogeneous_relation_matrix _ _).2 t1 : ev _ ∈ _)⟩
theorem subgroup_decomposition_preserved {j α κ} (h : WeightedPullbackData D D (p ^ j) α) (c : matrix_congruent_at_level (3 * L) (skew_adjoint_of_hermitian_contraction p α) κ) (m : κ ∈ exists_subgroup_matrix_decomposition D p 3) : skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p 3 :=
  projection_mem_subgroup h (eqv_of_affine_relation three_pos (valuation_condition_iff_cartier_1.2 fun q => endpoint_order_one (p := p) (n := D.n) ▸
    ((valuation_condition_iff_cartier_1.1 c q).mono (padic_norm_le_of_dvd q (dvd_mul_right 3 L))).trans (valuation_condition_iff_cartier_1.1 m.2.1 q)))
theorem triv : P.y = trdeg_of_independent_coordinate_polynomials 1 P.y ∧ P.a = skew_adjoint_of_hermitian_contraction p 1 * P.a ∧ P.E * intermediate_field_of_polynomial_hypotheses (1 : transform_compatible D.n ℚ) = P.E :=
  ⟨(trace_one_ne_zero_of_finite_extension _).symm, by rw [endpoint_order_one, one_mul], by rw [transform_single_one, Matrix.mul_one]⟩
theorem identity_fixes_data : P.y = trdeg_of_independent_coordinate_polynomials 1 P.y ∧ P.a = skew_adjoint_of_hermitian_contraction p 1 * P.a * 1 ∧ P.E * intermediate_field_of_polynomial_hypotheses (1 : transform_compatible D.n ℚ) = P.E := ⟨triv.1, triv.2.1.trans (mul_one _).symm, triv.2.2⟩
theorem comp_inclusion_injective {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => local_inclusion_injective _ (DFunLike.congr_fun h r)
theorem etale_solution_congr (h : 𝔞.EtaleSolution M P Q) (u : Eq P P') (v : Eq Q Q') : 𝔞.EtaleSolution M P' Q' :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', eq_trans_1 (equivalence_symm u) s, eq_trans_1 (equivalence_symm v) t, w⟩
theorem affine_relation_of_etale_solution (h : 𝔞.EtaleSolution M P Q) : Q.AffineRelationSystem :=
  let ⟨_, _, _, _, _, _, _, t, w⟩ := h; affine_relation_system_of_eq (equivalence_symm t) ⟨(exists_paired_evaluation_bounds w).2.elim fun _ => is_algebraic_of_forall_valuation_subrings, w.2.2.2.1.1⟩
variable {a a' b a₁ a₂ : AnalyticLocalSection e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W} {x₁ : a₁.R →+* e.W} {x₂ : a₂.R →+* e.W}
theorem local_orbit_comparison (cp : L.Coprime p) (ha : a ∈ e.𝒜 _) (hb : b ∈ e.𝒜 _) (u : γ ∈ D.norm_kronecker_eq_mul 3) {y z z' E E'} (o : a.power_series_evaluation_condition z y E)
    (o' : b.power_series_evaluation_condition z' (trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) y) E') : ∃ c ∈ e.𝒜 (3 * L), ∃ c' ∈ e.𝒜 (3 * L), ∃ η g η₂ g₂ η₁ g₁ w E, Over c a η g 1 ∧
      Over c c' η₂ g₂ 1 ∧ Over c' b η₁ g₁ (inv_height_bound_iff_mul_mem γ) ∧ c.power_series_evaluation_condition w y E ∧ w.comp η = z ∧ (w.comp η₂).comp η₁ = z' := by
  obtain ⟨c', h', w', η₁, g₁, E₁, o₁, rfl, v₁⟩ := exists_pullback_evaluation (L := 3 * L) hb (by ring) cp (Nat.coprime_one_left p) (exists_intertwining_congruence_element u) (target_mem_of_evaluation o) o'
  obtain ⟨c, h, η, η₂, g, g₂, w, v, v₂, rfl, rfl, E₂, o₂⟩ := e.integral_matrix_bound_data.meet _ a ha c' h' _ _ _ _ _ o o₁
  exact ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, E₂, v, v₂, v₁, o₂, rfl, rfl⟩
variable (a Q x 𝔞) in
def transform_lift_condition_1 (i : BasePointFreeForms 1 e.W →+* r.A d) (I : Ideal (r.A d)) (π : r.A d) (f : a.R →+* BasePointFreeForms 1 e.W) (k : transform_compatible e.s.N (BasePointFreeForms 1 e.W)) (z : a.R →+* r.A d)
    (Y : transform_compatible e.s.N (r.A d)) : Prop := constantCoeff.comp f = x ∧ valuation_transform_condition e.H ⊤ k ∧ RingBifiltration e.H e.μ k ∧
  DifferentialWeierstrassCoordinates a Q x (e.twisted_mul_iterate 𝔞.b N 𝔞.h') (k.map constantCoeff) ∧ dist_le_of_observable_family_close (Ideal.span {π}) (i.comp f) z ∧ matrix_lift_condition a I (i.comp f) z Y
theorem ReductionCompatible.galois_valuation_estimate {i I π} (R : ReductionCompatible (d := d) 𝔞 i I π) {f k z Y} (h : transform_lift_condition_1 𝔞 Q a x i I π f k z Y) {t ev} (v : r.IntegralMatrixHypotheses d t ev) :
    dist_le_of_observable_family_close (maximalIdeal _) (e.ι.comp x) (ev.comp z) :=
  h.1 ▸ weighted_partial_coeff_matrix (analytic_matrix_bounds_comp (R.ev t ev v).2.2 f) (map_derivation_det h.2.2.2.2.1 ev (span_singleton_le_comap _ (R.ev t ev v).1))
namespace PrimeMatrixBounds
variable (κ : PrimeMatrixBounds e) (cp : L.Coprime p)
include κ
theorem siegel_step_of_matrix_relations (s : 𝔞.SiegelGeneratorStep a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : WeightedPullbackData D D 1 α) (o : Over a' b η g α) (m : Q'.a ∈ exists_subgroup_matrix_decomposition D p 3)
    (v : Q'.y = trdeg_of_independent_coordinate_polynomials α Q.y ∧ Q'.a = skew_adjoint_of_hermitian_contraction p α * Q.a ∧ Q'.E * intermediate_field_of_polynomial_hypotheses α = Q.E) : 𝔞.SiegelGeneratorStep a b x (x'.comp η) P Q' :=
  κ.weighted_pullback_level_compatibility (θ := 1) s s.1 hb (Nat.coprime_one_left p) (by simp) orbit_approximation_even_scale h over_refl o s.2.2.1 m identity_fixes_data
    ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩
theorem siegel_step_pullback (s : 𝔞.SiegelGeneratorStep a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : WeightedPullbackData D D 1 α) (o : Over a b η g α) (m : P'.a ∈ exists_subgroup_matrix_decomposition D p 3)
    (v : P'.y = trdeg_of_independent_coordinate_polynomials α P.y ∧ P'.a = skew_adjoint_of_hermitian_contraction p α * P.a ∧ P'.E * intermediate_field_of_polynomial_hypotheses α = P.E) : 𝔞.SiegelGeneratorStep b a' (x.comp η) x' P' Q :=
  κ.weighted_pullback_level_compatibility (θ := 1) s hb s.2.1 (Nat.coprime_one_left p) (by simp) h orbit_approximation_even_scale o over_refl m s.2.2.2.1 ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩ identity_fixes_data
theorem unique_lift_of_constant_coeff_eq (ha : a ∈ e.𝒜 _) {f k f' k'} (T : witt_matrix_compatibility a r P 𝔞.h 𝔞.G f k) (T' : witt_matrix_compatibility a r P 𝔞.h 𝔞.G f' k')
    (h : constantCoeff.comp f' = constantCoeff.comp f) : f' = f ∧ k' = k := by
  obtain ⟨F, E, o, t⟩ := T
  obtain ⟨F', E', o', t'⟩ := T'
  obtain rfl := power_series_evaluation_unique_1 κ.binary_cubic_covariant_holds (dvd_mul_right 3 L) o (h ▸ o')
  exact Prod.mk.inj ((κ.intertwining_operator_comparison ha (κ.exists_primitive_element_over_basis r N 𝔞).1.wn.1 (matrix_endomorphism_map F constantCoeff (constant_coeff_commutes_with_lift r))).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨F', h, Matrix.map_injective (f := e.W.subtype) Subtype.val_injective ((IsUnit.of_mul_eq_one _ (κ.preserves_sum_symplectic_forms (κ.exists_primitive_element_over_basis r N 𝔞).2.1.1).1).mul_left_cancel
      (Matrix.map_injective (f := e.K.subtype) Subtype.val_injective (analytic_growth_of_local_bounds o (t'.symm.trans t))))⟩ ⟨F, rfl, rfl⟩)
include cp
theorem exists_siegel_step_lift (s : 𝔞.SiegelGeneratorStep a a' x x' P Q) (t : Eq Q Q') (m : Q'.a ∈ exists_subgroup_matrix_decomposition D p 3) (hb : b ∈ e.𝒜 _) {z E} (o : b.power_series_evaluation_condition z Q'.y E) :
    ∃ z₀, z = e.ι.comp z₀ ∧ 𝔞.SiegelGeneratorStep a b x z₀ P Q' := by
  obtain ⟨γ, u, v⟩ := intermediate_field_of_inverse_eq_base κ.binary_cubic_covariant_holds t s.2.2.2.1 m
  obtain ⟨_, o'⟩ := (exists_paired_evaluation_bounds s).2
  obtain ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, q, rfl⟩ := local_orbit_comparison cp s.2.1 hb u o' (v.1 ▸ o)
  obtain ⟨w, rfl⟩ := κ.exists_basis_of_independent_span h s.2.1 v₀ q
  obtain rfl : w.comp η = x' := comp_inclusion_injective q
  exact ⟨_, rfl, κ.siegel_step_of_matrix_relations (κ.siegel_step_of_matrix_relations (κ.siegel_step_trans κ.prime_ideal_condition_of_lifting cp h v₀ o₂ s) h' orbit_approximation_even_scale v₂ s.2.2.2.1 triv) hb (exists_intertwining_congruence_element u) v₁ m v⟩
theorem pre (s₁ : 𝔞.SiegelGeneratorStep a a₁ x x₁ P Q₁) (s₂ : 𝔞.SiegelGeneratorStep a a₂ x x₂ P Q₂) {i I π} (R : ReductionCompatible (d := d) 𝔞 i I π) : ∃ f₁ k₁ z₁ Y₁ f₂ k₂ z₂ Y₂,
    transform_lift_condition_1 𝔞 Q₁ a₁ x₁ i I π f₁ k₁ z₁ Y₁ ∧ transform_lift_condition_1 𝔞 Q₂ a₂ x₂ i I π f₂ k₂ z₂ Y₂ ∧ ∀ t ev, r.IntegralMatrixHypotheses d t ev → ∃ γ ∈ D.norm_kronecker_eq_mul 3,
      matrix_congruent_at_level (3 * L) (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ)) (Q₂.a * Q₁.a⁻¹) ∧ ∃ y E E', a₁.power_series_evaluation_condition (ev.comp z₁) y E ∧ a₂.power_series_evaluation_condition (ev.comp z₂) (trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) y) E' ∧
        E' * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = ((Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev).map e.w.V.subtype * E := by
  obtain ⟨ha, h₁, ad_commutes_with_local_operators, m₁, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, W₁⟩, l₁⟩ := s₁
  obtain ⟨-, h₂, -, m₂, f', k', f₂, k₂, q, rfl, T', ⟨F₂, W₂⟩, l₂⟩ := s₂
  obtain ⟨rfl, rfl⟩ := κ.unique_lift_of_constant_coeff_eq ha T T' q
  obtain ⟨z₁, Y₁, n₁, t₁, ψ₁, -⟩ := R.valuation_eq_one_and_power_bound L cp a ha a₁ h₁ _ _ _ _ _ _ _ l₁ T.1 F₁
  obtain ⟨z₂, Y₂, n₂, t₂, ψ₂, -⟩ := R.valuation_eq_one_and_power_bound L cp a ha a₂ h₂ _ _ _ _ _ _ _ l₂ T.1 F₂
  obtain ⟨A₁, B₁, -⟩ := filtered_condition_iff.1 F₁
  obtain ⟨A₂, B₂, -⟩ := filtered_condition_iff.1 F₂
  refine ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, ⟨rfl, A₁, B₁, W₁, n₁, t₁⟩, ⟨rfl, A₂, B₂, W₂, n₂, t₂⟩, fun t ev v => ?_⟩
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.exists_lift_with_unit ha T.1 hs
  have U₁ := siegel_arithmetic_action_mul (κ.projection_congruent_one h₁ R.pd n₁ t₁).1 (map_aeval_matrix (eval_fixed_of_mem A₁) i)
  have U₂ := siegel_arithmetic_action_mul (κ.projection_congruent_one h₂ R.pd n₂ t₂).1 (map_aeval_matrix (eval_fixed_of_mem A₂) i)
  have h_loc_9411 := inv_mem_matrix_set κ.binary_cubic_covariant_holds ad_commutes_with_local_operators
  have ψ := κ.zero_free_polydisc_iff_ring_bifiltration.exists_universal_support_polynomial L cp a ha _ _ _ (matrix_bound_of_embedding_weights r) N _ _ a₁ h₁ a₂ h₂ _ (mul_mem_matrix_set m₁ h_loc_9411) _ (mul_mem_matrix_set m₂ h_loc_9411) _ _ _ _ fr u
    (map_aeval_matrix (siegel_arithmetic_action_mul U₂ (eval_fixed_of_mem U₁)) (r.A d).subtype).1.1 ψ₁ (by
      rwa [← Matrix.map_mul, mul_assoc k₁⁻¹, Matrix.map_mul (L := k₁⁻¹), ← mul_assoc Y₁, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries U₁), mul_assoc, ← Matrix.map_mul, ← mul_assoc k₂⁻¹])
  rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc Q₂.a, mul_inv_of_mem_fiber κ.binary_cubic_covariant_holds h_loc_9411.1, mul_one, ← R.hi] at ψ
  have := homogeneous_component_map ev (matrix_point_compatibility_descend (j := i.comp C) (r.A d).subtype Subtype.val_injective (matrix_compatibility_of_subspace_weight r.matrix_bound_of_embedding_weights.1 ψ))
  obtain ⟨α, y, h, c, E, E', o, o', w⟩ := κ.zero_free_polydisc_iff_ring_bifiltration.vanishing_of_monomial_relations L cp a₁ h₁ a₂ h₂ _ _ _ _ _ ((R.ev t ev v).2.1 ▸ this)
  obtain ⟨γ, g, rfl⟩ := exists_witness_of_equiv_pullbacks h (Nat.coprime_one_left p) three_pos (curve_point_vanishing_of_fiber_hypotheses κ.binary_cubic_covariant_holds) (subgroup_decomposition_preserved h c (mul_mem_matrix_set m₂ (inv_mem_matrix_set κ.binary_cubic_covariant_holds m₁)))
  exact ⟨γ, g, c, y, E, E', o, o', (one_smul ℂ _).symm.trans w⟩
theorem exists_level_element_of_equiv {x₁ x₂ : a'.R →+* e.W} (s₁ : 𝔞.SiegelGeneratorStep a a' x x₁ P Q₁) (s₂ : 𝔞.SiegelGeneratorStep a a' x x₂ P Q₂)
    (m : dist_le_of_observable_family_close (maximalIdeal _) (e.ι.comp x₁) (e.ι.comp x₂)) (c : matrix_congruent_at_level (3 * L) Q₁.a Q₂.a) : ∃ k ∈ exists_subgroup_matrix_decomposition D p (3 * L), Eq Q₁ (Q₂.exists_congruent_factor k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.pow_100 r N 𝔞
  obtain ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  have m₁ := s₁.2.2.2.1
  have m₂ := s₂.2.2.2.1
  have ha := s₁.2.1
  have h : ∀ t ev, r.IntegralMatrixHypotheses d t ev → ev.comp z₁ = ev.comp z₂ ∧ (Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev = 1 := fun t ev v => by
    obtain ⟨γ, u, q, y, E, E', o, o', w⟩ := h t ev v
    obtain ⟨δ, u', s⟩ := exists_witness_of_equiv_pullbacks (exists_intertwining_congruence_element u) (Nat.coprime_one_left p) (differential_square_estimate ((curve_point_vanishing_of_fiber_hypotheses κ.binary_cubic_covariant_holds).mul_left cp)) ((curve_point_vanishing_of_fiber_hypotheses κ.binary_cubic_covariant_holds).mul_left cp)
      ⟨(hermitian_contraction_mem u).1, valuation_condition_iff_cartier_1.2 fun l => (valuation_condition_iff_cartier_1.1 q l).trans (mul_inv_of_mem_fiber κ.binary_cubic_covariant_holds m₁.1 ▸ (valuation_condition_iff_cartier_1.1 c l).symm.coeff_mul_sub_extremes_mem (cartier_sub_self (norm_nonneg _))
        (norm_nonneg _) (cartier_operator_and_inv m₂) (unit_condition_iff_cartier.1 m₁.2.2 l)), (hermitian_contraction_mem u).2.2⟩
    rw [s] at o' w
    have o' := power_series_evaluation_transform u' o'
    have z := sta_101 o o' (weighted_partial_coeff_matrix (analytic_matrix_bounds_symm (R.galois_valuation_estimate H₁ v)) (weighted_partial_coeff_matrix m (R.galois_valuation_estimate H₂ v)))
    rw [← z] at o'
    rw [power_series_evaluation_unique_1 κ.binary_cubic_covariant_holds (dvd_mul_right 3 L) o o'] at w
    exact ⟨z, Matrix.map_injective (f := e.w.V.subtype) Subtype.val_injective ((analytic_growth_of_local_bounds o (w.symm.trans (Matrix.one_mul E).symm)).trans
      (Matrix.map_one _ rfl rfl).symm)⟩
  obtain rfl : z₁ = z₂ := RingHom.ext fun s => sub_eq_zero.1 (R.sep _ fun t ev v =>
    (map_sub ev _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun (h t ev v).1 s)))
  have g : Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹ = 1 := Matrix.ext fun s s' => sub_eq_zero.1 (R.sep _ fun t ev v => (map_sub ev _ _).trans
    (sub_eq_zero.2 (congrFun₂ ((h t ev v).2.trans (Matrix.map_one _ (map_zero ev) (map_one ev)).symm) s s')))
  obtain ⟨rfl, A₁, B₁, ⟨E₁, o₁, w₁⟩, n₁, t₁⟩ := H₁
  obtain ⟨rfl, A₂, B₂, ⟨E₂, o₂, w₂⟩, n₂, t₂⟩ := H₂
  have n := weighted_partial_coeff_matrix n₁ (analytic_matrix_bounds_symm n₂)
  obtain ⟨Y, t⟩ := κ.exists_unique_self_adjoint_projection ha R.pd n
  obtain rfl := κ.matrix_lift_unique_1 ha R.pd n₁ (κ.matrix_lift_trans ha R.pd n t n₂ t₂) t₁
  have u₁ := map_aeval_matrix (eval_fixed_of_mem A₁) i
  have g : k₂⁻¹.map i = Y * k₁⁻¹.map i := (κ.projection_congruent_one ha R.pd n₂ t₂).1.1.1.mul_left_cancel (by
    rw [← nonsing_inv_mul_cancel_right _ (Y₂ * _) (analytic_at_det_of_entries (siegel_arithmetic_action_mul (κ.projection_congruent_one ha R.pd n₁ t₁).1 u₁)), g, one_mul, mul_assoc])
  obtain ⟨q, rfl⟩ := κ.eq_of_coefficient_map_eq ha R.pd n t (ring_bifiltration_of_mul_right (induced_homology_map (exists_nonzero_product_inv_mem B₁ (analytic_at_det_of_entries A₁)) i) (analytic_at_det_of_entries u₁).isRegular (g ▸ induced_homology_map (exists_nonzero_product_inv_mem B₂ (analytic_at_det_of_entries A₂)) i))
  have ii : Function.Injective i := .of_comp (f := (r.A d).subtype) (R.hi ▸ κ.bounded_product_inclusion_injective r : Function.Injective ((r.A d).subtype.comp i))
  obtain rfl : f₁ = f₂ := RingHom.ext fun s => ii (DFunLike.congr_fun q s)
  obtain rfl : k₂ = k₁ := inv_inj (Matrix.map_injective ii (g.trans (one_mul _))) (analytic_at_det_of_entries A₂)
  obtain ⟨γ, u, y, w⟩ := (affine_ratio_cover_compatibility o₁).1 o₂
  have lift_compatibility_of_intertwining := mul_mem_matrix_set (hermitian_contraction_mem (p := p) (generated_le_of_subset (dvd_mul_right 3 L) u)) m₁
  exact ⟨_, (matrix_congruent_cancel κ.binary_cubic_covariant_holds lift_compatibility_of_intertwining m₂).1 (valuation_condition_iff_cartier_1.2 fun l => one_mul Q₂.a ▸ (valuation_condition_iff_cartier_1.1 (hermitian_contraction_mem u).2.1 l).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 c l) (norm_nonneg _)
    (cartier_operator_of_transform _) (cartier_operator_and_inv m₂)), eq_of_transformed_field_eq u ⟨y, (mul_assoc _ _ _).symm.trans (by rw [mul_inv_of_mem_fiber κ.binary_cubic_covariant_holds m₂.1, one_mul]),
      show Q₂.E * _ = _ by rw [w₂, w₁, Matrix.mul_assoc, w]⟩⟩
theorem exists_congruent_level_factor (s₁ : 𝔞.SiegelGeneratorStep a a₁ x x₁ P Q₁) (s₂ : 𝔞.SiegelGeneratorStep a a₂ x x₂ P Q₂) : ∃ k ∈ exists_subgroup_matrix_decomposition D p (3 * L), Eq Q₁ (Q₂.exists_congruent_factor k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.pow_100 r N 𝔞
  obtain ⟨_, _, _, _, _, _, _, _, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨γ, u, q, y, E, E', o, o', -⟩ := h t ev v
  obtain ⟨_, o₁⟩ := (exists_paired_evaluation_bounds s₁).2
  have c1 := Nat.coprime_one_left p
  have m₁ := s₁.2.2.2.1
  obtain ⟨z, ⟨⟨_, w⟩, n⟩, -⟩ := scaled_ball_mean_le_integral o' (germ_expression_bound_transport ((e.weighted_monomial_mem.tower_1 L 0 cp).2.2 1 c1 _ _ _ (exists_intertwining_congruence_element u) (by
    rw [one_pow, mul_one]; exact theta_level_comparison o₁ o (R.galois_valuation_estimate H₁ v))))
  have t := masked_extension_iff (P := Q₁) (exists_intertwining_congruence_element u) c1
  obtain ⟨z, rfl, s⟩ := κ.exists_siegel_step_lift cp s₁ t (mul_mem_matrix_set (hermitian_contraction_mem u) m₁) s₂.2.1 w
  obtain ⟨k, m, g⟩ := κ.exists_level_element_of_equiv cp s s₂ (weighted_partial_coeff_matrix n (analytic_matrix_bounds_symm (R.galois_valuation_estimate H₂ v))) (valuation_condition_iff_cartier_1.2 fun l => by
    have := (valuation_condition_iff_cartier_1.1 q l).coeff_mul_sub_extremes_mem (cartier_sub_self (a := Q₁.a) (norm_nonneg _)) (norm_nonneg _) (cartier_operator_of_transform _) (cartier_operator_and_inv m₁)
    rwa [mul_assoc, inv_mul_of_mem_fiber κ.binary_cubic_covariant_holds m₁.1, mul_one] at this)
  exact ⟨k, m, eq_trans_1 t g⟩
omit cp
theorem etale_section_comparison (exs : integral_matrix_algebra_condition (rfl : polynomial_elimination_hypothesis = IntegralMatrixHypotheses _) e) (c : M.Coprime p) (f : DifferentialGeneratingSystem P 𝔞.h 𝔞.b) (h : 𝔞.EtaleSolution M P Q) (m : P.a ∈ exists_subgroup_matrix_decomposition D p 3)
    (m' : Q.a ∈ exists_subgroup_matrix_decomposition D p 3) {a a' : AnalyticLocalSection e.w 𝒞 e.s (3 * M ^ 2)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {x E x' E'} (o : a.power_series_evaluation_condition x P.y E)
    (o' : a'.power_series_evaluation_condition x' Q.y E') : ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.SiegelGeneratorStep a a' x₀ x₀' P Q := by
  obtain ⟨P', Q', b, b', z, z', u, v, s⟩ := h
  have cp := c.pow_left 2
  obtain ⟨γ, g, u⟩ := intermediate_field_of_inverse_eq_base κ.binary_cubic_covariant_holds u m s.2.2.1
  obtain ⟨_, o₁⟩ := (exists_paired_evaluation_bounds s).1
  obtain ⟨c₁, h, c', h', η, g₀, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, rfl, q⟩ := local_orbit_comparison cp ha s.1 g o (u.1 ▸ o₁)
  obtain ⟨w, -, rfl, -⟩ := κ.exists_weierstrass_coordinate_lift f (κ.exists_primitive_element_over_basis r N 𝔞).2.1 m c h o₂
  obtain rfl : (w.comp η₂).comp η₁ = z := comp_inclusion_injective q
  obtain ⟨a₂, x₂, Q₂, s₂⟩ := exs r κ.zero_free_polydisc_iff_ring_bifiltration N 𝔞 P f m M c c₁ h w _ o₂
  obtain ⟨k, mk, t⟩ := κ.exists_congruent_level_factor cp s (κ.siegel_step_pullback (κ.siegel_step_pullback s₂ h' orbit_approximation_even_scale v₂ m triv) s.1 (exists_intertwining_congruence_element g) v₁ s.2.2.1 u)
  obtain ⟨z₀, rfl, s₃⟩ := κ.exists_siegel_step_lift cp (κ.siegel_step_congruent_factor (κ.siegel_step_pullback s₂ ha orbit_approximation_even_scale v₀ m triv) mk) (equivalence_symm (eq_trans_1 v t)) m' ha' o'
  exact ⟨_, _, rfl, rfl, s₃⟩
end PrimeMatrixBounds
theorem exists_congruent_level_factor (k : IntegralMatrixHypotheses fun e => LaurentSeriesSpecialization e → PrimeMatrixBounds e) : prime_ideal_lifting_condition_6 := k.mono fun _ κ _ zero_free_polydisc_iff_ring_bifiltration _ _ _ _ _ _ _ _ _ _ _ _ cp => (κ zero_free_polydisc_iff_ring_bifiltration).exists_congruent_level_factor cp
theorem etale_section_comparison (k : IntegralMatrixHypotheses fun e => LaurentSeriesSpecialization e → PrimeMatrixBounds e) (exs : polynomial_elimination_hypothesis) : prime_ideal_reduction_condition := (k.eve_100 exs).mono
  fun _ ⟨κ, u⟩ _ zero_free_polydisc_iff_ring_bifiltration _ _ _ _ _ c f h m m' _ ha _ ha' _ _ _ _ => (κ zero_free_polydisc_iff_ring_bifiltration).etale_section_comparison u c f h m m' ha ha'

end finite_scale_index.RankedValueSpace.X
