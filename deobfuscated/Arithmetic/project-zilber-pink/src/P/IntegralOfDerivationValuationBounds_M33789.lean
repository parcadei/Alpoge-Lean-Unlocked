import P.OrthogonalMatrixSplitting_M54230
import P.ExistsRingMapsWithNilpotentImages_M59891
import P.AutomorphyFactorAction_M72960
import P.MatrixBoundsOfEntrywiseApprox_M96109

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.LocalSubgroupData
open Matrix Complex Filter Topology finite_scale_index.analytic_matrix_data.Ab
open analytic_on_complex_ball (local_parameter)
open analytic_on_complex_ball.P (matrix_action_mem_of_maps_le)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)

structure IrreducibleChartCriterion : Prop where
  cn : analytic_on_complex_ball.smooth_continuity_condition_2
  complex_of_rooted_direction_system : theta_relations_field_condition
  jacobian_matrix_identity : analytic_continuity_condition_9
  f670928 : analytic_continuity_condition_6
  it : analytic_differentiability_condition_5
  rk : etale_solution_power_invariance
  un : siegel_family_polynomial_condition
  affine_lie_morphism_of_torsion_fixed : compatible_etale_solutions_in_towers
  block_diagonal_adjoint : adjoint_dilate_cover
  el : orthogonal_splitting_polynomial_estimate
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (H : IrreducibleChartCriterion) {k w r : ℕ} {f f' g g' : differential_generation_condition D} {x y y' : complex_coordinate_condition D.n ℝ} {c d : RationalAndLocalMatrixData D} {a : transform_compatible D.n ℚ}
  {β γ : matrix_transformation_group D.n} {e : transform_compatible D.n ℝ} {θ η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {h h' : transform_compatible D.n ℂ}

theorem exists_map_of_cone_preserving (σ : ℂ ≃+* ℂ) (A B : transform_compatible D.n ℂ) : (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem map_field_matrix_eq (σ : ℂ ≃+* ℂ) : (intermediate_field_of_polynomial_hypotheses D a).map σ = intermediate_field_of_polynomial_hypotheses D a := Matrix.ext fun i j => by simp [intermediate_field_of_polynomial_hypotheses, exists_positive_trace_ratio]
theorem matrix_lift_mul_2 (a b : transform_compatible D.n ℚ) : intermediate_field_of_polynomial_hypotheses D (a * b) = intermediate_field_of_polynomial_hypotheses D a * intermediate_field_of_polynomial_hypotheses D b :=
  (congrArg (·.map ofReal) (L.matrix_transform_mul_1 a b)).trans (Matrix.map_mul (f := ofRealHom))
theorem real_lift_inverse_height (γ : matrix_transformation_group D.n) : exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) = L.exists_congruent_lift_of_small_coordinates ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem local_parameter_inverse_identity (γ : matrix_transformation_group D.n) : intermediate_field_of_polynomial_hypotheses D (inv_height_bound_iff_mul_mem γ) = local_parameter D γ := Matrix.ext fun i j => by simp [intermediate_field_of_polynomial_hypotheses, exists_positive_trace_ratio, inv_height_bound_iff_mul_mem, local_parameter]
theorem height_estimate_transfer : height_estimate_of_quartic_duplication D (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ)) k f = analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f := by rw [real_lift_inverse_height, analytic_matrix_data.K.height_estimate_transform]
theorem number_field_generation_bounds_self : NumberFieldGenerationBounds D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem slash_action_congr (e : ∀ x ∈ D.X, f x = g x) (m : γ ∈ D.norm_kronecker_eq_mul 3) (hx : x ∈ D.X) : analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f x = analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k g x :=
  congrArg (· / _) (e _ (matrix_action_mem_of_maps_le (admissible_of_mem_level m) hx))
theorem complex_cancellation {A B Z E : transform_compatible D.n ℂ} (u : IsUnit A.det) (v : IsUnit B.det) (q : A * E = E * A) (h : A⁻¹ * E = B⁻¹ * Z * E) :
    B * E = Z * A * E := calc
  _ = B * (A⁻¹ * E) * A := by rw [mul_assoc, mul_assoc, ← q, nonsing_inv_mul_cancel_left _ _ u]
  _ = _ := by rw [h, mul_assoc B⁻¹, mul_nonsing_inv_cancel_left _ _ v, mul_assoc, ← q, mul_assoc]
theorem eval_map_eq_zero (σ : ℂ →+* ℂ) {R : Polynomial (MvPolynomial (Fin r) ℂ)} {v : Fin r → ℂ} {z : ℂ}
    (h : (R.map (MvPolynomial.eval v)).eval z = 0) :
    ((R.map (MvPolynomial.map σ)).map (MvPolynomial.eval (σ ∘ v))).eval (σ z) = 0 := by
  have := congrArg σ h
  rwa [Polynomial.eval_map, Polynomial.hom_eval₂, map_zero, show σ.comp (MvPolynomial.eval v) =
    (MvPolynomial.eval (σ ∘ v)).comp (MvPolynomial.map σ) from MvPolynomial.ringHom_ext (by simp) (by simp),
    ← Polynomial.eval_map, ← Polynomial.map_map] at this

include H
theorem rational_matrix_of_level_three (m : γ ∈ D.norm_kronecker_eq_mul 3) : rational_transform_condition_1 D (inv_height_bound_iff_mul_mem γ) := (H.el D).2.2.1 γ m
theorem bounded_relation_complexity_of_section_coordinate (q : rational_transform_condition_1 D a) : analytic_on_complex_ball.differential_height_family_condition D (exists_positive_trace_ratio a) := ((H.el D).2.1 a q).2.1
theorem integral_of_derivation_valuation_bounds (m : f ∈ D.affine_pullback_mem) (hx : x ∈ D.X) : analytic_at_point D f x := (H.it D f).1.1 m.1 x hx
theorem eq_on_of_eventually_eq (m : f ∈ D.affine_pullback_mem) (m' : g ∈ D.affine_pullback_mem) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (H.it D f).2.2 g _ number_field_generation_bounds_self isPreconnected_connectedComponentIn (fun _ h => ⟨integral_of_derivation_valuation_bounds H m h, integral_of_derivation_valuation_bounds H m' h⟩) y hy e
theorem trace_span_of_paired_scalars {ι : Type} [Finite ι] {f : ι → differential_generation_condition D} (h : ∀ i, FinitelyGeneratedRelAlgClosedBase D k (f i)) : ∃ Γ : Subgroup (matrix_transformation_group D.n),
    Γ.relIndex (D.norm_kronecker_eq_mul 3) ≠ 0 ∧ ∀ γ ∈ Γ, ∀ i, ∀ x ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k (f i) x = f i x := by
  let Γ : Subgroup (matrix_transformation_group D.n) :=
    { carrier := {γ | γ ∈ D.norm_kronecker_eq_mul 3 ∧ ∀ i, ∀ x ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k (f i) x = f i x}
      one_mem' := ⟨one_mem _, fun i x hx => by rw [analytic_matrix_data.K.height_estimate_transform, L.matrix_lift_one, analytic_matrix_data.K.variable_sub_one_mem H.cn hx]⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun i x hx =>
        (translate_arithmetic_action H.cn b.1 hx).symm.trans ((slash_action_congr (a.2 i) b.1 hx).trans (b.2 i x hx))⟩
      inv_mem' := fun a => ⟨inv_mem a.1, fun i x hx => (slash_action_congr (a.2 i) (inv_mem a.1) hx).symm.trans (duplication_height_independent H.cn a.1 hx)⟩ }
  have := fun i => (h i).2.to_subtype
  have : Finite (D.norm_kronecker_eq_mul 3 ⧸ Γ.subgroupOf (D.norm_kronecker_eq_mul 3)) := Finite.of_injective (fun q i => (⟨_, q.out⁻¹.1, q.out⁻¹.2, rfl⟩ :
      (fun γ (y : D.X) => analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k (f i) y) '' D.norm_kronecker_eq_mul 3)) fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 ⟨(q.out⁻¹ * q'.out).2, fun i x hx => (translate_arithmetic_action H.cn q'.out.2 hx).symm.trans ((slash_action_congr (g := analytic_on_complex_ball.height_estimate_of_quartic_duplication D q'.out.1⁻¹ k (f i)) (fun y hy =>
      congrFun (congrArg Subtype.val (congrFun e i)) ⟨y, hy⟩) q'.out.2 hx).trans ?_)⟩
    simpa using duplication_height_independent H.cn q'.out⁻¹.2 hx
  exact ⟨Γ, Subgroup.index_ne_zero_of_finite, fun γ m => m.2⟩

variable {K}
theorem transform_germ_unique (j : K.J c k f f') : analytic_at_point D f c.y ∧ analytic_at_point D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    ∀ g, K.J c k f g ↔ f' =ᶠ[𝓝[D.X] c.y'] g :=
  let ⟨a, b, c, d, _⟩ := (H.jacobian_matrix_identity D K c).2.2.2.1 k f f' j
  ⟨a, b, c, d⟩
theorem relation_congr_on (j : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' :=
  (germ_relation_iff_eventually_equal K H.jacobian_matrix_identity (((transform_germ_unique H j).2.2.2 g').2 (eventually_mem_nhdsWithin.mono b))).2 (eventually_mem_nhdsWithin.mono a)
variable (K)
theorem comp (c d : RationalAndLocalMatrixData D) (h : d.y = c.y') : ∃ u : RationalAndLocalMatrixData D, u.σ = c.σ.trans d.σ ∧ u.y = c.y ∧ u.y' = d.y' ∧
    u.h = d.h * c.h.map d.σ ∧ K.lam u = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J d k f' f'' → (K.J u k f f'' ↔ K.J c k f f') := by
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, -, h_loc_20248, h_loc_7277⟩ := (H.jacobian_matrix_identity D K c).2.2.2.2.2.2.2.1 d h
  obtain ⟨d', evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := (H.jacobian_matrix_identity D K d).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, le_mul_pow_succ_of_div_le, -, integer_height_one_prime, v6⟩ := (H.jacobian_matrix_identity D K u).2.2.2.2.2.2.2.1 d' (blm_100.trans triple_sub_one_mul_eq_zero.symm)
  have ev : v = c := ext_of_coordinates_and_lambda K (by rw [v1, u1, evr_100]; ext z; simp) (v2.trans mem_subfield_of_algebraic_sequence) (v3.trans (def_100.trans h)) (by
    rw [le_mul_pow_succ_of_div_le, par_102, evr_100, u4, ← exists_map_of_cone_preserving, nonsing_inv_mul_cancel_left _ _ d.ok.2.2.1.1]
    exact Matrix.ext fun _ _ => d.σ.symm_apply_apply _) (H.jacobian_matrix_identity D K c).1 (d.σ.injective (by
      rw [integer_height_one_prime, evr_100, map_mul, RingEquiv.apply_symm_apply, h_loc_20248, mul_assoc, mul_comm (K.lam d), auxiliary_height_bound, mul_one]))
  exact ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248, fun k f f' f'' j => ⟨fun i => ev ▸ v6 _ _ _ _ i ((polynomial_matrix_data_1 _ _ _).1 j), fun i => h_loc_7277 _ _ _ _ i j⟩⟩
theorem mk (c : RationalAndLocalMatrixData D) (a : N.ProductFieldAutomorphism D h) (hy : y ∈ D.X) (t : N.real_pair_transform_condition D h y y') {l : ℂ} (analytic_at_of_local_condition : l ≠ 0) : ∃ d : RationalAndLocalMatrixData D, d.σ = .refl ℂ ∧
    d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = l ∧ ∀ k f f', analytic_at_point D f' y' → f =ᶠ[𝓝[D.X] y] l ^ k • exists_homogeneous_block_restriction D h k f' → K.J d k f f' := by
  obtain ⟨d, d1, rfl, rfl, rfl, valuation_bound_of_zero_free_polydisc⟩ := (H.jacobian_matrix_identity D K c).2.2.2.2.2.2.2.2.2 h a y hy y' t
  let d' : RationalAndLocalMatrixData D := ⟨d.σ, d.y, d.y', d.h, d.s * l, d.ok.1, d.ok.2.1, a, mul_ne_zero d.ok.2.2.2.1 analytic_at_of_local_condition, d.ok.2.2.2.2⟩
  have e : K.lam d' = l := (mul_right_comm _ _ _).trans ((congrArg (· * l) valuation_bound_of_zero_free_polydisc).trans (one_mul l))
  exact ⟨d', d1, rfl, rfl, rfl, e, fun k f f' p q => (((H.jacobian_matrix_identity D K d').2.2.2.2.2.2.2.2.1 d1).2 k f f').2 ⟨p, e.symm ▸ q⟩⟩
include K in
theorem height_estimate_transform_eq (q : rational_transform_condition_1 D a) (hx : x ∈ D.X) : exists_homogeneous_block_restriction D (intermediate_field_of_polynomial_hypotheses D a) k f x = height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) k f x :=
  congrArg (f · / _) (H.complex_of_rooted_direction_system D K _ (AnalyticContinuity_5.product_automorphism_complexify (bounded_relation_complexity_of_section_coordinate H q).1) x hx _ (AnalyticContinuity_5.real_pair_transform_of_mul_vec_mem ((bounded_relation_complexity_of_section_coordinate H q).2 x hx))).1
theorem eventually_analytic_orbit_relation (c : RationalAndLocalMatrixData D) (q : rational_transform_condition_1 D a) (hy : y ∈ D.X) : ∃ m : RationalAndLocalMatrixData D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = exists_positive_trace_ratio a *ᵥ y ∧ m.h = intermediate_field_of_polynomial_hypotheses D a ∧
    K.lam m = 1 ∧ ∀ k f, analytic_at_point D f (exists_positive_trace_ratio a *ᵥ y) → K.J m k (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) k f) f :=
  let ⟨m, a, b, c, d, e, p⟩ := mk K H c (AnalyticContinuity_5.product_automorphism_complexify (bounded_relation_complexity_of_section_coordinate H q).1) hy (AnalyticContinuity_5.real_pair_transform_of_mul_vec_mem ((bounded_relation_complexity_of_section_coordinate H q).2 y hy)) one_ne_zero
  ⟨m, a, b, c, d, e, fun k f h => p k _ f h (eventually_mem_nhdsWithin.mono fun x hx => by
    rw [one_pow, one_smul]; exact (height_estimate_transform_eq K H q hx).symm)⟩
omit K in
theorem conjugate_commutation_criterion (contract_wedge : admissible_transform D e) (s : c.σ = .refl ℂ) : c.h * e.map ofReal = e.map ofReal * c.h :=
  (H.f670928 D e contract_wedge).2.2.1 c fun _ _ => by rw [s]; rfl
include K in
theorem matrix_intertwines_complexification (c : RationalAndLocalMatrixData D) (contract_wedge : admissible_transform D e) (q : rational_transform_condition_1 D a) : intermediate_field_of_polynomial_hypotheses D a * e.map ofReal = e.map ofReal * intermediate_field_of_polynomial_hypotheses D a :=
  let ⟨_, a, _, _, d, _⟩ := eventually_analytic_orbit_relation K H c q c.ok.1
  d ▸ conjugate_commutation_criterion H contract_wedge a
theorem pre (q : rational_transform_condition_1 D a) (hy : y ∈ D.X) (e : d.y = exists_positive_trace_ratio a *ᵥ y) : ∃ u : RationalAndLocalMatrixData D, u.σ = d.σ ∧ u.y = y ∧ u.y' = d.y' ∧
    u.h = d.h * intermediate_field_of_polynomial_hypotheses D a ∧ K.lam u = K.lam d ∧ ∀ k f f', K.J d k f f' → K.J u k (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) k f) f' := by
  obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq⟩ := eventually_analytic_orbit_relation K H d q hy
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248, h_loc_7277⟩ := comp K H m d (e.trans ad_cube_apply_eq_ad_apply.symm)
  exact ⟨u, by rw [u1, m1]; rfl, mem_subfield_of_algebraic_sequence.trans dot_product_singleton_words, triple_sub_one_mul_eq_zero, by rw [u4, number_field_polynomial_data_2, map_field_matrix_eq], by rw [h_loc_20248, core_condition_22, map_one, one_mul],
    fun k f f' j => (h_loc_7277 _ _ _ _ j).2 (linear_independence_eq k f (e ▸ (transform_germ_unique H j).1))⟩
theorem post (c : RationalAndLocalMatrixData D) (q : rational_transform_condition_1 D a) : ∃ u : RationalAndLocalMatrixData D, u.σ = c.σ ∧ u.y = c.y ∧ u.y' = exists_positive_trace_ratio a *ᵥ c.y' ∧ u.h = intermediate_field_of_polynomial_hypotheses D a * c.h ∧
    ∀ k f, ∀ f' ∈ D.affine_pullback_mem, K.J u k f f' ↔ K.J c k f (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) k f') := by
  obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, -, linear_independence_eq⟩ := eventually_analytic_orbit_relation K H c q c.ok.2.1
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, -, h_loc_7277⟩ := comp K H c m dot_product_singleton_words
  exact ⟨u, by rw [u1, m1]; rfl, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero.trans ad_cube_apply_eq_ad_apply, by rw [u4, number_field_polynomial_data_2, m1]; rfl,
    fun k f f' p => h_loc_7277 _ _ _ _ (linear_independence_eq k f' (integral_of_derivation_valuation_bounds H p (ad_cube_apply_eq_ad_apply ▸ m.ok.2.1)))⟩
theorem exists_composite_jet_relation (q : rational_transform_condition_1 D a) (s : d.σ = c.σ) (e : d.y = exists_positive_trace_ratio a *ᵥ c.y) : ∃ T : RationalAndLocalMatrixData D, T.σ = .refl ℂ ∧ T.y = c.y' ∧ T.y' = d.y' ∧
    T.h * c.h = d.h * intermediate_field_of_polynomial_hypotheses D a ∧ K.lam T * K.lam c = K.lam d ∧
    ∀ k f f' f'', K.J d k f f' → (K.J T k f'' f' ↔ K.J c k (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) k f) f'') := by
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248, h_loc_7277⟩ := pre K H q c.ok.1 e
  obtain ⟨c', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := (H.jacobian_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction⟩ := comp K H c' u (mem_subfield_of_algebraic_sequence.trans a3.symm)
  refine ⟨T, by rw [t1, a1, u1, s]; ext z; simp, t2.trans a2, matrix_submodule_bound_combined.trans triple_sub_one_mul_eq_zero, ?_, by
    rw [valuation_of_lie_reduction_1, u1, s, h_loc_20248, mul_right_comm, iterate_two_pow_le_ack, one_mul], fun k f f' f'' j => (polynomial_criterion_of_valuation_reduction _ _ _ _ (h_loc_7277 _ _ _ j)).trans (iterate_ack_le_higher_ack _ _ _).symm⟩
  rw [integral_base_of_positive_level, u4, le_one_sub_inv_mul, u1, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _,
    nonsing_inv_mul_cancel_right _ _ c.ok.2.2.1.1]

variable {K} (B : AnalyticParametrization 3 k θ)
include B
theorem exists_compatible_local_parameter (contract_wedge : admissible_transform D e) (eval_complexity_bound : K.theta_pair_condition c k η θ) (s : d.σ = c.σ) (p : d.y = c.y) (differentiable_at_jacobian_det : K.theta_pair_condition d k η θ) : ∃ β ∈ D.norm_kronecker_eq_mul 3,
    d.y' = arithmeticAction_1 β c.y' ∧ (c.σ = .refl ℂ → d.h * e.map ofReal = local_parameter D β * c.h * e.map ofReal) ∧
    ∀ w f f', k ∣ w → (K.J d w f f' ↔ K.J c w f (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β w f')) := by
  obtain ⟨c', a1, a2, a3, le_one_sub_inv_mul, -, iterate_ack_le_higher_ack⟩ := (H.jacobian_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨d', evr_100, blm_100, def_100, par_102, -, polynomial_matrix_data_1⟩ := (H.jacobian_matrix_identity D K d).2.2.2.2.2.2.1
  obtain ⟨-, β, m, p1, p2, projection_eq_of_bracket_eq_zero⟩ := H.un D K k r θ B e c' d' η contract_wedge (fun i => (iterate_ack_le_higher_ack _ _ _).1 (eval_complexity_bound i)) (by rw [a1, evr_100, s])
    (by rw [a3, def_100, p]) fun i => (polynomial_matrix_data_1 _ _ _).1 (differentiable_at_jacobian_det i)
  refine ⟨β, m, by rw [← a2, ← blm_100, p1], fun z => complex_cancellation c.ok.2.2.1.1 d.ok.2.2.1.1 (conjugate_commutation_criterion H contract_wedge z) ?_, ?_⟩
  · rw [le_one_sub_inv_mul, par_102, a1, s, z] at p2
    exact p2
  · rintro _ f f' ⟨j, rfl⟩
    rw [iterate_ack_le_higher_ack, polynomial_matrix_data_1, projection_eq_of_bracket_eq_zero]
include K in
theorem regular_function_pullback (v : k ∣ w) (m : FinitelyGeneratedRelAlgClosedBase D w f) (q : rational_transform_condition_1 D a) : FinitelyGeneratedRelAlgClosedBase D w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) w f) := by
  obtain ⟨j, rfl⟩ := v
  exact ((H.rk D K k r θ B).1 j f).1 m a q
theorem regular_column (i : Fin r) : FinitelyGeneratedRelAlgClosedBase D k (θ · i) := ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, m, rfl⟩
  exact funext fun y => automorphic_evaluation_eq H.cn (B.2.2.1 i) m y.2)⟩
theorem up (eval_complexity_bound : K.theta_pair_condition c k θ θ) (t : ∀ x ∈ D.X, ∃ d, EtaleSolution K k θ θ c.σ x d) {ι : Type} [Fintype ι] {w : ι → ℕ} {f : ι → differential_generation_condition D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, FinitelyGeneratedRelAlgClosedBase D (w i) (f i)) : ∃ f' : ι → differential_generation_condition D, (∀ i, FinitelyGeneratedRelAlgClosedBase D (w i) (f' i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d, EtaleSolution K k θ θ c.σ x d ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  choose j hj using v
  obtain rfl : w = fun i => k * j i := funext hj
  obtain ⟨f', p, q⟩ := H.affine_lie_morphism_of_torsion_fixed D K k r θ B c θ D.X ι j f number_field_generation_bounds_self (H.block_diagonal_adjoint D _ c.ok.1).2.1 t c.ok.2.1 eval_complexity_bound m
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, local_congruence_of_intertwining, z⟩ := (H.rk D K k r θ B).2 ι j f m _ c.ok.1
  refine ⟨f', fun i => ⟨((H.rk D K k r θ B).1 _ _).2 _ ((local_congruence_of_intertwining i).map (MvPolynomial.map (c.σ : ℂ →+* ℂ))) ((H.it D _).1.2 fun x hx =>
    (q x hx).elim fun d h => h.1.2.1 ▸ (transform_germ_unique H (h.2 i)).2.1) fun s x hx => ?_, p i⟩, q⟩
  obtain ⟨d, ⟨d1, rfl, d3⟩, analytic_complexity_bound⟩ := q x hx
  have s0 := pow_ne_zero k d.ok.2.2.2.1
  convert eval_map_eq_zero (c.σ : ℂ →+* ℂ) ((z (c.σ.symm (s / d.s ^ k)) _ d.ok.1).2 i).1 using 2
  · rw [RingHom.coe_coe, map_mul, map_pow, RingEquiv.apply_symm_apply, ← d1, (transform_germ_unique H (analytic_complexity_bound i)).2.2.1, pow_mul, ← mul_assoc,
      ← mul_pow, div_mul_cancel₀ _ s0]
  · refine congrArg (Polynomial.map · _) (congrArg _ (funext fun l => (map_mul c.σ _ _).trans ?_).symm)
    rw [RingEquiv.apply_symm_apply, ← d1, (transform_germ_unique H (d3 l)).2.2.1, ← mul_assoc, div_mul_cancel₀ _ s0]
    rfl
theorem exists_prime_le_of_derivative_det_not_mem (eval_complexity_bound : K.theta_pair_condition c k θ θ) (t : conjugate_point_condition c.σ (K.theta_pair_condition · k θ θ)) {ι : Type} [Fintype ι] {w : ι → ℕ} {f' : ι → differential_generation_condition D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, FinitelyGeneratedRelAlgClosedBase D (w i) (f' i)) : ∃ f : ι → differential_generation_condition D, (∀ i, FinitelyGeneratedRelAlgClosedBase D (w i) (f i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d : RationalAndLocalMatrixData D, d.σ = c.σ ∧ d.y = x ∧ K.theta_pair_condition d k θ θ ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  obtain ⟨c', a1, -, -, -, -, iterate_ack_le_higher_ack⟩ := (H.jacobian_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨f, p, q⟩ := up H B (c := c') (fun i => (iterate_ack_le_higher_ack _ _ _).1 (eval_complexity_bound i)) (fun x hx => by
    obtain ⟨d, d1, d2, d3⟩ := (t x hx).1
    obtain ⟨d', evr_100, -, def_100, -, -, polynomial_matrix_data_1⟩ := (H.jacobian_matrix_identity D K d).2.2.2.2.2.2.1
    exact ⟨d', by rw [evr_100, a1, d1], def_100.trans d2, fun i => (polynomial_matrix_data_1 _ _ _).1 (d3 i)⟩) v m
  refine ⟨f, fun i => (p i).imp_right (iterate_ack_le_higher_ack _ _ _).2, fun x hx => ?_⟩
  obtain ⟨d, ⟨d1, d2, d3⟩, analytic_complexity_bound⟩ := q x hx
  obtain ⟨d', evr_100, blm_100, -, -, -, polynomial_matrix_data_1⟩ := (H.jacobian_matrix_identity D K d).2.2.2.2.2.2.1
  exact ⟨d', by rw [evr_100, d1, a1]; rfl, blm_100.trans d2, fun i => (polynomial_matrix_data_1 _ _ _).1 (d3 i), fun i => (polynomial_matrix_data_1 _ _ _).1 (analytic_complexity_bound i)⟩

end finite_scale_index.analytic_matrix_data.LocalSubgroupData
