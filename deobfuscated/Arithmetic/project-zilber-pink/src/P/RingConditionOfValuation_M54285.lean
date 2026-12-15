import P.BoundedProductRing_M58395

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.box_residue
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open Subring (inclusion closure)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {y y' : complex_coordinate_condition D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : transform_compatible D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : PadicComplexValuation p} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l}
variable (A : W.LocalArithmeticCompatibility H N)
include A
theorem bounded_theta_hom_iff_etale (etale_reduction_of_etale_coordinates : specialization_differential_valuation) {R : Type} [CommRing R] (φ : W.S j →+* R) : BoundedThetaHom (φ ∘ (W.P j).t) ↔ φ.Etale :=
  ((etale_reduction_of_etale_coordinates _ _ _ (A.exists_unique_adic_variable_lift j).1).2.2.2.1 R φ).1
theorem exists_compatible_level_action {γ : matrix_transformation_group D.n} (m : γ ∈ D.norm_kronecker_eq_mul 3) : ∃ y y' u, C.GaloisLevelCompatibility (.refl ℂ) y y' u ∧ W.AdmissibleSubobjectAction (.refl ℂ) u (W.π (pairing_condition_of_abs_det_le γ.1)).toRingEquiv := by
  obtain ⟨y, k, -⟩ := A.den ∅
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) (galois_compatibility_refl (inv_mem m) k)
  refine ⟨_, _, _, galois_compatibility_refl (inv_mem m) k, ?_⟩
  rwa [show (W.π (pairing_condition_of_abs_det_le γ.1)).toRingEquiv = Ψ from RingEquiv.ext fun a => A.ext fun x z e => by
    obtain ⟨M, L, h⟩ := A.field_tower_polynomial_criterion a
    have := (t.lv M L a).2 h _ _ _ z (galois_compatibility_refl (inv_mem m) (matrix_action_mem_of_maps_le m e.1)) conjugate_period_lattice_refl ((A.integral_hypotheses_action_iff m e.1).1 e)
    rwa [← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action] at this]
theorem etale_inclusion_of_chart_extension (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (k : WeightedPullbackData D D d α) (h : BoundedProjectionData W j j' α S) (r : W.EtaleChartExtension V M j S) : (inclusion h.1).Etale := by
  have logarithmic_error_bound_1 := (bounded_theta_hom_iff_etale A etale_reduction_of_etale_coordinates _).2 r.exists_unique_adic_variable_lift
  obtain ⟨⟨e, du⟩, q⟩ := aev_100 _ _ _ logarithmic_error_bound_1
  have hd : ∀ b (a : S), W.d j b a = e b a := fun b a => by
    have := (q e du).2 W.F S.subtype ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom)
      (fun x y => ((W.d j b).leibniz x.1 y.1).trans (by rw [smul_eq_mul, smul_eq_mul, mul_comm y.1]; rfl)) a
    refine this.trans ((Finset.sum_congr rfl fun c _ => ?_).trans (Finset.sum_ite_eq_of_mem _ b (fun c => (e c a).1) (Finset.mem_univ b)))
    rw [show ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom) ((inclusion r.le ∘ (W.P j).t) c) = _ from
      ((A.exists_unique_adic_variable_lift j).2.2.2.1 b _).symm, ((A.exists_unique_adic_variable_lift j).2.1.dt b c).1]
    split_ifs <;> simp
  let φ : W.S j' →+* S := ((W.π α : W.F →+* W.F).comp (W.S j').subtype).codRestrict S fun a => h.1 ⟨a, a.2, rfl⟩
  obtain ⟨ρ, hρ⟩ := representation_mul_inv (A.exists_unique_adic_variable_lift j').2.1 (A.exists_unique_adic_variable_lift j').2.2.1.1
  have m := (A.hk j j' d α k).1
  let ci : transform_compatible s.N S := of fun a b => ⟨_, (h.2 a b).1⟩
  have J : (of fun b i => e i (φ ((W.P j').t b))) * ((W.P j).l.map (inclusion r.le) * (ci * ρ.map φ : Matrix _ _ S) : Matrix _ _ S) = 1 :=
    Matrix.map_injective S.subtype_injective (by
      dsimp only
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.map_one _ (map_zero _) (map_one _)]
      refine (congrArg₂ _ ((congrArg₂ _ (Matrix.ext fun b i => (hd i _).symm) rfl).trans m.jac.symm) rfl).trans ?_
      rw [Matrix.mul_assoc]
      refine (congrArg₂ _ rfl (mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 m.lie.1))).trans ?_
      exact Matrix.map_mul.symm.trans (by rw [hρ, Matrix.map_one _ (map_zero _) (map_one _)]))
  exact etale_inclusion_of_etale_map (φ := φ) (fun _ => rfl) _ ((bounded_theta_hom_iff_etale A etale_reduction_of_etale_coordinates φ).1 (((etale_reduction_of_etale_coordinates _ _ _ logarithmic_error_bound_1).2.2.2.2 inferInstance).2 e _ du
    ((isUnit_transpose _).1 (.of_mul_eq_one _ J))))
theorem etale_integrally_closed_extension (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (r : W.EtaleChartExtension V M' j' S') : ∃ e : W.pS α (W.S j') ≤ W.pS α S', IsNoetherianRing (W.pS α (W.S j')) ∧
    IsIntegrallyClosed (W.pS α (W.S j')) ∧ (inclusion e).Etale :=
  have q := etale_reduction_of_etale_coordinates _ _ _ (A.exists_unique_adic_variable_lift j').1
  have := q.1
  have := (q.2.2.2.2 inferInstance).1
  ⟨Set.image_mono r.le, isNoetherianRing_of_ringEquiv _ (e721402 (W.S j') _), .of_equiv (e721402 (W.S j') _),
    etale_inclusion_of_etale_map (φ := (e721402 S' _).toRingHom.comp (inclusion r.le)) (fun _ => rfl) _ (etale_comp_3 r.exists_unique_adic_variable_lift (.of_bijective (e721402 S' _).bijective))⟩
variable (P : W.GoodReductionPrime N v)
include P
theorem etale_chart_extension_map (r : W.EtaleChartExtension v.V M j S) (h : DirectSumDecomposition v.V σ) (k : C.GaloisLevelCompatibility σ y y' u) (t : W.AdmissibleSubobjectAction σ u Ψ) : W.EtaleChartExtension v.V M j (S.map Ψ.toRingHom) := by
  have fx : ∀ a ∈ W.S j, Ψ a = a := agree_on_generated_set A (bounded_parameters_of_good_reduction A P h) t
  have le : W.S j ≤ S.map Ψ.toRingHom := fun a m => ⟨a, r.le m, fx a m⟩
  have cs : algebraic_relation_of_cofinite_specializations W.F v.V.toSubring = (algebraic_relation_of_cofinite_specializations W.F v.V.toSubring).map Ψ.toRingHom :=
    le_antisymm (fun a m => ⟨_, (action_and_inverse_preserve_algebraic_relations t h a m).2, Ψ.apply_symm_apply a⟩) (by rintro _ ⟨a, m, rfl⟩; exact (action_and_inverse_preserve_algebraic_relations t h a m).1)
  obtain ⟨L, SL, g, growth_coordinate_locus, symmetric_shear_conjugation, gi, adjoin_image_eq_top_of_base_change⟩ := r.exists_finite_valuation_neighborhood
  have lv := fun a => (t.lv M L a).1
  have fs : ∀ τ : ℂ ≃+* ℂ, W.absolute_value_profile_condition (S.map Ψ.toRingHom) τ → W.absolute_value_profile_condition S ((σ.trans τ).trans σ.symm) := fun τ f c m =>
    σ.symm_apply_eq.2 (f (sq_le_sum_norm_pow_sq σ c) ⟨_, m, t.cs c _ rfl⟩)
  have iterated_bound_of_le : S.map Ψ.toRingHom ≤ W.Ari_100 M := by rintro _ ⟨a, m, rfl⟩; exact (lv a).2 (SL m)
  refine ⟨le, ?_, fun b m => ?_, ⟨L, iterated_bound_of_le, Ψ g, (lv g).2 growth_coordinate_locus, (map_ne_zero Ψ).2 symmetric_shear_conjugation, ?_, ?_⟩, fun τ => ⟨fun f => ?_, fun f => ?_⟩⟩
  · rw [show inclusion le = (e721402 S Ψ.toRingHom).toRingHom.comp (inclusion r.le) from RingHom.ext fun a => Subtype.ext (fx a a.2).symm]
    exact etale_comp_3 r.exists_unique_adic_variable_lift (.of_bijective (e721402 S _).bijective)
  · rw [cs, ← Subring.map_sup]
    exact ⟨Ψ.symm b, r.full ⟨(lv _).1 ((Ψ.apply_symm_apply b).symm ▸ m.1), completion_limit_of_lie_relations Ψ.symm.toRingHom (fun a n => (action_and_inverse_preserve_algebraic_relations t h a n).2)
      (fun i l => Ψ.symm_apply_eq.2 (t.fx i l).symm) m.2⟩, Ψ.apply_symm_apply b⟩
  · rw [cs, ← Subring.map_sup, ← map_inv₀]
    exact map_mem_closure_1 Ψ.toRingHom (fun a m => le_valuation_closure ⟨a, m, rfl⟩) gi
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, e⟩ := adjoin_image_eq_top_of_base_change a m
    exact ⟨n, by simpa using completion_limit_of_lie_relations Ψ.toRingHom (fun a n => (action_and_inverse_preserve_algebraic_relations t h a n).1) t.fx e⟩
  · obtain ⟨x, x', w, shifted_commutator_sandwich_eq_zero, c1⟩ := (r.germ_rigidity_of_local_constancy _).1 (fs τ f)
    obtain ⟨x₁, u₁, mul_106, c2⟩ := exists_compatible_conjugate_point k L.1 L.2 (C.wf _ _ _ _ shifted_commutator_sandwich_eq_zero).1
    obtain ⟨x₂, finite_index_system_data, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_compatible_conjugate_point k L.1 L.2 (C.wf _ _ _ _ shifted_commutator_sandwich_eq_zero).2.1
    obtain ⟨u', scaled_product_le_scaled_sq, -, integer_ring_criterion_of_saturation⟩ := exists_inverse_conjugate_lattice mul_106 L.1
    have := C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ scaled_product_le_scaled_sq shifted_commutator_sandwich_eq_zero) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    rw [show (σ.symm.trans ((σ.trans τ).trans σ.symm)).trans σ = τ from RingEquiv.ext fun x => by simp] at this
    exact ⟨_, _, _, this, conjugate_period_lattice_trans (congruent_mul_left (conjugate_period_lattice_trans curve_point_vanishing_of_fiber_hypotheses (is_symm_congr c2)) (congruent_mul_left c1 conjugate_period_lattice_refl)) (by rwa [one_mul])⟩
  · rintro _ ⟨a, m, rfl⟩
    have exists_alg_equiv_of_fixed_values := (r.germ_rigidity_of_local_constancy _).2 (f.imp (fs τ) fun e => direct_sum_trans (direct_sum_trans h e) (direct_sum_symm h)) a m
    refine level_monodromy_comparison A (bounded_parameter_of_valuation_or_decomposition A P le f) L ((lv a).2 (SL m)) (action_fixed_of_level_compatibility.2 fun Θ z z' w shifted_commutator_sandwich_eq_zero c1 t1 => ?_)
    obtain ⟨b, e⟩ := (Ψ.trans Θ).surjective (Ψ a)
    have bL : Ψ b ∈ W.Ari_100 M := (t1.lv M L _).1.1 (e.symm ▸ (lv a).2 (SL m) : (Ψ.trans Θ) b ∈ _)
    refine (congrArg (Ψ.trans Θ) (A.ext' ∅ fun x z z' _ e1 e2 => ?_)).trans e
    obtain ⟨x₁, u₁, mul_106, c2⟩ := exists_compatible_conjugate_point k L.1 L.2 e1.1
    obtain ⟨x₂, w₁, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_compatible_conjugate_point shifted_commutator_sandwich_eq_zero L.1 L.2 (C.wf _ _ _ _ mul_106).2.1
    obtain ⟨u', scaled_product_le_scaled_sq, integer_ring_criterion_of_saturation, -⟩ := exists_inverse_conjugate_lattice k L.1
    obtain ⟨x₃, finite_index_system_data, connected_invariant_open_comparison, curve_point_bound_of_auxiliary_bounds⟩ := exists_compatible_conjugate_point scaled_product_le_scaled_sq L.1 L.2 (C.wf _ _ _ _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection).2.1
    obtain ⟨u₃, card_orthogonal_set_le, valuation_extension_of_approximation, -⟩ := exists_inverse_conjugate_lattice connected_invariant_open_comparison L.1
    have f1 := (t1.lv M L _).2 bL _ _ _ _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection curve_point_vanishing_of_fiber_hypotheses ((t.lv M L b).2 ((lv b).1 bL) _ _ _ _ mul_106 c2 e2)
    have f2 := (t.lv M L a).2 (SL m) _ _ _ _ card_orthogonal_set_le (congruent_of_common_inverse valuation_extension_of_approximation (conjugate_period_lattice_trans (congruent_mul_left curve_point_bound_of_auxiliary_bounds conjugate_period_lattice_refl) integer_ring_criterion_of_saturation)) (exists_alg_equiv_of_fixed_values _ _ _ _
      (C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection) connected_invariant_open_comparison) (conjugate_period_lattice_trans (congruent_mul_left curve_point_bound_of_auxiliary_bounds (congruent_mul_left (conjugate_period_lattice_trans curve_point_vanishing_of_fiber_hypotheses c1) c2)) (by rwa [one_mul])) e1)
    rw [← e] at f2
    simpa using f2.lift_unique_of_jacobian f1
theorem etale_chart_extension_action (r : W.EtaleChartExtension v.V M j S) {γ : matrix_transformation_group D.n} (m : γ ∈ D.norm_kronecker_eq_mul 3) : W.EtaleChartExtension v.V M j (W.pS (pairing_condition_of_abs_det_le γ.1) S) :=
  let ⟨_, _, _, k, t⟩ := exists_compatible_level_action A m; etale_chart_extension_map A P r (fun _ _ => Iff.rfl) k t
theorem etale_chart_extension_sup (r : W.EtaleChartExtension v.V M j S) (j') : W.EtaleChartExtension v.V M j (S ⊔ W.S j') := A.sup_eq_localization r.le j' ▸ etale_chart_extension_localization A P r _ (A.det_pair_ne_zero orbit_approximation_even_scale (A.ne_zero_of_order_eq_one j))
theorem etale_chart_extension_change_level (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (glue : cocharacter_analytic_continuation) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (k : WeightedPullbackData D D d α) (h : BoundedProjectionData W j j' α S) (r : W.EtaleChartExtension v.V M j S)
    (e : M' * d ^ 2 ∣ M) (r' : W.EtaleChartExtension v.V M' j' S') : W.EtaleChartExtension v.V M j (S ⊔ W.pS α S') := by
  obtain ⟨le, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := etale_integrally_closed_extension (α := α) A etale_reduction_of_etale_coordinates r'
  obtain ⟨L, SL, g, growth_coordinate_locus, symmetric_shear_conjugation, gi, adjoin_image_eq_top_of_base_change⟩ := r'.exists_finite_valuation_neighborhood
  have lv : ∀ {a}, a ∈ W.Ari_100 M' → W.π α a ∈ W.Ari_100 M := fun m => arithmetic_family_mono_dvd e (A.action_mem_scaled_family k m)
  have is_integrally_closed_mv_polynomial_fin : ∀ {T U : Subring W.F} {a}, W.pS α T ≤ U → a ∈ W.action_mem_iff (T ⊔ algebraic_relation_of_cofinite_specializations W.F v.V.toSubring) → W.π α a ∈ W.action_mem_iff (U ⊔ algebraic_relation_of_cofinite_specializations W.F v.V.toSubring) :=
    fun {T U _} q => map_mem_closure_1 (W.π α : W.F →+* W.F) (sup_le (α := Subring W.F) (c := (W.action_mem_iff _).comap _)
      (fun a m => le_valuation_closure (le_sup_left (a := U) (q ⟨a, m, rfl⟩)))
      (weighted_sum_bound_1 fun c m => Subring.mem_comap.2 (le_valuation_closure (le_sup_right (a := U) (((W.π α).commutes c).symm ▸ derivation_variable_mem_supported m : W.π α _ ∈ _)))))
  have exists_congruent_lift_of_small_coordinates : ∀ a ∈ S', ∃ n, W.π α g ^ (n + 1) * W.π α a ∈ W.action_mem_iff (S ⊔ algebraic_relation_of_cofinite_specializations W.F v.V.toSubring) := fun a m =>
    (adjoin_image_eq_top_of_base_change a m).imp fun n f => by rw [← map_pow, ← map_mul]; exact is_integrally_closed_mv_polynomial_fin h.1 (valuation_space_mono A.algebraic_relation_of_specializations f)
  have g1 := (map_ne_zero (W.π α)).2 symmetric_shear_conjugation
  refine etale_chart_extension_intermediate A P r le_sup_left (glue _ _ _ _ h.1 le n1 power_growth_estimate_of_le_pow (etale_inclusion_of_chart_extension A etale_reduction_of_etale_coordinates aev_100 k h r) polynomial_bound_by_sixth_power).1 (generation_bounds_of_intermediate_field r.exists_finite_valuation_neighborhood le_sup_left
    (sup_le r.exists_finite_valuation_neighborhood.2.1 (by rintro _ ⟨a, m, rfl⟩; exact lv (SL m))) (lv growth_coordinate_locus) g1 ?_ (map_inv₀ (W.π α) g ▸ is_integrally_closed_mv_polynomial_fin le_sup_right gi)
    fun U q i => sup_le ((le_sup_left.trans le_valuation_closure).trans q) ?_) fun σ f q => sup_le q ?_
  · obtain ⟨n, f⟩ := exists_congruent_lift_of_small_coordinates 1 (one_mem _)
    rw [map_one, mul_one] at f
    exact mem_iff_is_integral_1.2 (.of_pow n.succ_pos (mem_iff_is_integral_1.1 f))
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, f⟩ := exists_congruent_lift_of_small_coordinates a m
    have := mul_mem (pow_mem i (n + 1)) (q f)
    rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ g1)] at this
  · rintro _ ⟨a, m, rfl⟩
    refine bounded_product_ring_of_embedding A r.exists_finite_valuation_neighborhood.1 (lv (SL m)) fun y y' u z shifted_commutator_sandwich_eq_zero c ev => ?_
    obtain ⟨u', mul_106, -, c'⟩ := exists_compatible_filtration eventually_analytic_orbit_relation k shifted_commutator_sandwich_eq_zero e L r.exists_finite_valuation_neighborhood.1.1 c
    exact (A.pull d α k y' (C.wf _ _ _ _ shifted_commutator_sandwich_eq_zero).2.1 a _).2 ((r'.germ_rigidity_of_local_constancy σ).2 (f.imp_left fun f c n => f c (le_sup_right (a := S)
      ⟨_, n, (W.π α).commutes c⟩)) a m _ _ _ _ mul_106 c' ((A.pull d α k y ev.1 a z).1 ev))
theorem exists_bounded_projection_data [Fact p.Prime] (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (reg : independent_multiples_small_span_bound) (commute_conj_iff : finite_place_condition_6) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) (k : WeightedPullbackData D D d α) (c : M.Coprime p) (e : 3 * d ^ 2 ∣ M) :
    ∃ S, W.EtaleChartExtension v.V M j S ∧ BoundedProjectionData W j j' α S ∧ S ≤ W.action_mem_iff (W.S j ⊔ W.pS α (W.S j') ⊔ algebraic_relation_of_cofinite_specializations W.F v.V.toSubring) := by
  classical
  have L : ThresholdIndexedPath M := ⟨Nat.pos_of_ne_zero fun z => P.pr.1.one_lt.ne' (by simpa [z] using c), (dvd_mul_right _ _).trans e⟩
  have hi := P.iso d (c.coprime_dvd_left (((dvd_pow_self d two_ne_zero).mul_left 3).trans e))
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -, definable_exists_finite_coefficient_data⟩ := ((reg D C s K W l H N A j j').2.2 d α k).2 _ hi
  have w : ∀ σ, DirectSumDecomposition v.V σ → (∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ BoundedProductRing W M σ) ∧ ∀ a b, W.c j j' α a b ∈ BoundedProductRing W M σ := fun σ h =>
    ⟨fun l => action_fixed_of_level_compatibility.2 fun Ψ y y' u shifted_commutator_sandwich_eq_zero c1 t => let ⟨_, mul_106, c2, _⟩ := exists_compatible_filtration eventually_analytic_orbit_relation k shifted_commutator_sandwich_eq_zero e exists_ne_zero_and_nat_for_all_valuations L.1 c1; t.hk d α α _ _ _ k k mul_106 c2 _ l,
    fun a b => bounded_product_ring_of_embedding A L (arithmetic_family_mono_dvd e (bracket_quadratic_form_le a b).2.1) fun y y' u z shifted_commutator_sandwich_eq_zero c1 => let ⟨_, mul_106, c2, _⟩ := exists_compatible_filtration eventually_analytic_orbit_relation k shifted_commutator_sandwich_eq_zero e exists_ne_zero_and_nat_for_all_valuations L.1 c1
      (commute_conj_iff D C s K W l H N A j j' σ d α α y y' u _ (bounded_parameters_of_good_reduction A P h) k shifted_commutator_sandwich_eq_zero mul_106 c2).2.1 a b z⟩
  have un := (isUnit_iff_isUnit_det _).1 (A.hk j j' d α k).1.lie.1
  let x : Bool × Fin s.N × Fin s.N → W.F := fun t => (bif t.1 then (W.c j j' α)⁻¹ else W.c j j' α) t.2.1 t.2.2
  have real_coordinates : ∀ σ, DirectSumDecomposition v.V σ → ∀ t, x t ∈ BoundedProductRing W M σ := by
    rintro σ h ⟨_ | _, a, b⟩
    · exact (w σ h).2 a b
    refine action_fixed_of_level_compatibility.2 fun Ψ y y' u shifted_commutator_sandwich_eq_zero c1 t => ?_
    have f : Ψ.toRingHom.mapMatrix (W.c j j' α) = W.c j j' α := Matrix.ext fun a b => action_fixed_of_level_compatibility.1 ((w σ h).2 a b) Ψ y y' u shifted_commutator_sandwich_eq_zero c1 t
    have := congrArg Ψ.toRingHom.mapMatrix (nonsing_inv_mul _ un)
    rw [map_mul, map_one, f] at this
    exact (congrFun (congrFun (inv_eq_left_inv this) a) b).symm
  choose n hn using fun t => definable_exists_finite_coefficient_data (x t) (by rcases t with ⟨_ | _, a, b⟩; exacts [(bracket_quadratic_form_le a b).2, (bracket_quadratic_form_le a b).1])
  have local_basis_condition : W.S j ⊔ W.B v.V.toSubring M (W.i j) ≤ W.Ari_100 M := sup_le (A.le_arithmetic_family_of_three_dvd L.2) inf_le_left
  have local_congruence_of_intertwining : W.S j ⊔ W.B v.V.toSubring (3 * d ^ 2) (W.i j) ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) :=
    sup_le_sup_left (inf_le_inf_right _ (arithmetic_family_mono_dvd e)) _
  obtain ⟨S, r, le, E⟩ := norm_kronecker_eq_mul D C s K W l H N A p v P M j (Finset.univ.image (Sum.elim (fun l => W.ζ α l / W.ζ 1 (W.i j))
    fun t => W.h (W.i j) j' α ^ (n t + 1) * x t)) L c (by
      simp only [Finset.mem_image]
      rintro _ ⟨l | t, -, rfl⟩
      · have := local_congruence_of_intertwining (le_sup_right (a := W.S j) ⟨A.zeta_ratio_mem_arithmetic_family k _ l, hi.2 α k _ l⟩)
        exact ⟨this, fun σ h => level_monodromy_comparison A (bounded_parameters_of_good_reduction A P h) L (local_basis_condition this) ((w σ h).1 l)⟩
      · exact ⟨local_congruence_of_intertwining (hn t), fun σ h => level_monodromy_comparison A (bounded_parameters_of_good_reduction A P h) L (local_basis_condition (local_congruence_of_intertwining (hn t))) (mul_mem (pow_mem (eval_mem_of_sup_inf_closed (fun a => action_fixed_of_level_compatibility.2
          fun _ _ _ _ _ _ t => admissible_action_fixes_integers A (bounded_parameters_of_good_reduction A P h) t a) (w σ h).1 _) _) (real_coordinates σ h t))⟩)
  have E' := fun t => E _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have m : W.h (W.i j) j' α ∈ S := eval_mem_of_sup_inf_closed (fun a => r.le (A.residue_mem_subring a)) (fun l => E' (.inl l)) _
  exact ⟨_, etale_chart_extension_localization A P r m definable_formula_exists_arrays, ⟨A.pullback_subring_le k (A.ne_zero_of_order_eq_one j) (fun a => le_extension_of_mem m (r.le (A.residue_mem_subring a))) (le_extension_of_mem m (r.le (A.generated_subring_le_iff.1 le_rfl).2.1))
    (fun l => le_extension_of_mem m (E' (.inl l))) (inv_mem_localization m), fun a b => ⟨⟨_, E' (.inr (true, a, b))⟩, _, E' (.inr (false, a, b))⟩⟩,
    localize_at_element_le m definable_formula_exists_arrays (le.trans (sup_le ((le_sup_left.trans le_sup_left).trans le_valuation_closure)
      (inf_le_right.trans (valuation_space_mono (A.algebraic_relation_of_specializations.trans (sup_le_sup_right le_sup_left _)))))) eva_104.2⟩
omit A P in
theorem ring_condition_of_valuation (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (glue : cocharacter_analytic_continuation) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (reg : independent_multiples_small_span_bound) (commute_conj_iff : finite_place_condition_6) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) : number_field_local_estimate :=
  fun _ _ _ _ _ _ _ _ A _ _ _ P _ => ⟨exists_etale_chart_extension A P, fun _ _ r => ⟨etale_chart_extension_sup A P r, fun _ => etale_chart_extension_action A P r, fun _ _ _ _ _ => etale_chart_extension_map A P r⟩,
    fun _ _ _ _ k c => ⟨exists_bounded_projection_data A P eventually_analytic_orbit_relation reg commute_conj_iff norm_kronecker_eq_mul k c, fun _ h r => ⟨etale_inclusion_of_chart_extension A etale_reduction_of_etale_coordinates aev_100 k h r, fun _ _ => etale_chart_extension_change_level A P etale_reduction_of_etale_coordinates aev_100 glue eventually_analytic_orbit_relation k h r⟩⟩⟩
end finite_scale_index.extended_lie_algebra.box_residue
