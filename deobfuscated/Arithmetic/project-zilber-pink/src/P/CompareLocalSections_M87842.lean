import P.IsUnitOfMatrixBaseChange_M05687
import P.IntertwiningOperatorComparison_M23441

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} {G G' G₁ Γ c : transform_compatible n A}
theorem map_iterate_commute (e : ψ.comp τ = τ.comp φ) (N : ℕ) (G : transform_compatible n A) : (G.map (φ ^ N : A →+* A)).map τ = (G.map τ).map (ψ ^ N : B →+* B) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [← map_coordinate_pow, ← map_coordinate_pow, ← ih]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun e _).symm
theorem coordinate_bounds_map (e : ψ.comp τ = τ.comp φ) : (coordinate_bounds_double_dim φ G Γ N).map τ = coordinate_bounds_double_dim ψ (G.map τ) (Γ.map τ) N := by
  rw [coordinate_bounds_double_dim, coordinate_bounds_double_dim, Matrix.map_mul, map_iterate_commute e]
  congr 1
  induction N with
  | zero => exact Matrix.map_one _ (map_zero τ) (map_one τ)
  | succ N ih => rw [twisted_matrix_product_succ, twisted_matrix_product_succ, Matrix.map_mul, map_iterate_commute e, ih]
theorem exists_vector_pair_of_map (a : Pair p H μ Λ φ N G G' Γ) (e : ψ.comp τ = τ.comp φ) : Pair p H μ Λ ψ N (G.map τ) (G'.map τ) (Γ.map τ) :=
  ⟨⟨eventually_comap_eq a.wn.1 τ, eventually_comap_eq a.wn.2 τ⟩, padic_subfield_map a.up τ, map_of_intertwining a.adjoint_commutator_estimate τ e⟩
theorem coordinate_bounds_mul_right_1 (a : com_120 φ G₁ G c) : coordinate_bounds_double_dim φ G₁ (Γ * c) N = coordinate_bounds_double_dim φ G Γ N * c := by
  rw [coordinate_bounds_double_dim, coordinate_bounds_double_dim, Matrix.map_mul, mul_assoc, mul_assoc, twisted_product_intertwines a]
theorem power_series_ring_condition (h : (Ideal.span {(p : A)}).IsMaximal) (p0 : p ≠ 0) : nat_comm_ring_condition p (PowerSeries A) := fun f ⟨g, e⟩ => by
  have := h.isPrime
  have z := congrArg (PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) e
  rw [map_pow, map_mul, ← map_natCast PowerSeries.C, PowerSeries.map_C,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, zero_mul, pow_eq_zero_iff p0] at z
  choose w hw using fun k => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((PowerSeries.coeff_map _ k f).symm.trans ((congrArg _ z).trans (map_zero _))))
  exact ⟨PowerSeries.mk w, PowerSeries.ext fun k => by
    rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hw]⟩
theorem exists_common_ring_extension_1 (cp : modular_matrix_condition_9) (hp : p.Prime) (r : IsRegular (p : A)) (l : Lift p φ) (h : A) (P : comm_ring_condition p B) (s : IsSaturated_1 p τ)
    (e : ψ.comp τ = τ.comp φ) (u : IsUnit (τ h)) (Q : comm_ring_condition p R) (ρ : A →+* R) (v : IsUnit (ρ h)) :
    ∃ (T : Type) (_ : CommRing T) (i : A →+* T) (χ : T →+* T) (β : T →+* B) (β' : T →+* R), comm_ring_condition p T ∧ Lift p χ ∧
      χ.comp i = i.comp φ ∧ IsUnit (i h) ∧ IsSaturated_1 p β ∧ β.comp i = τ ∧ ψ.comp β = β.comp χ ∧ β'.comp i = ρ := by
  obtain ⟨T, _, i, χ, h1, h2, h3, h4, h5, -, abv_100⟩ := cp p A φ h hp r l
  obtain ⟨β, rfl, -⟩ := abv_100 B τ P.2 u
  obtain ⟨β', h7, -⟩ := abv_100 R ρ Q.2 v
  refine ⟨T, _, i, χ, β, β', h1, h2, h3, h4, fun b d => ?_, rfl, (abv_100 B (ψ.comp (β.comp i)) P.2 (u.map ψ)).unique rfl
    (by rw [e, RingHom.comp_assoc, h3]; rfl), h7⟩
  obtain ⟨a, k, d'⟩ := h5 b
  have d1 := map_dvd β d'
  rw [map_natCast, map_sub, map_mul] at d1
  have d2 := map_dvd i (s a ((dvd_sub_right (d.mul_left _)).1 d1))
  rw [map_natCast] at d2
  exact (h4.pow k).dvd_mul_left.1 ((dvd_sub_left d2).1 d')
theorem polynomial_matrix_induction_step (r : IsRegular (p : A)) {φ₁ : BasePointFreeForms 1 A →+* BasePointFreeForms 1 A} {φ₂ : BasePointFreeForms 2 A →+* BasePointFreeForms 2 A} {affine_relation_system_and : Fin 2 → BasePointFreeForms 2 A →+* BasePointFreeForms 1 A}
    {pr : Fin 2 → BasePointFreeForms 1 A →+* BasePointFreeForms 2 A} (h : ∀ i, φ₁.comp (affine_relation_system_and i) = (affine_relation_system_and i).comp φ₂ ∧ constantCoeff.comp (affine_relation_system_and i) = constantCoeff ∧
      (pr i).comp C = C ∧ ∀ j, (affine_relation_system_and i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff)
    {U U' V U₁ h_arg_12611 V₁ : transform_compatible n (BasePointFreeForms 1 A)} (a : PowerSeriesIntegralModel p H μ Λ φ₁ G G' Γ U U' V) (b : PowerSeriesIntegralModel p H μ Λ φ₁ G G' Γ U₁ h_arg_12611 V₁) :
    ∃ S S' T, PowerSeriesIntegralModel p H μ Λ φ₂ G G' Γ S S' T ∧ (S.map (affine_relation_system_and 0) = U ∧ S'.map (affine_relation_system_and 0) = U' ∧ T.map (affine_relation_system_and 0) = V) ∧
      S.map (affine_relation_system_and 1) = U₁ ∧ S'.map (affine_relation_system_and 1) = h_arg_12611 ∧ T.map (affine_relation_system_and 1) = V₁ := by
  obtain ⟨g, α, α', β, β', rfl, a, a1, a2, rfl, a3, rfl⟩ := a
  obtain ⟨g', γ, γ', δ, δ', e, b, evr_100, blm_100, rfl, def_100, rfl⟩ := b
  obtain rfl := bilinear_left_cancel r e
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at a b
  have period_field_value : ∀ i (M : transform_compatible n A), (M.map C).map (pr i) = M.map C := fun i M => congrArg (fun f : A →+* _ => M.map f) (h i).2.2.1
  have ap : ∀ i j (M : transform_compatible n (BasePointFreeForms 1 A)), (M.map (pr j)).map (affine_relation_system_and i) = if i = j then M else (M.map constantCoeff).map C := fun i j M =>
    (congrArg (fun f : BasePointFreeForms 1 A →+* _ => M.map f) ((h i).2.2.2 j)).trans (by split_ifs <;> rfl)
  have complex_structure_intertwine : ∀ i (M : transform_compatible n A), (M.map C).map (affine_relation_system_and i) = M.map C := fun i M => by rw [← period_field_value i M, ap, ite_eq_left rfl]
  have k : ∀ u v : transform_compatible n (BasePointFreeForms 1 A), valuation_transform_condition H Λ u ∧ u.map constantCoeff = 1 → valuation_transform_condition H Λ v ∧ v.map constantCoeff = 1 →
      (valuation_transform_condition H Λ (u.map (pr 0) * v.map (pr 1)) ∧ (u.map (pr 0) * v.map (pr 1)).map constantCoeff = 1) ∧
      (u.map (pr 0) * v.map (pr 1)).map (affine_relation_system_and 0) = u ∧ (u.map (pr 0) * v.map (pr 1)).map (affine_relation_system_and 1) = v := fun u v a b => by
    have e0 : (u.map (pr 0) * v.map (pr 1)).map (affine_relation_system_and 0) = u := by simp [Matrix.map_mul, ap, b.2, -Matrix.map_map]
    exact ⟨⟨siegel_arithmetic_action_mul (map_aeval_matrix a.1 _) (map_aeval_matrix b.1 _), by rw [← (h 0).2.1]; exact (congrArg (·.map constantCoeff) e0).trans a.2⟩, e0,
      by simp [Matrix.map_mul, ap, a.2, -Matrix.map_map]⟩
  have q : ∀ (u u' v v' w : transform_compatible n (BasePointFreeForms 1 A)) (z : transform_compatible n (BasePointFreeForms 2 A)), (∀ i, w.map (pr i) = z) → u' * w = w * u → v' * w = w * v →
      u'.map (pr 0) * v'.map (pr 1) * z = z * (u.map (pr 0) * v.map (pr 1)) := fun u u' v v' w z e s t => by
    rw [mul_assoc, ← e 1, ← Matrix.map_mul, t, Matrix.map_mul, e, ← mul_assoc, ← e 0, ← Matrix.map_mul, s, Matrix.map_mul, mul_assoc]
  obtain ⟨c1, d1, f1⟩ := k _ _ a.1 b.1
  obtain ⟨c2, d2, f2⟩ := k _ _ a.2.1 b.2.1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, d3, map_ring_bifiltration_exp_mul_exp⟩ := k _ _ a.2.2.1 b.2.2.1
  obtain ⟨integer_ring_criterion_of_saturation, analytic_complexity_bound, lie_bracket_matrix_intertwine⟩ := k _ _ a.2.2.2 b.2.2.2
  have e1 := q _ _ _ _ _ _ (period_field_value · Γ) a1 evr_100
  have e2 := q _ _ _ _ _ (Γ.map C * bounded_bilinear_relation_complexity p H μ _) (fun i => by rw [Matrix.map_mul, period_field_value, map_canonical_polynomial]) a2 blm_100
  generalize α.map (pr 0) * γ.map (pr 1) = x at *
  generalize α'.map (pr 0) * γ'.map (pr 1) = x' at *
  generalize β.map (pr 0) * δ.map (pr 1) = y at *
  generalize β'.map (pr 0) * δ'.map (pr 1) = y' at *
  have t : ∀ i, (y.map φ₂).map (affine_relation_system_and i) = (y.map (affine_relation_system_and i)).map φ₁ := fun i => (congrArg (fun f : BasePointFreeForms 2 A →+* _ => y.map f) (h i).1).symm
  refine ⟨_, G'.map C * x' * y'⁻¹, _, ⟨g, x, x', y, y', rfl, by simp [c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation], e1, e2, rfl,
    nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries integer_ring_criterion_of_saturation.1), rfl⟩, ?_⟩
  simp only [Matrix.map_mul, map_canonical_polynomial, map_weighted_eval_sum_iff (analytic_at_det_of_entries integer_ring_criterion_of_saturation.1), map_weighted_eval_sum_iff (analytic_at_det_of_entries (map_aeval_matrix curve_point_vanishing_of_fiber_hypotheses.1 φ₂)), t, complex_structure_intertwine, d1, d2, d3, analytic_complexity_bound, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, true_and,
    and_true]
  exact ⟨by rw [← a3, mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries a.2.2.2.1)], by rw [← def_100, mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries b.2.2.2.1)]⟩
end

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L N : ℕ} {κ : transform_compatible D.n (EventuallyRingHom p)} {A B : Type} [CommRing A] [CommRing B]
theorem valuation_preserving_realization_map {a a' : integral_matrix_polynomial_bound.AnalyticLocalSection e.w 𝒞 e.s L} {j : e.W →+* A} {x x' Γ} (h : ValuationPreservingRealization a a' N κ j x x' Γ) (τ : A →+* B) :
    ValuationPreservingRealization a a' N κ (τ.comp j) (τ.comp x) (τ.comp x') (Γ.map τ) :=
  let ⟨_, _, t, s⟩ := h
  ⟨_, _, matrix_lift_map t τ (pow_le_restrict_scalars τ), by rw [← Matrix.map_mul]; exact map_bounded_degree_polynomial τ s⟩
variable (e) in
structure AdicMatrixLiftingHypotheses : Prop extends AdicRelationLifting e where
  W : AdicLiftingConditions p e.H e.μ ⊤
  tendsto_of_completion_fixed : modular_matrix_condition_9
  symmetric_transform_components : integral_matrix_algebra_condition (rfl : analytic_derivative_condition_23 = IntegralMatrixHypotheses _) e
  of_lifted_pair : ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : transform_compatible _ B), comm_ring_condition p B → Lift p φ → nat_comm_ring_condition p B → Pair p e.H e.μ ⊤ φ N G G' Γ →
    IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G') → ∃ Z, wit_100 e.H e.μ ⊤ Z ∧ RingBifiltration e.H e.μ (ex e.H ((p : B) • Z) * coordinate_bounds_double_dim φ G Γ N)
  analytic_at_orbit_coordinates : ∀ (φ : e.W →+* e.W) N G G' γ, Pair p e.H e.μ ⊤ φ N G G' γ → ∀ m (ψ : BasePointFreeForms m e.W →+* BasePointFreeForms m e.W) G₁ group_eq Γ, is_frobenius_lift p φ ψ →
    PowerSeriesIntegralModel p e.H e.μ ⊤ ψ G G' γ G₁ group_eq Γ → Pair p e.H e.μ ⊤ ψ N G₁ group_eq Γ
theorem integral_matrix_hypotheses_transfer (k : IntegralMatrixHypotheses AdicRelationLifting) (W : integral_matrix_adic_lifting) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (cp : modular_matrix_condition_9) : IntegralMatrixHypotheses AdicMatrixLiftingHypotheses := (k.eve_100 (W.eve_100 (IntegralMatrixHypotheses.eve_100 (symmetric_transform_components W zero_free_polydisc_iff_ring_bifiltration) ((integral_matrix_of_top_bound valuation_pow_degree_le_of_total_degree_le).eve_100 (integral_matrix_of_top_bound (exists_primitive_element_over_basis zero_free_polydisc_iff_ring_bifiltration)))))).mono
  fun _ ⟨κ, W, t, ⟨_, o⟩, _, u⟩ => ⟨κ, W, cp, t, o, fun φ N G G' γ a m ψ _ _ _ w b => ((u _ φ N G G' γ κ.ad_mul_vec_decomposition a).2.2 m ψ _ _ _ w b).1⟩
namespace AdicMatrixLiftingHypotheses
variable (J : AdicMatrixLiftingHypotheses e)
include J
theorem compatible_lie_congruences_unique {b h G G'} (w : e.CompatibleLieCongruences ⊤ b h G) (w' : e.CompatibleLieCongruences ⊤ b h G') : G = G' := Matrix.map_injective e.W.subtype_injective
  (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := G.map e.W.subtype * (p : e.K)⁻¹ • h⁻¹) (by
    rw [← mul_assoc, w.2.2, smul_mul_smul_comm, (J.preserves_sum_symplectic_forms w.1).1, mul_inv_cancel₀ (Nat.cast_ne_zero.2 J.W.hp.1.ne_zero),
      one_smul]))).mul_left_cancel (w.2.2.trans w'.2.2.symm))
theorem compare_local_sections (ok : LaurentSeriesSpecialization e) (c : L.Coprime p) {a a' : integral_matrix_polynomial_bound.AnalyticLocalSection e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _)
    (m : κ ∈ exists_subgroup_matrix_decomposition D p 3) {j : e.W →+* A} {φ : A →+* A} (t : bounded_correction_condition e j φ) {i : e.W →+* B} {ψ : B →+* B} {β : B →+* PowerSeries A}
    {φ' : PowerSeries A →+* PowerSeries A} (P : comm_ring_condition p B) (l : Lift p ψ) (s : IsSaturated_1 p β) (bi : β.comp i = PowerSeries.C.comp j)
    (f1 : φ' .X = .X ^ p) (f2 : ∀ c, φ' (.C c) = .C (φ c)) (map_ring_bifiltration_exp_mul_exp : φ'.comp β = β.comp ψ) {G G' Γ x k x' k'}
    (pr : Pair p e.H e.μ ⊤ ψ N G G' Γ) (u : IsUnit (exists_open_root_multiplicity_bound e.H e.μ G)) (u' : IsUnit (exists_open_root_multiplicity_bound e.H e.μ G')) (F : matrix_endomorphism_condition a ψ G x k)
    (F' : matrix_endomorphism_condition a' ψ (G'.map (ψ ^ N : B →+* B)) x' k') (h : ValuationPreservingRealization a a' N κ j ((PowerSeries.constantCoeff.comp β).comp x)
      ((PowerSeries.constantCoeff.comp β).comp x') ((k'⁻¹ * coordinate_bounds_double_dim ψ G Γ N * k).map (PowerSeries.constantCoeff.comp β))) :
    ValuationPreservingRealization a a' N κ i x x' (k'⁻¹ * coordinate_bounds_double_dim ψ G Γ N * k) := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, G₁, b, c₁⟩ := filtered_condition_iff.1 F
  obtain ⟨k1', ad_inclusion_eq, group_eq, b', c₁'⟩ := filtered_condition_iff.1 F'
  have E := J.g_of_lefschetz_and_symmetric_operators P
  have q := E.pair_double pr
  obtain ⟨Z, z, f⟩ := J.of_lifted_pair B ψ N G G' Γ P l (fun v d => s v (power_series_ring_condition t.2.2.2 J.W.hp.1.ne_zero _ (by simpa using map_dvd β d))) pr u u'
  obtain ⟨Y, y, g⟩ := E.left (Γ := k'⁻¹ * coordinate_bounds_double_dim ψ G Γ N * k) P.1 (exists_section_derivative_matrix P) k1' ad_inclusion_eq z (by
    rw [mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries k1'), ← mul_assoc]; exact exists_leibniz_correction f mul_106)
  exact J.symmetric_transform_components ok L c a ha A j φ t N a' ha' κ m B i ψ β φ' x x' G₁ group_eq _ Y P l s bi f1 f2 map_ring_bifiltration_exp_mul_exp b b'
    (is_unit_of_root_bound E.w P c₁ (J.differential_bound_of_compatible ha P l b) (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero) mul_106 u) ⟨⟨J.differential_bound_of_compatible ha P l b, J.differential_bound_of_compatible ha' P l b'⟩, padic_subfield_mul_transform (eval_fixed_of_mem k1') q.up shifted_commutator_sandwich_eq_zero,
      coeff_mul_sub_extremes_mem c₁ (coeff_mul_sub_extremes_mem q.adjoint_commutator_estimate (continuous_at_period_matrix c₁' (analytic_at_det_of_entries k1')))⟩ y g h
theorem affine_relation_comparison {a : integral_matrix_polynomial_bound.AnalyticLocalSection e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 _) (r : BoundedProductRing e.toLoc) {φ₂ : BasePointFreeForms 2 e.W →+* BasePointFreeForms 2 e.W} (w : is_frobenius_lift p e.valuation_ring_endomorphism φ₂)
    {affine_relation_system_and : BasePointFreeForms 2 e.W →+* BasePointFreeForms 1 e.W} (h1 : r.φ₁.comp affine_relation_system_and = affine_relation_system_and.comp φ₂) (h2 : constantCoeff.comp affine_relation_system_and = constantCoeff) {G f k}
    (wn : differential_family_bound p e.H e.μ ⊤ G) (F : matrix_endomorphism_condition a r.φ₁ (G.map affine_relation_system_and) f k) : ∃ f₂ k₂, matrix_endomorphism_condition a φ₂ G f₂ k₂ ∧ affine_relation_system_and.comp f₂ = f ∧ k₂.map affine_relation_system_and = k := by
  obtain ⟨φ₀, l₀, F⟩ := F
  have o := MonotoneOrbitBounds.affine_relations_of_lift e ha l₀
  have fixed_subfield := invariant_family_map F constantCoeff (constant_coeff_commutes_with_lift r)
  obtain ⟨⟨f₂, k₂⟩, ⟨F₂, e1, e2⟩, -⟩ := J.W.invariant_siegel_family_of_exp_action o J.prime_ideal_criterion w wn (by rw [← h2]; exact fixed_subfield)
  rw [← h2] at e1 e2
  exact ⟨f₂, k₂, ⟨φ₀, l₀, F₂⟩, Prod.ext_iff.1 ((J.W.invariant_siegel_family_of_exp_action o J.prime_ideal_criterion r.exists_uniform_valuation_bound_of_is_algebraic.1 (eventually_comap_eq wn affine_relation_system_and) fixed_subfield).unique (y₁ := (affine_relation_system_and.comp f₂, k₂.map affine_relation_system_and))
    (y₂ := (f, k)) ⟨invariant_family_map F₂ affine_relation_system_and h1, e1, e2⟩ ⟨F, rfl, rfl⟩)⟩
end AdicMatrixLiftingHypotheses

set_option maxHeartbeats 1000000 in
theorem prime_condition_of_matrix_lifting (J : IntegralMatrixHypotheses AdicMatrixLiftingHypotheses) (two : filtration_integrability_condition_1) : rational_box_approximation_transfer := (J.eve_100 (residue_weighted_subobject two)).mono fun {_ _ p _} e ⟨J, _, two⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, k₁⟩ ⟨_, _, _, U, U', V, k₂⟩ P Q rfl rfl rfl ⟨s1, s2, s⟩
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id k₁
  obtain ⟨U₀, h_arg_12012, δ, v, v', t', -, h_loc_9566, o, o'⟩ := id k₂
  obtain rfl := J.compatible_lie_congruences_unique w v
  obtain rfl := J.compatible_lie_congruences_unique w' v'
  obtain rfl : γ = δ := Matrix.map_injective e.W.subtype_injective
    (((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (J.preserves_sum_symplectic_forms w'.1).1)).mul_left_cancel (t.trans t'.symm))
  obtain ⟨φ₂, affine_relation_system_and, pj, β, w₂, st, exi_122, bounded_constant, h_le_2240, hx⟩ := two r
  obtain ⟨S, S', T, a₂, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := polynomial_matrix_induction_step J.ad_mul_vec_decomposition.1 hx ar h_loc_9566
  have p₂ := J.analytic_at_orbit_coordinates _ N _ _ _ pr 2 φ₂ _ _ _ w₂ a₂
  obtain ⟨-, l₂, P₂, -⟩ := J.prime_ideal_criterion p 2 _ _ J.W.hp.1 J.ad_mul_vec_decomposition J.has_lift
  obtain ⟨h_ne_99, φ', -, f1, f2⟩ := (J.prime_ideal_criterion p 0 _ _ J.W.hp.1 r.matrix_bound_of_embedding_weights.1 r.matrix_bound_of_embedding_weights.2.1).2.2.2.2.2.2.2
  rw [base_change_compatibility_map] at n n' o o'
  obtain ⟨B, _, i, ψ, β₁, β₂, PB, h_le_5680, h_arg_8844, u, s₁, rfl, map_ring_bifiltration_exp_mul_exp, i₂⟩ := exists_common_ring_extension_1 J.tendsto_of_completion_fixed J.W.hp.1 P₂.1 (l₂ _ w₂) (exists_open_root_multiplicity_bound e.H e.μ S * exists_open_root_multiplicity_bound e.H e.μ S')
    h_ne_99 st (h_le_2240 φ' f1 f2) (PowerSeries.isUnit_iff_constantCoeff.2 ((DFunLike.congr_fun exi_122 _).symm ▸ (by
      rw [map_mul]; exact (is_unit_of_not_dvd_1 n).mul (is_unit_of_not_dvd_1 n')) : IsUnit (PowerSeries.constantCoeff.comp β _))) r.matrix_bound_of_embedding_weights.1 (r.ι.comp (affine_relation_system_and 1))
    (by rw [map_mul]; exact (is_unit_of_not_dvd_1 o).mul (is_unit_of_not_dvd_1 o'))
  rw [map_mul, IsUnit.mul_iff, ← base_change_compatibility_map, ← base_change_compatibility_map] at u
  refine ⟨s1, s2, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, transcendence_basis_specialization_step⟩ := s M c
  obtain ⟨f, k, F₂, rfl, rfl⟩ := J.affine_relation_comparison ha r w₂ (hx 0).1 (hx 0).2.1 p₂.wn.1 F
  obtain ⟨f', k', F₃, rfl, rfl⟩ := J.affine_relation_comparison ha' r w₂ (hx 0).1 (hx 0).2.1 (eventually_comap_eq p₂.wn.2 (φ₂ ^ N)) ((map_iterate_commute (hx 0).1 N S').symm ▸ F')
  have cc : constantCoeff.comp (affine_relation_system_and 1) = constantCoeff.comp (affine_relation_system_and 0) := (hx 1).2.1.trans (hx 0).2.1.symm
  have g : ∀ (R : Type) [CommRing R] (τ : BasePointFreeForms 2 e.W →+* R) χ, RingHom.comp χ τ = τ.comp φ₂ → (k'.map τ)⁻¹ * coordinate_bounds_double_dim χ (S.map τ) (T.map τ) N *
      k.map τ = (k'⁻¹ * coordinate_bounds_double_dim φ₂ S T N * k).map τ := fun R _ τ χ q => by
    rw [Matrix.map_mul, Matrix.map_mul, coordinate_bounds_map q, map_weighted_eval_sum_iff (analytic_at_det_of_entries (filtered_condition_iff.1 F₃).1)]
  have h_le_5680 := valuation_preserving_realization_map (J.compare_local_sections ok (c.pow_left 2) ha ha' (K.mul_mem_matrix_set m' (K.inv_mem_matrix_set J.binary_cubic_covariant_holds m)) (matrix_bound_of_embedding_weights r) (i := i.comp C) PB h_le_5680 s₁ (RingHom.ext bounded_constant)
    f1 f2 map_ring_bifiltration_exp_mul_exp (exists_vector_pair_of_map p₂ h_arg_8844) u.1 u.2 (matrix_endomorphism_map F₂ i h_arg_8844) (map_iterate_commute h_arg_8844 N S' ▸ matrix_endomorphism_map F₃ i h_arg_8844) (by
      rw [g _ i ψ h_arg_8844]
      have : ValuationPreservingRealization a a' N _ _ ((r.ι.comp (affine_relation_system_and 0)).comp f) ((r.ι.comp (affine_relation_system_and 0)).comp f') (Matrix.map _ (r.ι.comp (affine_relation_system_and 0))) :=
        (congrArg (power_series_matrix_condition a a' r N _ _ _) (g _ _ _ (hx 0).1)).mp transcendence_basis_specialization_step
      rw [← exi_122] at this
      exact this)) β₂
  rw [g _ i ψ h_arg_8844] at h_le_5680
  replace h_le_5680 : ValuationPreservingRealization a a' N _ ((β₂.comp i).comp C) ((β₂.comp i).comp f) ((β₂.comp i).comp f') (Matrix.map _ (β₂.comp i)) := h_le_5680
  rw [i₂, RingHom.comp_assoc C, ← (hx 1).2.2.1, ← RingHom.comp_assoc C, (hx 1).2.2.2, ite_eq_left rfl] at h_le_5680
  exact ⟨P', Q', a, a', _, _, e1, e2, ha, ha', m, m', (affine_relation_system_and 1).comp f, k.map (affine_relation_system_and 1), (affine_relation_system_and 1).comp f', k'.map (affine_relation_system_and 1), rfl, rfl,
    ⟨matrix_endomorphism_map F₂ _ (hx 1).1, (congrArg (fun τ : BasePointFreeForms 2 e.W →+* e.W => DifferentialWeierstrassCoordinates a P' (τ.comp f) _ (k.map τ)) cc).mpr O⟩,
    ⟨map_iterate_commute (hx 1).1 N S' ▸ matrix_endomorphism_map F₃ _ (hx 1).1, (congrArg (fun τ : BasePointFreeForms 2 e.W →+* e.W => DifferentialWeierstrassCoordinates a' Q' (τ.comp f') _ (k'.map τ)) cc).mpr O'⟩,
    (congrArg (power_series_matrix_condition a a' r N _ ((affine_relation_system_and 1).comp f) ((affine_relation_system_and 1).comp f')) (g _ _ _ (hx 1).1)).mpr h_le_5680⟩

end finite_scale_index.RankedValueSpace.BoundedLieFiltration
