import P.IsTranscendenceBasisSumElim_M40568
import P.ValuationPowDegreeLeOfTotalDegreeLe_M26734

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration IsLocalRing MvPowerSeries
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over)
section
variable {n l p : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : transform_compatible n A}
theorem variable_dvd_sub_constant_1 (f : BasePointFreeForms 1 A) : X 0 ∣ f - C (constantCoeff f) := X_dvd_iff.2 fun m h => by
  obtain rfl : m = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp
theorem constant_coeff_comp_frobenius {φ₀ : A →+* A} {φ : BasePointFreeForms 1 A →+* BasePointFreeForms 1 A} (p0 : p ≠ 0) (h : is_frobenius_lift p φ₀ φ) : φ₀.comp constantCoeff = constantCoeff.comp φ :=
  RingHom.ext fun f => by
    obtain ⟨g, t⟩ := variable_dvd_sub_constant_1 f
    rw [sub_eq_iff_eq_add.1 t]; simp [h.2.2.1, h.2.2.2, p0]
theorem root_bound_mul (h : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → Y j b = 0) : exists_open_root_multiplicity_bound H μ (X' * Y) = exists_open_root_multiplicity_bound H μ X' * exists_open_root_multiplicity_bound H μ Y := by
  rw [exists_open_root_multiplicity_bound, exists_open_root_multiplicity_bound, exists_open_root_multiplicity_bound, ← det_mul]
  congr 1; ext a b
  rw [submatrix_apply, mul_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ H.wt i ⬝ᵥ μ = 1})) fun j _ => mul_eq_zero_of_right _ (h j b j.2 b.2), add_zero]
  rfl
theorem base_change_compatibility_map (τ : A →+* B) : exists_open_root_multiplicity_bound H μ (G.map τ) = τ (exists_open_root_multiplicity_bound H μ G) := (τ.map_det _).symm
theorem is_unit_of_root_bound {Λ φ} (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (P : comm_ring_condition p A) (c : com_120 φ G₁ G k) (u : differential_family_bound p H μ Λ G₁) (a : IsUnit k.det)
    (f : RingBifiltration H μ k) (h : IsUnit (exists_open_root_multiplicity_bound H μ G)) : IsUnit (exists_open_root_multiplicity_bound H μ G₁) := by
  have z : ∀ j b, H.wt j ⬝ᵥ μ ≠ 1 → H.wt b ⬝ᵥ μ = 1 → k j b = 0 := fun j b s t => f j b (by have := abs_le.1 (w j); omega)
  have i : IsUnit (exists_open_root_multiplicity_bound H μ k) := .of_mul_eq_one_right (exists_open_root_multiplicity_bound H μ k⁻¹) (by
    rw [← root_bound_mul z, nonsing_inv_mul _ a, exists_open_root_multiplicity_bound, submatrix_one _ Subtype.val_injective, det_one])
  have := (h.mul i).map (Ideal.Quotient.mk (Ideal.span {(p : A)}))
  rw [← root_bound_mul z, c, ← base_change_compatibility_map, Matrix.map_mul, root_bound_mul, base_change_compatibility_map (G := G₁)] at this
  · exact abs_val_eq_one_of_valuation_eq_one ((Ideal.span_singleton_le_iff_mem _).2 (BoundedLieFiltration.exists_section_derivative_matrix P)) (isUnit_of_mul_isUnit_right this)
  obtain ⟨g, -, rfl⟩ := u
  intro j b s _
  rw [map_apply, bounded_bilinear_relation_complexity, diagonal_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _
    (by have := abs_le.1 (w j); omega)))
end
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p}
variable (e) in
structure AdicRelationLifting : Prop extends PrimeAdicLiftingHypotheses e where
  prime_ideal_criterion : prime_ideal_condition_5
  ideal_bound_of_congruent_lifts : ∀ m (R : Type) [CommRing R] (a : ScaledLaurentMonomialData _ m R), a.AffineRelationSystem p e.H e.μ ⊤ → ∀ (A : Type) [CommRing A] m' φ₀
    (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, is_frobenius_lift p φ₀ φ → IsReduced (A ⧸ Ideal.span {(p : A)}) → ControlledFiberMap p e.H a φ₀ x₀ G₀ →
    differential_family_bound p e.H e.μ ⊤ G → valuation_transform_condition e.H ⊤ k₀ → com_120 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × transform_compatible _ _,
    valuation_transform_condition e.H ⊤ z.2 ∧ RingBifiltration e.H e.μ z.2 ∧ (∃ G₁, ControlledFiberMap p e.H a φ z.1 G₁ ∧ com_120 φ G₁ G z.2) ∧
    ∃ Y, SelfAdjointLieProjection e.H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
  exists_primitive_element_over_basis : ∀ (r : BoundedProductRing e.toLoc) N (𝔞 : period_map_absolute_value_bound r N), Pair p e.H e.μ ⊤ r.φ₁ N 𝔞.G 𝔞.G' 𝔞.Γ ∧ e.CompatibleLieCongruences ⊤ 𝔞.b 𝔞.h (𝔞.G.map constantCoeff) ∧
    e.CompatibleLieCongruences ⊤ 𝔞.b 𝔞.h' (𝔞.G'.map constantCoeff)
theorem integral_matrix_hypotheses_of_adic_lifting (k : IntegralMatrixHypotheses PrimeAdicLiftingHypotheses) (prime_ideal_criterion : prime_ideal_condition_5) (ideal_bound_of_congruent_lifts : matrix_ideal_hypothesis) : IntegralMatrixHypotheses AdicRelationLifting := (k.eve_100 ((integral_matrix_of_top_bound ideal_bound_of_congruent_lifts).eve_100 (integral_matrix_of_top_bound (exists_primitive_element_over_basis prime_ideal_criterion)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, prime_ideal_criterion, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.ad_mul_vec_decomposition s).2.2 1 _ _ _ _ r.exists_uniform_valuation_bound_of_is_algebraic.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩
variable {L L' N d : ℕ} {r : BoundedProductRing e.toLoc} {𝔞 : period_map_absolute_value_bound r N} {P P' Q Q' : WittCoordinateLift e}
theorem constant_coeff_commutes_with_lift (r : BoundedProductRing e.toLoc) : e.valuation_ring_endomorphism.comp constantCoeff = constantCoeff.comp r.φ₁ := constant_coeff_comp_frobenius prod_vars_is_homogeneous.ne_zero r.exists_uniform_valuation_bound_of_is_algebraic.1
theorem matrix_bound_of_embedding_weights (r : BoundedProductRing e.toLoc) : bounded_correction_condition e (r.ι.comp C) r.φ := ⟨r.matrix_bound_of_embedding_weights.1, r.matrix_bound_of_embedding_weights.2.1, RingHom.ext fun c =>
  (DFunLike.congr_fun r.exists_uniform_valuation_bound_of_is_algebraic.2.1 (C c)).trans (congrArg r.ι (r.exists_uniform_valuation_bound_of_is_algebraic.1.2.2.2 c)), r.matrix_bound_of_embedding_weights.2.2.1⟩
theorem is_unit_of_not_dvd_1 {f} (h : ¬ (p : BasePointFreeForms 1 e.W) ∣ f) : IsUnit (r.ι f) := by
  obtain ⟨y, i, m, t⟩ := r.matrix_bound_of_embedding_weights.2.2.1.exists_inv fun z => h (r.matrix_bound_of_embedding_weights.2.2.2 f (Ideal.mem_span_singleton.1 z))
  exact isUnit_of_mul_isUnit_right (MonotoneOrbitBounds.determinant_valuation_le (z := y * r.ι f) r.matrix_bound_of_embedding_weights.1.2 (by rw [← t, sub_add_cancel_left]; exact neg_mem m))
theorem exists_paired_evaluation_bounds {a a' : AnalyticLocalSection e.w 𝒞 e.s L} {x x'} (s : 𝔞.SiegelGeneratorStep a a' x x' P Q) :
    (∃ E, a.power_series_evaluation_condition (e.ι.comp x) P.y E) ∧ ∃ E, a'.power_series_evaluation_condition (e.ι.comp x') Q.y E :=
  let ⟨_, _, _, _, _, _, _, _, u, v, ⟨_, E, w, _⟩, ⟨_, E', w', _⟩, _⟩ := s; ⟨⟨E, u ▸ w⟩, E', v ▸ w'⟩
namespace AdicRelationLifting
variable (κ : AdicRelationLifting e)
include κ
theorem pS : comm_ring_condition p (BasePointFreeForms 1 e.W) := (κ.prime_ideal_criterion p 1 _ _ prod_vars_is_homogeneous κ.ad_mul_vec_decomposition κ.has_lift).2.2.1
theorem lift_of_bounded_product (r : BoundedProductRing e.toLoc) : Lift p r.φ₁ := (κ.prime_ideal_criterion p 1 _ _ prod_vars_is_homogeneous κ.ad_mul_vec_decomposition κ.has_lift).2.1 _ r.exists_uniform_valuation_bound_of_is_algebraic.1
theorem bounded_product_inclusion_injective (r : BoundedProductRing e.toLoc) : Function.Injective r.ι := (injective_iff_map_eq_zero _).2 fun f h =>
  eq_zero_of_all_prime_powers_dvd_1 κ.pS fun i => mem_ideal_power_of_constant_mul_mem r.matrix_bound_of_embedding_weights.2.2.2 r.matrix_bound_of_embedding_weights.1.1 i f (h ▸ dvd_zero _)
section
variable {a : AnalyticLocalSection e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : transform_compatible e.s.N (BasePointFreeForms 1 e.W)} {f : a.R →+* BasePointFreeForms 1 e.W}
include ha
theorem intertwining_operator_comparison {x k₀} (w : differential_family_bound p e.H e.μ ⊤ G) (h : matrix_endomorphism_condition a e.valuation_ring_endomorphism (G.map constantCoeff) x k₀) : ∃! z : (a.R →+* BasePointFreeForms 1 e.W) × transform_compatible _ _,
    matrix_endomorphism_condition a r.φ₁ G z.1 z.2 ∧ constantCoeff.comp z.1 = x ∧ z.2.map constantCoeff = k₀ := by
  obtain ⟨φ, l, u, v, G₀, fb, c⟩ := h
  have := (Ideal.isRadical_iff_quotient_reduced _).1 (κ.maximal_ideal_eq_span_prime ▸ maximalIdeal.isMaximal e.W).isPrime.isRadical
  obtain ⟨z, ⟨h1, h2, h3, Y, t, s⟩, paired_splitting_comparison⟩ := κ.ideal_bound_of_congruent_lifts _ _ _ (MonotoneOrbitBounds.affine_relations_of_lift e ha l) _ 1 _ _ x G₀ G k₀ r.exists_uniform_valuation_bound_of_is_algebraic.1 this fb w u c
  have i := analytic_at_det_of_entries (map_aeval_matrix h1 constantCoeff)
  obtain ⟨rfl, rfl⟩ := κ.eq_of_coefficient_map_eq ha (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv κ.ad_mul_vec_decomposition) t.1 (matrix_lift_of_local_data t) (by
    rw [← nonsing_inv_mul_cancel_left _ Y i, s]; exact exists_leibniz_correction (exists_nonzero_product_inv_mem (induced_homology_map h2 _) i) v)
  refine ⟨z, ⟨⟨φ, l, h1, h2, h3⟩, rfl, mul_one (z.2.map constantCoeff) ▸ s⟩, fun z' ⟨g, g1, g2⟩ => ?_⟩
  obtain ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, G₁, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups⟩ := filtered_condition_iff.1 g
  exact paired_splitting_comparison z' ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, ⟨G₁, κ.controlled_fiber_map_of_oscillation ha κ.pS (κ.lift_of_bounded_product r) polynomial_bound_of_joint_filtration l, determinant_bounds_of_local_subgroups⟩, 1, g1 ▸ κ.k.tendsto_of_flat_valuation_transfer (MonotoneOrbitBounds.affine_relations_of_lift e ha l) (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv κ.ad_mul_vec_decomposition) _, (mul_one _).trans g2⟩
theorem eq_constant_of_derivations_eq_zero {c} (h : ∀ i, a.d i c = 0) : f c = C (constantCoeff (f c)) := by
  have q : ∀ (u : e.W) (g : BasePointFreeForms 1 e.W) m, coeff m (rescale (fun _ => u) g) = u ^ m 0 * coeff m g := fun u g m => by
    rw [coeff_rescale, Finsupp.prod_pow, Fin.prod_univ_one]
  have := κ.algebraic_relation_of_cofinite_specializations ha (x := (rescale fun _ => 0).comp f) (x' := (rescale fun _ => (p : e.W)).comp f) (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv κ.pS) (fun s => by
    choose u hu using fun m : ℕ => sub_dvd_pow_sub_pow (p : e.W) 0 m
    refine Ideal.mem_span_singleton.2 ⟨fun m => u (m 0) * coeff m (f s), MvPowerSeries.ext fun m => ?_⟩
    rw [map_sub, RingHom.comp_apply, RingHom.comp_apply, q, q, ← sub_mul, hu, ← map_natCast C, sub_zero, mul_assoc]
    exact (coeff_C_mul m (fun m => u (m 0) * coeff m (f s)) _).symm) h
  rw [← rescale_zero_apply]
  refine MvPowerSeries.ext fun m => ?_
  have := congrArg (coeff m) this
  rw [RingHom.comp_apply, RingHom.comp_apply, q, q] at this
  refine Eq.symm ((q 0 _ m).trans ?_)
  obtain z | z := eq_or_ne (m 0) 0
  · rw [z, pow_zero, one_mul]
  · rw [zero_pow z, zero_mul] at this ⊢
    exact ((κ.ad_mul_vec_decomposition.1.pow _).left.mul_left_eq_zero_iff.1 this.symm).symm
theorem thi_100 {y E} (o : a.power_series_evaluation_condition (e.ι.comp (constantCoeff.comp f)) y E) {A : Type} [CommRing A] {i : BasePointFreeForms 1 e.W →+* A} {I π z}
    (P : BoundedMatrixComparison p I π) (m : dist_le_of_observable_family_close (Ideal.span {π}) (i.comp f) z) : IntegralFieldRealization e a (i.comp C) z :=
  ⟨_, y, E, o, fun _ h => ⟨_, rfl, (κ.algebraic_relation_of_cofinite_specializations ha P m h).symm.trans (congrArg i (κ.eq_constant_of_derivations_eq_zero ha h))⟩⟩
theorem exists_lift_with_unit (F : matrix_endomorphism_condition a r.φ₁ G f k) (h : ¬ (p : BasePointFreeForms 1 e.W) ∣ exists_open_root_multiplicity_bound e.H e.μ G) :
    ∃ G₁, transform_compatible_at e a r.φ (r.ι.comp f) G₁ ∧ IsUnit (exists_open_root_multiplicity_bound e.H e.μ G₁) :=
  let ⟨u, v, G₁, s, t⟩ := filtered_condition_iff.1 (matrix_endomorphism_map F r.ι r.exists_uniform_valuation_bound_of_is_algebraic.2.1)
  ⟨G₁, s, is_unit_of_root_bound (weight_add_degree_le e.toHomogeneousMonomialCircuit) r.matrix_bound_of_embedding_weights.1 t (κ.differential_bound_of_compatible ha r.matrix_bound_of_embedding_weights.1 r.matrix_bound_of_embedding_weights.2.1 s) (analytic_at_det_of_entries u) v (base_change_compatibility_map r.ι ▸ is_unit_of_not_dvd_1 h)⟩
end
variable {a a' c : AnalyticLocalSection e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem weighted_pullback_level_compatibility (s : 𝔞.SiegelGeneratorStep a a' x x' P Q) {b b' : AnalyticLocalSection e.w 𝒞 e.s (3 * L')} (hb : b ∈ e.𝒜 _) (hb' : b' ∈ e.𝒜 _) {η g α η' g' α' θ}
    (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α')
    (m : P'.a ∈ exists_subgroup_matrix_decomposition D p 3) (m' : Q'.a ∈ exists_subgroup_matrix_decomposition D p 3) (u : P'.y = trdeg_of_independent_coordinate_polynomials α P.y ∧ P'.a = skew_adjoint_of_hermitian_contraction p α * P.a * θ ∧ P'.E * intermediate_field_of_polynomial_hypotheses α = P.E)
    (v : Q'.y = trdeg_of_independent_coordinate_polynomials α' Q.y ∧ Q'.a = skew_adjoint_of_hermitian_contraction p α' * Q.a * θ ∧ Q'.E * intermediate_field_of_polynomial_hypotheses α' = Q.E) : 𝔞.SiegelGeneratorStep b b' (x.comp η) (x'.comp η') P' Q' := by
  obtain ⟨ha, ha', ad_commutes_with_local_operators, mQ, f, k, f', k', rfl, rfl, ⟨F, W⟩, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have exi_119 := dvd_mul_right 3 L
  refine ⟨hb, hb', m, m', f.comp η, _, f'.comp η', _, rfl, rfl, ⟨κ.matrix_condition_comp ha κ.pS (κ.lift_of_bounded_product r) hb c h o F,
    by rw [Matrix.map_mul]; exact weierstrass_coordinates_change κ.binary_cubic_covariant_holds exi_119 h o W u.1 u.2.2⟩, ⟨κ.matrix_condition_comp ha' κ.pS (κ.lift_of_bounded_product r) hb' c h' o' F',
    by rw [Matrix.map_mul]; exact weierstrass_coordinates_change κ.binary_cubic_covariant_holds exi_119 h' o' W' v.1 v.2.2⟩, z.comp η', _, κ.matrix_lift_change_basis ha' (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv r.matrix_bound_of_embedding_weights.1) (t (.id _)).1 hb' o' t, ?_⟩
  have := subspace_weight_of_specializations κ.binary_cubic_covariant_holds (mul_mem_matrix_set mQ (inv_mem_matrix_set κ.binary_cubic_covariant_holds ad_commutes_with_local_operators)) (mul_mem_matrix_set m' (inv_mem_matrix_set κ.binary_cubic_covariant_holds m)) c (mul_assoc 3 _ _ ▸ mul_dvd_mul_left 3 l)
    (dvd_mul_right 3 L') h h' o o' (by
      have : θ = P.a⁻¹ * skew_adjoint_of_hermitian_contraction p α⁻¹ * P'.a := by rw [u.2.1, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (skew_adjoint_of_hermitian_contraction p α), pullback_factor_inv_mul h, mul_one,
        inv_mul_of_mem_fiber κ.binary_cubic_covariant_holds ad_commutes_with_local_operators.1, one_mul]
      rw [v.2.1, this, ← mul_assoc, mul_assoc _ P'.a, mul_inv_of_mem_fiber κ.binary_cubic_covariant_holds m.1, mul_one, ← mul_assoc, mul_assoc _ _ (skew_adjoint_of_hermitian_contraction p α), pullback_factor_inv_mul h, mul_one,
        mul_assoc]) ψ
  convert this using 1
  have i := map_inv_mul_eq_one (g := g') (r.ι.comp f')
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (map_mul_inv_eq_one (g := g') f'), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g'.1.map z * (Y * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _)))
theorem siegel_step_congruent_factor (s : 𝔞.SiegelGeneratorStep a a' x x' P Q) {k} (m : k ∈ exists_subgroup_matrix_decomposition D p (3 * L)) : 𝔞.SiegelGeneratorStep a a' x x' P (Q.exists_congruent_factor k) :=
  let ⟨ha, ha', ad_commutes_with_local_operators, mQ, f, k, f', k', h1, h2, T, T', z, Y, t, ψ⟩ := s
  ⟨ha, ha', ad_commutes_with_local_operators, mul_mem_matrix_set mQ (subgroup_mem_of_dvd m (dvd_mul_right 3 L)), f, k, f', k', h1, h2, T, T', z, Y, t, subspace_weight_mono (valuation_condition_iff_cartier_1.2 fun q =>
    (mul_one Q.a ▸ (cartier_sub_self (a := Q.a) (norm_nonneg _)).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 m.2.1 q).symm (norm_nonneg _) (cartier_operator_and_inv mQ) (cartier_operator_and_inv m)).coeff_mul_sub_extremes_mem
      (cartier_sub_self (norm_nonneg _)) (norm_nonneg _) (cartier_operator_and_inv mQ) (unit_condition_iff_cartier.1 ad_commutes_with_local_operators.2.2 q)) ψ⟩
theorem siegel_step_trans (prime_ideal_condition_of_lifting : integral_matrix_algebra_condition (rfl : subspace_weight_descent = IntegralMatrixHypotheses _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.power_series_evaluation_condition (e.ι.comp x'') Q.y E) (s : 𝔞.SiegelGeneratorStep a a' x (x''.comp η) P Q) : 𝔞.SiegelGeneratorStep a c x x'' P Q := by
  obtain ⟨ha, ha', ad_commutes_with_local_operators, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have exi_119 := dvd_mul_right 3 L
  have wn := eventually_comap_eq (κ.exists_primitive_element_over_basis r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have fixed_subfield := matrix_endomorphism_map F' constantCoeff (constant_coeff_commutes_with_lift r)
  rw [e'] at fixed_subfield W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.intertwining_operator_comparison (r := r) hc wn ((κ.matrix_condition_mul_iff hc κ.ad_mul_vec_decomposition κ.has_lift ha' c1 orbit_approximation_even_scale o).2 fixed_subfield)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.intertwining_operator_comparison ha' wn fixed_subfield).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.matrix_condition_comp hc κ.pS (κ.lift_of_bounded_product r) ha' c1 orbit_approximation_even_scale o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (map_mul_inv_eq_one _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.deriv_eval_eq_sum_linear_coeff_mul_deriv r.matrix_bound_of_embedding_weights.1
  obtain ⟨z, m, rfl⟩ := κ.field_product_uniform_bound hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.exists_unique_self_adjoint_projection hc pd m
  obtain rfl := κ.matrix_lift_unique_1 ha' pd (t (.id _)).1 (κ.matrix_lift_change_basis hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.exists_lift_with_unit ha T.1 hs
  refine ⟨ha, hc, ad_commutes_with_local_operators, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ weierstrass_coordinates_mul_map κ.binary_cubic_covariant_holds exi_119 exi_119 o w W'⟩, z, Y₁, t₁,
    prime_ideal_condition_of_lifting L cp a ha _ _ _ (matrix_bound_of_embedding_weights r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.thi_100 hc w pd m) ?_⟩
  convert ψ using 1
  have i := map_inv_mul_eq_one (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (map_mul_inv_eq_one (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end AdicRelationLifting
theorem nat_bound_of_prime_ideal (k : IntegralMatrixHypotheses AdicRelationLifting) (prime_ideal_condition_of_lifting : subspace_weight_descent) : prime_ideal_hypothesis_1 := (k.eve_100 prime_ideal_condition_of_lifting).mono fun _ ⟨κ, u⟩ _ _ _ _ _ _ _ _ _ _ s cp =>
  ⟨fun _ _ _ hb _ hb' _ _ _ _ _ _ _ _ _ => κ.weighted_pullback_level_compatibility s hb hb', fun _ hc _ _ _ _ o t w => κ.siegel_step_trans u cp hc o w (t ▸ s), fun _ => κ.siegel_step_congruent_factor s⟩

end finite_scale_index.RankedValueSpace.X
