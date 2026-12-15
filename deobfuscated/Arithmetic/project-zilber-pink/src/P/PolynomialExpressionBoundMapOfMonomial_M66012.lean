import P.ExistsUniformValuationBoundOfIsAlgebra_M77903
import P.EtaleSolutionProductRatio_M38721
import P.ScaledMulMemFiltration_M32929
import P.ExistsExponentialCountingParameters_M48563
import P.PrimeWeightBoundHolds_M75789
import P.ExistsRingMapsWithNilpotentImages_M58304
import P.FgAdjoinAndIsTranscendenceBasis_M63070

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomial_3
open finite_scale_index Matrix MvPolynomial Filter Topology
open finite_scale_index.N.AnalyticPolynomialMaps (exists_invertible_matrix_of_embeddings exists_arithmetic_projector_family integral_of_derivation_valuation_bounds)
variable {n q a a' c : ℕ}

theorem weierstrass_invariants_and_torsion_mem {P : analytic_polynomial_indices n a} {Q : analytic_polynomial_indices n a'} (h : ∀ u, ∃ u', Q *ᵥ u' = P *ᵥ u) {Y : analytic_polynomial_indices c n} (e : Y * Q = 0) : Y * P = 0 :=
  Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨u, k⟩ := h (Pi.single i 1)
    rw [← mulVec_mulVec, ← k, mulVec_mulVec, e, zero_mulVec, zero_mulVec]
theorem exists_rescaled_parameter_bounds {κ P P' Q v : InvolutionPreservingRepresentation n} {Y : analytic_polynomial_indices n a} {Y' : analytic_polynomial_indices n a'} (u : κ.det ≠ 0) (e : κ * P = P'ᵀ * κ)
    (h1 : ∀ Z : InvolutionPreservingRepresentation n, Z * Q = 0 ↔ Z * Y = 0) (h2 : ∀ Z : analytic_polynomial_indices a n, Z * P' = 0 ↔ Z * Y' = 0) : (κ * v * Y)ᵀ * Y' = 0 ↔ P * v * Q = 0 := by
  have k : ((κ * v * Y)ᵀ * P')ᵀ = κ * (P * v * Y) := by
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e]
    simp only [Matrix.mul_assoc]
  rw [h1, ← h2, ← transpose_eq_zero, k]
  exact ⟨fun h => by rw [← nonsing_inv_mul_cancel_left κ (P * v * Y) u.isUnit, h, Matrix.mul_zero], fun h => by rw [h, Matrix.mul_zero]⟩
theorem polynomial_expression_bound_map_of_monomials (κ : InvolutionPreservingRepresentation n) (S : analytic_polynomial_indices q a) (i : Fin n) (j : Fin a) : ∃ P : MvPolynomial (Fin n × Fin q) ℂ, P.IsHomogeneous 1 ∧
    ∀ G : analytic_polynomial_indices n q, eval (fun p => G p.1 p.2) P = (κ * (G * S)) i j :=
  ⟨∑ p, C (κ i p.1 * S p.2 j) * X p, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun G => by
    simp only [map_sum, map_mul, eval_C, eval_X, mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩
theorem smooth_bilinear_compact_bound (κ : InvolutionPreservingRepresentation n) (S : analytic_polynomial_indices q a) (S' : analytic_polynomial_indices q a') : ∃ k : Fin a × Fin a' → Fin n × Fin n → MvPolynomial (Fin n × Fin q) ℂ,
    (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ (G : analytic_polynomial_indices n q) d, (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔
      (κ * exists_invertible_matrix_of_embeddings d * (G * S))ᵀ * (G * S') = 0 := by
  choose P p1 p2 using polynomial_expression_bound_map_of_monomials (1 : InvolutionPreservingRepresentation n) S
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using polynomial_expression_bound_map_of_monomials κᵀ S'
  refine ⟨fun l p => P p.2 l.1 * Q p.1 l.2, fun l p => ((p1 _ _).mul (bracket_quadratic_form_le _ _)).totalDegree_le, fun G d => ?_⟩
  rw [← Matrix.ext_iff, Prod.forall, transpose_mul, transpose_mul κ, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [map_mul, p2, definable_formula_exists_arrays, Matrix.one_mul]
  generalize κᵀ * (G * S') = W
  generalize G * S = Y
  refine forall₂_congr fun i j => Eq.congr ?_ rfl
  simp only [mul_apply, transpose_apply, Finset.mul_sum, Fintype.sum_prod_type, exists_invertible_matrix_of_embeddings, of_apply]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
theorem completion_limit_of_lie_relations (D : IsHypersurfacePresentation) (S₀ : InvolutionPreservingRepresentation q) (S₁ : analytic_polynomial_indices q D.n) : ∃ k : (Fin q × Fin D.n) ⊕ Fin D.n × Fin q → Fin D.n × Fin D.n →
    MvPolynomial (Fin D.n × Fin q) ℂ, (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ y ∈ D.X, ∀ G, BoundedLieFiltration D S₀ S₁ y G → ∀ d,
      (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔ D.weighted_witt_matrix_condition (exists_invertible_matrix_of_embeddings d) y := by
  obtain ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, k', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := And.intro (smooth_bilinear_compact_bound (scaled_mul_mem_filtration D.L ℂ) S₀ S₁) (smooth_bilinear_compact_bound (scaled_mul_mem_filtration D.L ℂ) S₁ S₀)
  refine ⟨Sum.elim k k', Sum.rec shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection, fun y h G f d => Sum.forall.trans ?_⟩
  have mm : D.pm y * D.pm y = D.pm y := N.AnalyticDerivatives.principal_map_idempotent (N.AnalyticDerivatives.mem_of_coordinate_extension h)
  have opposite_eigenvalues_mul_eq_one : D.exi_101 y * D.exi_101 y = D.exi_101 y := N.AnalyticDerivatives.positive_imaginary_eigenprojection (N.AnalyticDerivatives.padic_matrix_map_mul (N.AnalyticDerivatives.mem_of_coordinate_extension h))
  have t : (D.pm y)ᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * D.exi_101 y := N.AnalyticDerivatives.quadratic_projection_adjoint _
  have t' := congrArg transpose t
  rw [transpose_mul, transpose_mul, transpose_transpose, L.scaled_mul_mem_filtration_transpose] at t'
  have tendsto_inv_pow_at_top_zero : ∀ {c} (Z : analytic_polynomial_indices c D.n), Z * (1 - D.pm y) = 0 ↔ Z * (G * S₀) = 0 := fun Z =>
    ⟨weierstrass_invariants_and_torsion_mem fun u => ⟨(G * S₀) *ᵥ u, by rw [sub_mulVec, one_mulVec, (f.2.2 _).2 ⟨u, rfl⟩, sub_zero]⟩,
      weierstrass_invariants_and_torsion_mem fun u => (f.2.2 _).1 (by rw [mulVec_mulVec, mul_sub, mul_one, mm, sub_self, zero_mulVec])⟩
  have r1 : ∀ {c} (Z : analytic_polynomial_indices c D.n), Z * D.exi_101 y = 0 ↔ Z * (G * S₁) = 0 := fun Z =>
    ⟨weierstrass_invariants_and_torsion_mem fun u => ⟨_, (f.2.1 _).2 ⟨u, rfl⟩⟩, weierstrass_invariants_and_torsion_mem fun u => (f.2.1 _).1 (by rw [mulVec_mulVec, opposite_eigenvalues_mul_eq_one])⟩
  exact and_congr ((mul_106 G d).trans (exists_rescaled_parameter_bounds (L.killing_det_ne_zero D.mem) t' tendsto_inv_pow_at_top_zero r1)) ((scaled_product_le_scaled_sq G d).trans (exists_rescaled_parameter_bounds (L.killing_det_ne_zero D.mem)
    (by rw [transpose_sub, transpose_one, mul_sub, sub_mul, t, mul_one, one_mul]) r1 tendsto_inv_pow_at_top_zero))
theorem multilinear_map_list_sum (k x : ℕ) : exists_ring_maps_with_nilpotent_images k x = PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (2 ^ ·) ih
theorem exists_exponential_counting_parameters {b : ℕ} (δ e : ℕ) (B : ContainsSpecialLinear_1 b) (h : n ≤ b) : ∃ x, n * n + b ≤ x ∧ 2 * (δ * b) ≤ x ∧ 1 + 2 * b + (1 + 2 * b) ≤ x ∧ e ≤ x ∧
    LinearApproximation.exists_ring_maps_with_nilpotent_images (n * n + 14 + 11) x ≤ exists_ring_maps_with_nilpotent_images (n ^ 2 + 40) (δ + e + b) := by
  obtain ⟨x, hx⟩ : ∃ x, δ + e + b = x := ⟨_, rfl⟩
  have evr_100 : 65536 ≤ b := B
  have h1 := Nat.mul_le_mul (show n ≤ x by omega) (show n ≤ x by omega)
  have h2 := Nat.mul_le_mul (show δ ≤ x by omega) (show b ≤ x by omega)
  have h3 := Nat.mul_le_mul_right x (show 4 ≤ x by omega)
  have h4 : PolynomialMatrix_4.Le 2 x (2 * (x * x)) := .mul .exists_exponential_counting_parameters (.mul (.measure_singleton_eq_zero le_rfl) (.measure_singleton_eq_zero le_rfl))
  refine ⟨2 * (x * x), by omega, by omega, by omega, by omega, ?_⟩
  rw [hx, multilinear_map_list_sum, ← PolynomialMatrix_4.multilinear_map_list_sum, sq]
  exact ((PolynomialMatrix_4.matrix_diff_mono _ (h4 (show 65536 ≤ x by omega))).trans (PolynomialMatrix_4.map_polynomial_map _ 2 x).le).trans (PolynomialMatrix_4.refinement_mono_left (by omega) x)

theorem valuation_one_of_integrality_criterion (h_loc_1412 : PolynomialMatrix_4.mv_polynomial_condition_4) (bounded_weighted_family_estimate : AnalyticFieldExtensions_2.tripotent_extension_condition) : intermediate_field_ideal_condition := by
  classical
  rintro D κ _ θ M b a m q y T g ι G S₀ S₁ B hn eve_101 integral_projection_criterion aG hz ⟨J, _, _, L, K, ζ, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩ δ e _ he ⟨𝒢, extend_with_witnesses, rfl⟩ Y S v hT hS hc
  have al := LinearApproximation.A.number_field_valuation_condition_holds_10
  obtain ⟨F, f1, f2⟩ := PolynomialMatrix_4.C.exists_finite_zero_set_basis 𝒢
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := completion_limit_of_lie_relations D S₀ S₁
  obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds⟩ := exists_exponential_counting_parameters δ e B hn
  have cd : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have uniform_arithmetic_bounds : ∀ t, ζ t ∈ PolarizedPeriodData a := fun t => curve_point_bound_of_auxiliary_bounds.le ⟨t, rfl⟩
  have exists_subst_hom_preserving_constant : PolarizedPeriodData a ⊆ WeightedColumnData 1 a := fun z h j => lt_trans (by norm_num) (h j).2
  have op : IsOpen (PolarizedPeriodData a) := by
    rw [PolarizedPeriodData, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  choose r ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq using fun P : F => (extend_with_witnesses P.1 (f1 P.2)).1
  have mul_idempotent_both : ∀ z ∈ PolarizedPeriodData a, (∀ P : F, eval (fun i => g z (ι i)) P.1 = 0) ↔ ∀ P ∈ 𝒢, eval (θ (y z)) P = 0 := fun z h => by
    obtain ⟨s, s0, u⟩ := (hz z h).1
    have : ∀ P : F, eval (θ (y z)) P.1 = 0 ↔ eval (fun i => g z (ι i)) P.1 = 0 := fun P => by
      rw [show θ (y z) = _ from funext u, PolynomialMatrix_4.C.homogeneous_ideal_vanishes_smul (scaled_product_le_scaled_sq P), mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
    exact ⟨fun w => f2 _ fun P => (this P).2 (w P), fun w P => (this P).1 (w _ (f1 P.2))⟩
  have valuation_specialization_of_integral_generator := fun z h => mul_106 _ (eve_101.2.1 (exists_subst_hom_preserving_constant h)) _ (hz z h).2.1
  choose! tt ht using fun p hp => show ∃ t, y (ζ t) = p from let ⟨_, u, w⟩ := (hS p hp).2.1; let ⟨t, o⟩ := curve_point_bound_of_auxiliary_bounds.ge u; ⟨t, (congrArg y o).trans w⟩
  obtain ⟨_, a1, _, a2, d, η, h1, h2, h3, h4, h5, abv_100, h7⟩ := PolynomialMatrix_4.C.count_1 (φ := fun (P : F) z => eval (fun i => g z (ι i)) P.1)
    (cf := fun l p z => eval (fun r : Fin D.n × Fin q => G z r.1 r.2) (k l p)) PolynomialMatrix_4.C.prime_weight_bound_holds al bounded_weighted_family_estimate K curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation
    (fun P t => (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 (integral_projection_criterion _ (uniform_arithmetic_bounds t)) (ι i)))
    (fun l p t => (AnalyticOnNhd.eval_mvPolynomial (k l p) _ trivial).comp (analyticAt_pi_iff.2 fun r => aG r.1 r.2 _ (uniform_arithmetic_bounds t)))
    (u := ∑ P : F, fun t => ‖eval (fun i => g (ζ t) (ι i)) P.1‖ ^ 2) (sum_mem fun P _ => (al.1 J L 0 _).1 x deformed_anticommutator
      ((h_loc_1412 J L _ 0 _ 0).2.2.1 ((h_loc_1412 J L b δ 0 0).2.2.2.1 _ (fun i t => g (ζ t) (ι i)) P.1 (fun i => valuation_extension_of_approximation (.inl (ι i)))
        ((scaled_product_le_scaled_sq P).totalDegree_le.trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection P)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      exact forall_congr' fun P => by simp)
    (fun l p => (h_loc_1412 J L b 2 0 0).2.2.2.1 _ (fun (r : Fin D.n × Fin q) t => G (ζ t) r.1 r.2) (k l p) (fun r => valuation_extension_of_approximation (.inr r)) (shifted_commutator_sandwich_eq_zero l p)) cubic_parameter_bound
    (c2 _ .inr x (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t p => v (y (ζ t)) p.1 p.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [mul_idempotent_both _ (uniform_arithmetic_bounds _), valuation_specialization_of_integral_generator _ (uniform_arithmetic_bounds _), ht p hp]
      exact ⟨(hS p hp).1.2, (hS p hp).2.2.1, fun _ => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp p' hp' h => (ht p hp).symm.trans ((congrArg (fun t => y (ζ t)) h).trans (ht p' hp')), cd]
      exact (mul_le_mul (Nat.cast_le.2 differential_criterion_of_chordal_bounds) (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 delta_le_initial_mul_pow_two))) (Real.rpow_nonneg (zero_le_one.trans hT) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 a1) (Finset.mem_image.1 a2)
  choose H H0 hH using h7
  rw [← h3] at h5
  have exi_122 : η 0 ∈ PolarizedPeriodData a := h3 ▸ uniform_arithmetic_bounds _
  have evr_100 : AnalyticAt ℂ (fun s => D.co D.y₀ (y (η s))) 0 :=
    AnalyticAt.comp (g := fun z => D.co D.y₀ (y z)) (f := η) (eve_101.2.2.1 _ (exists_subst_hom_preserving_constant exi_122)) h2
  obtain ⟨ρ, r1, r2⟩ := exists_arithmetic_projector_family (evr_100.eventually_analyticAt.and (h1.eventually_analyticAt.and ((h2.continuousAt.eventually
    ((op.eventually_mem exi_122).and (eventually_nhdsWithin_iff.1 (hz _ exi_122).2.2))).and
      (abv_100.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have mem_span_variables_of_constant_coeff_zero := fun t ht => eve_101.2.1 (exists_subst_hom_preserving_constant (r1 t ht).2.2.1.1)
  refine ⟨p, hp, p', hp', fun t => y (η (ρ * t)), fun t => exists_invertible_matrix_of_embeddings (d (ρ * t)), ⟨integral_of_derivation_valuation_bounds fun t ht => (r1 t ht).1, mem_span_variables_of_constant_coeff_zero,
    by_contra fun o => h5 (r2 (fun s => η s = η 0) fun t ht => by_contra fun w =>
      o ⟨t, ht, by simpa only [mul_zero] using (r1 t ht).2.2.1.2 w⟩)⟩, integral_of_derivation_valuation_bounds (f := d) fun t ht => (r1 t ht).2.1, ?_, ?_,
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨⟨mem_span_variables_of_constant_coeff_zero t ht, (mul_idempotent_both _ (r1 t ht).2.2.1.1).1 (r1 t ht).2.2.2.1.1⟩,
      (valuation_specialization_of_integral_generator _ (r1 t ht).2.2.1.1 _).1 (r1 t ht).2.2.2.1.2⟩⟩
  · change y (η (ρ * 0)) = p
    rw [mul_zero, h3, ht p hp]
  · change exists_invertible_matrix_of_embeddings (d (ρ * 0)) = _
    rw [mul_zero, h4, ht p' hp']
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl
end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomial_3
