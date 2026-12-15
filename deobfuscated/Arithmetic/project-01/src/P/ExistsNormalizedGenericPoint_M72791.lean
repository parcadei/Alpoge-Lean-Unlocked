import P.IsIntegralOfPrimeLocalTests_M62199
import P.EventuallyNormSubFderivLeSecondVariabl_M12959

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

namespace special_linear_polynomial_derivative_bound

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)

theorem residue_derivation_difference_compatible (X Y : E n →L[ℝ] E n) : G.aev_100 (X - Y) = G.aev_100 X - G.aev_100 Y := by
  unfold ExteriorOperatorData.aev_100
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, map_sub, map_sub, sub_mul, sub_mul]
  abel

theorem degree_derivative_le_1 : ∃ C > (0 : ℝ), ∀ X : E n →L[ℝ] E n, ‖G.aev_100 X‖ ≤ C * ‖X‖ := by
  obtain ⟨c, hc, he⟩ : ∃ c, 0 < c ∧ ∀ ξ : E n →L[ℝ] ℂ, ‖G.e ξ‖ ≤ c * ‖ξ‖ := G.e.bound
  refine ⟨∑ j, (c * ‖derivation_eq_on_transcendence_basis j‖ * ‖G.a' j‖ + c * ‖exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j)‖ * ‖G.b' j‖) + 1, by positivity, fun X => ?_⟩
  have key : ∀ (ξ : E n →L[ℝ] ℂ) (T : V →L[ℂ] V), ‖G.e (ξ ∘L X) * T‖ ≤ c * ‖ξ‖ * ‖T‖ * ‖X‖ := by
    intro ξ T
    calc ‖G.e (ξ ∘L X) * T‖ ≤ ‖G.e (ξ ∘L X)‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ c * (‖ξ‖ * ‖X‖) * ‖T‖ := mul_le_mul_of_nonneg_right ((he _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ξ X) hc.le)) (norm_nonneg _)
      _ = c * ‖ξ‖ * ‖T‖ * ‖X‖ := by ring
  calc ‖G.aev_100 X‖ ≤ ∑ j, (c * ‖derivation_eq_on_transcendence_basis j‖ * ‖G.a' j‖ + c * ‖exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j)‖ * ‖G.b' j‖) * ‖X‖ := by
        unfold ExteriorOperatorData.aev_100
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_)
        rw [add_mul]
        exact add_le_add (key _ _) (key _ _)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem representation_local_section_identity {Z₀ Z : CompactChartedSpace n} (K₀ : ProjectiveImageCriterion G Z₀) (K : ProjectiveImageCriterion G Z) (X₁ X₂ : K₀.S →L[ℂ] K₀.S) (e : K.S →L[ℂ] K₀.S)
    (e' : K₀.S →L[ℂ] K.S) (Y₁ Y₂ : K.S →L[ℂ] K.S) (u : K₀.S) (c : AnalyticLocalSection n Z₀.M) (y : E n) :
    G.rep (K₀.ι ((X₁ - X₂ - (2 : ℂ) • compare_local_sections e e' (Y₁ + Y₂)) u)) c y = G.rep (K₀.ι (X₁ u)) c y - G.rep (K₀.ι (X₂ u)) c y -
      (2 : ℂ) • (G.rep (K₀.ι (compare_local_sections e e' Y₁ u)) c y + G.rep (K₀.ι (compare_local_sections e e' Y₂ u)) c y) := by
  simp only [ExteriorOperatorData.rep, compare_local_sections, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_sub, map_add, map_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply]

variable [FiniteDimensional ℂ V]

theorem conj (h2 : smooth_antirepresentation_and_pullback_laws) (h3 : adjoint_commutator_identity) {A P : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (X : E n →L[ℝ] E n) : G.Γ A * G.aev_100 X * G.Γ P = G.aev_100 (P * X * A) := by
  have h0 : X * A = A * (P * X * A) := by rw [← mul_assoc, ← mul_assoc, hr, one_mul]
  have h1 : G.Γ A * G.aev_100 X = G.aev_100 (P * X * A) * G.Γ A := ((h3 n V G).2.2.2.1 A X (P * X * A) h0).1
  have h4 : G.Γ (P * A) = G.Γ A * G.Γ P := (h2 n V G).2.1 P A
  have h5 : G.Γ 1 = 1 := (h2 n V G).1
  rw [h1, mul_assoc, ← h4, hl, h5, mul_one]

theorem exi_109 (h2 : smooth_antirepresentation_and_pullback_laws) (h3 : adjoint_commutator_identity) {A P A' P' X M : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (hl' : P' * A' = 1) (hr' : A' * P' = 1) (hX : dist_le_of_approximates_linear X = dist_le_of_approximates_linear M) (w : V) :
    (G.Γ A * G.N * G.Γ P) w - (G.Γ A' * G.N * G.Γ P') w -
      (2 : ℂ) • ((G.Γ A' * G.translated_coordinate_estimate M * G.Γ P') w + (G.Γ A' * G.section_operator M * G.Γ P') w) =
      (-I) • G.aev_100 (P * coordinate_relation_set n * A - P' * coordinate_relation_set n * A' - P' * (coordinate_relation_set n * X - X * coordinate_relation_set n) * A') w := by
  have hN : G.N = (-I) • G.aev_100 (coordinate_relation_set n) := (h3 n V G).2.2.2.2.1
  have hk : G.translated_coordinate_estimate M = G.translated_coordinate_estimate X := by unfold ExteriorOperatorData.translated_coordinate_estimate; rw [hX]
  have hk' : G.section_operator M = G.section_operator X := by unfold ExteriorOperatorData.section_operator; rw [hX]
  have h5 : (-I) • G.aev_100 (coordinate_relation_set n * X - X * coordinate_relation_set n) = (2 : ℂ) • (G.translated_coordinate_estimate X + G.section_operator X) :=
    ((h3 n V G).2.2.2.2.2.2.2.2.2.2.2.2 X).2.2
  have def_101 : G.Γ A * G.N * G.Γ P = (-I) • G.aev_100 (P * coordinate_relation_set n * A) := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl hr]
  have ist_100 : G.Γ A' * G.N * G.Γ P' = (-I) • G.aev_100 (P' * coordinate_relation_set n * A') := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl' hr']
  have matrix_criterion_of_valuation_reduction : (2 : ℂ) • (G.Γ A' * G.translated_coordinate_estimate X * G.Γ P' + G.Γ A' * G.section_operator X * G.Γ P') =
      (-I) • G.aev_100 (P' * (coordinate_relation_set n * X - X * coordinate_relation_set n) * A') := by
    rw [← conj G h2 h3 hl' hr', ← smul_mul_assoc (-I), ← mul_smul_comm (-I), h5, mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul]
  have parameter_product_le_1 : (2 : ℂ) • ((G.Γ A' * G.translated_coordinate_estimate X * G.Γ P') w + (G.Γ A' * G.section_operator X * G.Γ P') w) =
      (-I) • G.aev_100 (P' * (coordinate_relation_set n * X - X * coordinate_relation_set n) * A') w := congrArg (fun T : V →L[ℂ] V => T w) matrix_criterion_of_valuation_reduction
  rw [hk, hk', parameter_product_le_1, def_101, ist_100, residue_derivation_difference_compatible, residue_derivation_difference_compatible]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_sub]

variable {G}

theorem extended_differential_family (h : ExtendedDifferentialHypotheses) {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] {O : Set B}
    {Z : B → CompactChartedSpace n} {Z₀ : CompactChartedSpace n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
    {𝓢 : Set (∀ t, (Z t).M → ℂ)} {D : Set (E n × B)} {c₀ : AnalyticLocalSection n Z₀.M} {c : ∀ t : O, AnalyticLocalSection n (Z t).M}
    {φ : E n × B → E n} (hm : ChartwiseTriviality O Z Z₀ Φ μ 𝓢) (hl : ChartedDeformationData O Z Z₀ Φ μ 𝓢 D c₀ c φ) {K₀ : ProjectiveImageCriterion G Z₀}
    {K : ∀ t, ProjectiveImageCriterion G (Z t)} {e : ∀ t, (K t).S →L[ℂ] K₀.S} {e' : ∀ t, K₀.S →L[ℂ] (K t).S}
    (hp : ∀ t : O, projective_pullback_compatible K₀ (K t) (Φ t) (e t) ∧ projective_pullback_compatible (K t) K₀ (Φ t).symm (e' t)) (t : B) (ht : t ∈ O) (y : E n)
    (hy : (y, t) ∈ D) : ∃ P : E n →L[ℝ] E n, P * fderiv ℝ (fun y' => φ (y', t)) y = 1 ∧
      fderiv ℝ (fun y' => φ (y', t)) y * P = 1 ∧ φ (y, t) ∈ (c ⟨t, ht⟩).target ∧
      ∀ X a, (K t).ContinuousAutomorphismLift X a → ∀ u, G.rep (K₀.ι (compare_local_sections (e t) (e' t) X u)) c₀ y =
        (G.Γ (fderiv ℝ (fun y' => φ (y', t)) y) * G.section_operator_1 a (c ⟨t, ht⟩) (φ (y, t)) * G.Γ P) (G.rep (K₀.ι u) c₀ y) := by
  have field_condition_of_dehomogenization_1 : y ∈ c₀.target := (hl.sub hy).1
  have hx : c₀.symm y ∈ c₀.source := c₀.map_target field_condition_of_dehomogenization_1
  have hxy : c₀ (c₀.symm y) = y := c₀.right_inv field_condition_of_dehomogenization_1
  have hs : Φ ⟨t, ht⟩ (c₀.symm y) ∈ (c ⟨t, ht⟩).source := (hl.eq ⟨t, ht⟩ y hy).1
  have hφ : c ⟨t, ht⟩ (Φ ⟨t, ht⟩ (c₀.symm y)) = φ (y, t) := (hl.eq ⟨t, ht⟩ y hy).2
  have hd : chart_homeomorphism_compatible (Φ ⟨t, ht⟩) := (h.half_support_integral n Z₀ B O Z Φ μ 𝓢 hm ⟨t, ht⟩).1
  have s0 : is_regular_section c₀ := ((h.D1 n Z₀).1 c₀ hl.differential_at_center).1
  have st : is_regular_section (c ⟨t, ht⟩) := ((h.D1 n (Z t)).1 (c ⟨t, ht⟩) (hl.integral_of_derivation_valuation_bounds ⟨t, ht⟩)).1
  have exists_subst_hom_preserving_constant : is_regular_section (adjoin_generator_comparison (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) := ((h.scaled_corrections_mem_valuation_subring n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 hd).2 _ st
  have hxb : c₀.symm y ∈ (adjoin_generator_comparison (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)).source := by
    unfold adjoin_generator_comparison
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, hs⟩
  have hb : adjoin_generator_comparison (Φ ⟨t, ht⟩) (c ⟨t, ht⟩) (c₀.symm y) = φ (y, t) := hφ
  have hA : trdeg_of_independent_coordinate_polynomials c₀ (adjoin_generator_comparison (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) y = fderiv ℝ (fun y' => φ (y', t)) y := by
    unfold trdeg_of_independent_coordinate_polynomials
    apply Filter.EventuallyEq.fderiv_eq
    have h1 : ∀ᶠ y' in 𝓝 y, (y', t) ∈ D :=
      (Continuous.prodMk_left t).continuousAt.eventually (hl.isOpen.mem_nhds hy)
    filter_upwards [h1] with y' hy'
    exact (hl.eq ⟨t, ht⟩ y' hy').2
  have l1 := ((h.D1 n Z₀).2.2.2.1 c₀ _ s0 exists_subst_hom_preserving_constant _ ⟨hx, hxb⟩).2.2.2.2.1
  have exists_square_decomposition_of_quartic := ((h.D1 n Z₀).2.2.2.1 _ c₀ exists_subst_hom_preserving_constant s0 _ ⟨hxb, hx⟩).2.2.2.2.1
  rw [hxy, hA, hb] at l1 exists_square_decomposition_of_quartic
  refine ⟨trdeg_of_independent_coordinate_polynomials (adjoin_generator_comparison (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) c₀ (φ (y, t)), l1, exists_square_decomposition_of_quartic, hφ ▸ (c ⟨t, ht⟩).map_source hs, fun X a ha u => ?_⟩
  have h1 := (h.finite_place_chordal_distance_properties n V G (Z (⟨t, ht⟩ : O)) (K (⟨t, ht⟩ : O)) Z₀ K₀ (Φ ⟨t, ht⟩) hd (e t) (e' t) (hp ⟨t, ht⟩).1
    (hp ⟨t, ht⟩).2).2 X a ha (c ⟨t, ht⟩) c₀ st s0 _ hx hs u
  rw [hxy, hA, hφ] at h1
  exact h1

end special_linear_polynomial_derivative_bound

theorem valuation_growth_of_ideal_bounds : ExtendedDifferentialHypotheses → differential_extension_condition_4 := by
  intro h n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' hm hp s hs
  refine isLittleO_norm_right.1 ?_
  refine ((h.MeasureContinuity_1 n V G Z₀ K₀).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) (fun _ => norm_nonneg _)).1 _ fun x => ?_
  obtain ⟨D, c₀, c, φ, hl, hx, hD⟩ := hm.loc x s hs
  refine ⟨c₀, ((h.D1 n Z₀).1 c₀ hl.differential_at_center).1, hx, fun ε hε => ?_⟩
  obtain ⟨C, hC, has_deriv_at_radial_eval⟩ := special_linear_polynomial_derivative_bound.degree_derivative_le_1 G
  obtain ⟨hA, hA'⟩ := h.vanish_of_mul_vec_eq_zero n B D φ hl.isOpen hl.smooth hl.holo
  have hu : ∀ q ∈ D, IsUnit ((fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q) := by
    intro q hq
    obtain ⟨P, h1, h2, -⟩ := special_linear_polynomial_derivative_bound.extended_differential_family h hm hl hp q.2 (hl.sub hq).2 q.1 hq
    exact ⟨⟨_, P, h2, h1⟩, rfl⟩
  filter_upwards [ParameterContinuity.eventually_uniform_local_bound hl.isOpen hA hu (coordinate_relation_set n) hD (div_pos hε hC)] with q hq u
  obtain ⟨y, t⟩ := q
  obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one, hq3⟩ := hq
  have ht : t ∈ O := (hl.sub tangent_size_one_of_height_axioms).2
  obtain ⟨P, p1, p2, h_loc_11712, hP⟩ := special_linear_polynomial_derivative_bound.extended_differential_family h hm hl hp t ht y tangent_size_one_of_height_axioms
  obtain ⟨P', p1', p2', hPs, hP'⟩ := special_linear_polynomial_derivative_bound.extended_differential_family h hm hl hp s hs y rat_norm_inv_two_le_one
  obtain ⟨X, hX1, hX2⟩ := hl.has_deriv_at_matrix_subst ⟨s, hs⟩ y (t - s) rat_norm_inv_two_le_one
  have hb : ‖P * coordinate_relation_set n * fderiv ℝ (fun y' => φ (y', t)) y - P' * coordinate_relation_set n * fderiv ℝ (fun y' => φ (y', s)) y -
      P' * (coordinate_relation_set n * X - X * coordinate_relation_set n) * fderiv ℝ (fun y' => φ (y', s)) y‖ ≤ ε / C * ‖t - s‖ :=
    hq3 P P' X p1 p1' (hX2.trans ((hA' (y, s) rat_norm_inv_two_le_one).2 (t - s)).2.symm)
  have theta_conjugation_inverse_matrix : ∀ r, (K r).ContinuousAutomorphismLift (K r).P.N fun _ => G.N := fun r =>
    (h.ContinuousDifferentiation n V G (Z r) (K r)).1 _ ((h.number_field_extension_property n V G (Z r)).2.2.2.1 _ List.mem_cons_self)
  have transfer_of_algebraic_independent_images := h.K1 n V G (Z s) (K s) (μ s (t - s)) ((h.half_support_integral n Z₀ B O Z Φ μ 𝓢 hm ⟨s, hs⟩).2.1 _)
  have d1 := (h.number_field_extension_property n V G (Z t)).2.2.1 _ (hl.integral_of_derivation_valuation_bounds ⟨t, ht⟩) _ h_loc_11712
  have d2 := (h.number_field_extension_property n V G (Z s)).2.2.1 _ (hl.integral_of_derivation_valuation_bounds ⟨s, hs⟩) _ hPs
  have e1 := hP _ _ (theta_conjugation_inverse_matrix t) u
  have e2 := hP' _ _ (theta_conjugation_inverse_matrix s) u
  have spe_100 := hP' _ _ transfer_of_algebraic_independent_images.1 u
  have finite_prime_condition_of_max_valuation_diff := hP' _ _ transfer_of_algebraic_independent_images.2.1 u
  rw [d1.2.2.1] at e1
  rw [d2.2.2.1] at e2
  rw [(d2.2.2.2.2.2.2.1 _).1] at spe_100
  rw [(d2.2.2.2.2.2.2.1 _).2] at finite_prime_condition_of_max_valuation_diff
  have key := special_linear_polynomial_derivative_bound.representation_local_section_identity G K₀ (K s) (compare_local_sections (e t) (e' t) (K t).P.N) (compare_local_sections (e s) (e' s) (K s).P.N) (e s) (e' s)
    ((K s).translated_coordinate_estimate (μ s (t - s))) ((K s).section_operator (μ s (t - s))) u c₀ y
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff] at key
  have commutator_of_weight_vector := key.trans (special_linear_polynomial_derivative_bound.exi_109 G h.G2 h.assemble_complex_blocks p1 p2 p1' p2' hX1 _)
  refine (congrArg norm commutator_of_weight_vector).le.trans ?_
  rw [norm_smul, norm_neg, norm_I, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((has_deriv_at_radial_eval _).trans ?_) (norm_nonneg _))
  calc C * _ ≤ C * (ε / C * ‖t - s‖) := mul_le_mul_of_nonneg_left hb hC.le
    _ = ε * ‖t - s‖ := by field_simp

end ProjectiveVarieties_1.centralizes_rational_vector
