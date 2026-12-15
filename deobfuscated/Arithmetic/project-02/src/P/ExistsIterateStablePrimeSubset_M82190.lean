import P.ExistsRingModelOfGaloisRatFunc_M01945
import P.IntermediatePolynomialMatrixBound_M89380
import P.FgAdjoinAndIsTranscendenceBasis_M44677
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100.SignedPairingIdentities

open Module IntermediateFieldIndependence_2 RingExpr IntegralZeroSetBounds Data_1 DynamicalSetting_1 Filter

variable {g s M N : ℕ}

theorem RootEnumerationCertificate.four_point_inequalities (cartan_sum_bracket_generators : RingExpr.EquivariantRadialContraction) (matrix_reduction_of_auxiliary_bounds : adjoint_span_and_even_four_point_bounds) {K : Type} [Field K] (z : RootEnumerationCertificate K g s M) :
    EvenFourPointInequality ⊤ (fun τ => (z.map τ.φ).log_106 τ.v) ∧ EvenFourPointInequality ⊤ (fun τ => (z.map τ.φ).logarithmic_constant_1 τ.v) ∧
      EvenFourPointInequality ⊤ fun τ => (z.map τ.φ).exists_common_coordinate_indexing τ.v := by
  have al := cartan_sum_bracket_generators.alg K ⊤
  have local_congruence_of_intertwining := cartan_sum_bracket_generators.mon K ⊤
  have tr := cartan_sum_bracket_generators.trop K ⊤
  have hw (w) := (matrix_reduction_of_auxiliary_bounds K ⊤).1 s M w z.b z.ξ (fun _ => trivial) fun _ => trivial
  have hc {r : ℕ} (A A' : Matrix (Fin r) (Fin M) K) (x j) : NaturalScalarFamilyCondition ⊤ fun τ => siegel_lattice_integrality (A.map τ.φ) (A'.map τ.φ) x j :=
    al.det _ _ (ParametricMatrix.parametric_matrix_entries _ _ _ (fun _ _ => al.atom _ trivial) fun _ => al.atom _ trivial)
  have hu {r : ℕ} (A : Matrix (Fin r) (Fin M) K) (w x) :
      Mat_100 ⊤ fun τ => bounded_doubled_coordinates τ.v (A.map τ.φ) (wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ w) x :=
    local_congruence_of_intertwining.inv _ (local_congruence_of_intertwining.sup _ _ fun j => local_congruence_of_intertwining.mul _ _ (local_congruence_of_intertwining.atom _ (hc A A x j)) (hw w j))
  exact ⟨tr.neg _ (tr.log _ (cartan_sum_bracket_generators.mat K _ ⊤ _ (fun τ => z.V₁.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 1)).1),
    tr.neg _ (tr.log _ (cartan_sum_bracket_generators.mat K _ ⊤ _ (fun τ => z.V₂.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 2)).1),
    tr.max _ _ tr.zero (tr.neg _ (tr.log _ (local_congruence_of_intertwining.sup _ _ fun a => local_congruence_of_intertwining.mul _ _
      (cartan_sum_bracket_generators.mat K _ ⊤ _ (fun τ => (z.map τ.φ).row.submatrix a id) _ (fun _ _ => al.mul _ _ (al.sub _ _
        (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _)) (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _))) (hc _ _ _ _)) (hw 32)).1
      (local_congruence_of_intertwining.prod _ _ _ fun _ _ => local_congruence_of_intertwining.mul _ _ (local_congruence_of_intertwining.mul _ _ (hu _ _ _) (hu _ _ _)) (hu _ _ _)))))⟩

section Base

variable (k : NormalLevelSubgroup) (h_arg_14089 : trace_bound_valuation_extension_condition) (cartan_sum_bracket_generators : RingExpr.EquivariantRadialContraction) (sp : IntegralZeroSetBounds.EquivariantRadialContraction) (re : Regular_1) (chart_linear_comp_eq_transition : FieldPointFunctor) (reindex_sigma_of_admissible : sta_100)
  {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω} (hB : TrivialPolynomialReduction L t)
  {D : MarkedFrame Ω F g s M} (h : D.PolynomialBranchConditions N)
include k h_arg_14089 cartan_sum_bracket_generators sp re chart_linear_comp_eq_transition reindex_sigma_of_admissible hB h

theorem galois_weight_support_bound (β : AbsoluteValueExtensionPoint L t) : D.exists_integral_matrix_of_real_roots.exists_common_coordinate_indexing (measure_estimate_of_continuous_graph β.1) ≤ delta L D.X β.1 := by
  have hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F := h.prime_matrix_condition_of_siegel_geometry ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  refine max_le (Real.sInf_nonneg ?_) (le_of_forall_pos_le_add fun η hη => ?_)
  · rintro _ ⟨S, M', hm, -, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun γ hγ =>
      ((k.model.coord L Ω F t hB D.X β S M' hm.pre γ).2.2.2 hγ).1.le) zero_le_two
  have := hB.char
  have hu : measure_estimate_of_continuous_graph β.1 (N.factorial : Ω) = 1 := by
    have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
    rw [map_natCast] at this
    simp [coe_real_valuation, this]
  have galois_valuation_estimate {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (f : Fin r → F) (hf : ∀ i, f i ∈ D.X.R w 0) (a : Fin r → Ω) :
      isi_100 (measure_estimate_of_continuous_graph β.1) (derivation_bound_of_polynomial_system D.Q f) (wt (measure_estimate_of_continuous_graph β.1) D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ w) a = frame_valuation D.X w β.1 (∑ i, a i • f i) :=
    (((chart_linear_comp_eq_transition Ω F D.X s D.b h.branch N w M D.Q r f h0 (h.exists_integral_tuple_of_valuation_bound.mono h1) h.eq_zero_of_grid_vanishing hf).2.2 (measure_estimate_of_continuous_graph β.1)).2 (valuation_absolute_value_nonarchimedean _) hu a).symm.trans
      (h_arg_14089 L Ω F t hB D.X β hg s D.b h.branch w h0 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)))
  obtain ⟨r, e, he, hon⟩ := (k.reindex_witness_function L Ω F t hB hg C 32 (by omega)).1.1 β
  obtain rfl : r = dim g 32 := by
    rw [← PeriodPairCorrespondence.linear_independent_smul_generator hon he, ← h.prime_matrix_condition_of_siegel_geometry, hC]
    exact (sp.dim Ω F D.X 32 hg).2.2 (by omega)
  obtain ⟨γ, h0, h1, h2⟩ := reindex_sigma_of_admissible L Ω F t hB hg C β _ e η hη he hon
  rw [witt_homogeneous_certificate.ν] at hon
  rw [hC] at he hon h1 h2
  have hmem (i) : e i ∈ D.X.R (32 : ℕ) 0 := he.le (Submodule.subset_span ⟨i, rfl⟩)
  have h3 : valuation_constant (measure_estimate_of_continuous_graph β.1) (derivation_bound_of_polynomial_system D.Q e) (wt (measure_estimate_of_continuous_graph β.1) D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ 32) = 1 := by
    refine ((cartan_sum_bracket_generators.local_derivation_defect Ω _ _ (measure_estimate_of_continuous_graph β.1) _ _ (valuation_absolute_value_nonarchimedean _) fun j =>
      (h.exists_nonzero_of_weight _ chart_linear_comp_eq_transition (by omega) le_rfl j).imp fun _ h => h.2).2 fun a => ?_).1
    rw [galois_valuation_estimate (by omega) le_rfl e hmem]
    exact (congrArg _ (hon a)).trans (by rw [Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]; rfl)
  have h4 := h.valuation_bound_of_integral_coordinates (measure_estimate_of_continuous_graph β.1) k.has_100 re chart_linear_comp_eq_transition cartan_sum_bracket_generators.exists_complementary_rank_minor (valuation_absolute_value_nonarchimedean _) (fun i => ∑ j, γ i j • e j) fun i => by
    obtain ⟨n, c, q, h5, abv_100⟩ := h2 i
    refine ⟨n, c, q, fun l => ⟨?_, (h5 l).2⟩, abv_100⟩
    obtain ⟨_, ⟨a, ha, a', ha', rfl⟩, c, hc, e⟩ := (h5 l).1
    obtain ⟨a, rfl⟩ := dual_tangent_family_spans h.p ha.1
    obtain ⟨a', rfl⟩ := dual_tangent_family_spans h.p ha'.1
    obtain ⟨c, rfl⟩ := dual_tangent_family_spans h.q hc.1
    exact ⟨a, a', c, (galois_valuation_estimate (by omega) (by omega) _ (Dua_100.pow_mul_mem_of_span_mul_le h.p) a).trans_le ha.2,
      (galois_valuation_estimate (by omega) (by omega) _ (Dua_100.pow_mul_mem_of_span_mul_le h.p) a').trans_le ha'.2,
      (galois_valuation_estimate (by omega) (by omega) _ (Dua_100.pow_mul_mem_of_span_mul_le h.q) c).trans_le hc.2, e⟩
  rw [((chart_linear_comp_eq_transition Ω F D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.exists_integral_tuple_of_valuation_bound h.eq_zero_of_grid_vanishing hmem).2.1 _ γ).1,
    ((cartan_sum_bracket_generators.exists_complementary_rank_minor Ω _ _ (derivation_bound_of_polynomial_system D.Q e)).2 (measure_estimate_of_continuous_graph β.1) _ fun j => (h.local_factor_pos _ chart_linear_comp_eq_transition (by omega) le_rfl j).le).1, h3, mul_one] at h4
  exact (neg_le_neg (Real.log_le_log ((measure_estimate_of_continuous_graph β.1).pos h0) h4)).trans h1

theorem exists_iterate_stable_prime_subset (no : finite_support_field_condition) (exists_witness_of_auxiliary_minor : valued_extension_condition_1) (hermitian_pairing_eq_twice_norm_sq : witt_minpoly_parameter_inequality) (hs : Isn_100 fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.exists_common_coordinate_indexing (measure_estimate_of_continuous_graph β.1)) :
    0 ≤ (4 - 5 * g : ℤ) * mul_volume_ball_le_lintegral_of_circle_average (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.log_106 (measure_estimate_of_continuous_graph β.1)) +
      (g : ℤ) * mul_volume_ball_le_lintegral_of_circle_average (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.logarithmic_constant_1 (measure_estimate_of_continuous_graph β.1)) +
      (0 : ℤ) * mul_volume_ball_le_lintegral_of_circle_average (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.exists_common_coordinate_indexing (measure_estimate_of_continuous_graph β.1)) ∧
    0 ≤ (-(2 * g + 1) : ℤ) * mul_volume_ball_le_lintegral_of_circle_average (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.log_106 (measure_estimate_of_continuous_graph β.1)) +
      (2 * g + 1 : ℤ) * mul_volume_ball_le_lintegral_of_circle_average (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.logarithmic_constant_1 (measure_estimate_of_continuous_graph β.1)) +
      (1 - g : ℤ) * mul_volume_ball_le_lintegral_of_circle_average (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.exists_common_coordinate_indexing (measure_estimate_of_continuous_graph β.1)) := by
  have hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F := h.prime_matrix_condition_of_siegel_geometry ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  have scaled_det_eq_of_mem_span := k.valuation_group_data.mean L Ω t hB
  have neg (ψ : AbsoluteValueExtensionPoint L t → ℝ) (hψ : Isn_100 ψ) : mul_volume_ball_le_lintegral_of_circle_average (fun β => -ψ β) = -mul_volume_ball_le_lintegral_of_circle_average ψ :=
    show mul_volume_ball_le_lintegral_of_circle_average (-ψ) = _ by simpa using scaled_det_eq_of_mem_span.valuation_extension_condition_77.smul (-1) ψ hψ
  obtain ⟨n1, power_growth_estimate_of_le_pow, -⟩ := no L Ω F t hB hg C
  obtain ⟨m1, -, dot_product_singleton_words⟩ := k.intermediate_valuation_condition_26 L Ω F t hB hg C
  obtain ⟨v1, v2⟩ := exists_witness_of_auxiliary_minor L Ω F t hB hg C s N 1 M _ D.b D.Q D.f₁ (hC ▸ h.branch) one_pos (hC ▸ h.exists_integral_tuple_of_valuation_bound.mono (by omega))
    (hC ▸ h.eq_zero_of_grid_vanishing) (hC ▸ h.one) n1 _ fun _ => rfl
  obtain ⟨tez_100, twm_100⟩ := exists_witness_of_auxiliary_minor L Ω F t hB hg C s N 2 M _ D.b D.Q D.f₂ (hC ▸ h.branch) two_pos (hC ▸ h.exists_integral_tuple_of_valuation_bound.mono (by omega))
    (hC ▸ h.eq_zero_of_grid_vanishing) (hC ▸ h.exists_hermitian_quadratic_potential) (k.reindex_witness_function L Ω F t hB hg C 2 le_rfl).1 _ fun _ => rfl
  have e1 : mul_volume_ball_le_lintegral_of_circle_average (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.log_106 (measure_estimate_of_continuous_graph β.1)) = C.la := by
    have := neg _ v1
    rw [v2, neg_neg, Nat.cast_one, power_growth_estimate_of_le_pow, hC] at this
    exact this
  have e2 : mul_volume_ball_le_lintegral_of_circle_average (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.logarithmic_constant_1 (measure_estimate_of_continuous_graph β.1)) = C.la + C.mem_level_three_of_related := by
    have := neg _ tez_100
    rw [twm_100, neg_neg, Nat.cast_ofNat, dot_product_singleton_words 2 le_rfl, hC] at this
    exact this.trans (by push_cast; ring)
  have spe_100 : mul_volume_ball_le_lintegral_of_circle_average (fun β : AbsoluteValueExtensionPoint L t => D.exists_integral_matrix_of_real_roots.exists_common_coordinate_indexing (measure_estimate_of_continuous_graph β.1)) ≤ C.differential_anticommutes_with_action := by
    have s1 : Isn_100 fun β : AbsoluteValueExtensionPoint L t => -D.exists_integral_matrix_of_real_roots.exists_common_coordinate_indexing (measure_estimate_of_continuous_graph β.1) := scaled_det_eq_of_mem_span.map₂ (fun a _ => -a) _ _ (by simp) hs hs
    have := scaled_det_eq_of_mem_span.valuation_extension_condition_77.nonneg _ (scaled_det_eq_of_mem_span.map₂ (fun a b => a + b) _ _ (by simp) m1 s1) fun β => by
      have := galois_weight_support_bound k h_arg_14089 cartan_sum_bracket_generators sp re chart_linear_comp_eq_transition reindex_sigma_of_admissible hB h β
      rw [← hC] at this
      exact sub_nonneg.mpr this
    have h2 := scaled_det_eq_of_mem_span.valuation_extension_condition_77.add _ _ m1 s1
    rw [neg _ hs] at h2
    exact sub_nonneg.mp (this.trans_eq h2)
  have x := hermitian_pairing_eq_twice_norm_sq L Ω F t hB hg C
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast h.two
  have hk : C.differential_anticommutes_with_action = 12 * C.la - C.mem_level_three_of_related := by rw [witt_homogeneous_certificate.mem_level_three_of_related]; ring
  simp only [h.prime_matrix_condition_of_siegel_geometry] at x
  rw [hk] at spe_100
  rw [e1, e2]
  push_cast
  exact ⟨by linarith, by nlinarith⟩

end Base

theorem marked_frame_estimate (cl : Bou_101) (re : Regular_1) (chart_linear_comp_eq_transition : FieldPointFunctor) (transformed_chart_value : ObservableFiltrationHypotheses) (exists_uniform_exponent_for_matrix_coefficients : weighted_coordinate_height_formula) (sp : IntegralZeroSetBounds.EquivariantRadialContraction) (exists_nonarchimedean_approximation : wronskian_product_span_inclusion)
    {K : Type} [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] {D : MarkedFrame base_field K g s M} (h : D.PolynomialBranchConditions N)
    (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) {y : ℝ} (hy : complex_realization_condition g v D.X D.b N y) : y ≤ D.exists_integral_matrix_of_real_roots.exists_common_coordinate_indexing v := by
  have pt {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) {f : Fin r → K} (hf : Dua_100 D.X w f) (x : FiniteIndexStabilizerSubgroup r M) : ∃ c,
      bounded_doubled_coordinates v (derivation_bound_of_polynomial_system D.Q f) (wt v D.exists_integral_matrix_of_real_roots.b D.exists_integral_matrix_of_real_roots.ξ w) x = v c ∧ ∑ i, (c • exists_spanning_families_of_power_bound (derivation_bound_of_polynomial_system D.Q f) x) i • f i ∈ D.X.R w 0 ∧
        ConePolynomialSystem.WittCoordinateLift v D.X D.b N w (∑ i, (c • exists_spanning_families_of_power_bound (derivation_bound_of_polynomial_system D.Q f) x) i • f i) := by
    obtain ⟨c, c1, c2⟩ := local_simple_root_criterion v (derivation_bound_of_polynomial_system D.Q f) (h.exists_nonzero_of_weight v chart_linear_comp_eq_transition h0 h1) x
    refine ⟨c, c1, convex_combination_mem_unit_interval hf _, fun Q hQ => ?_⟩
    by_cases hb : Q.val D.X.x ∈ Set.range D.b
    · obtain ⟨l, hl⟩ := hb
      have : ⨅ l, v (Q.val D.X.x - D.b l) = 0 := le_antisymm
        ((ciInf_le (Set.finite_range _).bddBelow l).trans (by simp [hl])) (Real.iInf_nonneg fun _ => v.nonneg _)
      simp [this, h0.ne']
    · obtain ⟨j, rfl⟩ : Q ∈ Set.range D.Q := h.eq_zero_of_grid_vanishing ▸ ⟨hQ.1, hb, hQ.2⟩
      rw [(h.linear_combination_derivation_bound cl re hf _ j).1.2]
      exact c2 j
  choose c c1 c2 using pt (by omega) (by omega) h.p
  choose c' curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation using pt (by omega) (by omega) h.q
  have h1 : D.exists_integral_matrix_of_real_roots.exi_138 v ≤ (Real.exp y)⁻¹ := by
    refine Real.iSup_le (fun a => ?_) (by positivity)
    have h2 := hy (fun i => (_, _, _)) fun i => ⟨c2 (a i).1, c2 (a i).2.1, integer_ring_criterion_of_saturation (a i).2.2⟩
    have h3 : (derivation_bound_of_polynomial_system D.Q fun i => D.exists_auxiliary_polynomial_degree_bound (c (a i).1 • exists_spanning_families_of_power_bound D.exists_integral_matrix_of_real_roots.B (a i).1) (c (a i).2.1 • exists_spanning_families_of_power_bound D.exists_integral_matrix_of_real_roots.B (a i).2.1)
        (c' (a i).2.2 • exists_spanning_families_of_power_bound D.exists_integral_matrix_of_real_roots.C (a i).2.2)) =
        Matrix.diagonal (fun i => c (a i).1 * c (a i).2.1 * c' (a i).2.2) * D.exists_integral_matrix_of_real_roots.row.submatrix a id := by
      ext i j
      rw [Matrix.diagonal_mul, derivation_bound_of_polynomial_system, Matrix.of_apply, MarkedFrame.trilinear_form_smul]
      exact ((h.generator_row_base_change cl re (a i) j).smul cl _).2
    have h4 := exists_uniform_exponent_for_matrix_coefficients base_field K D.X s D.b h.branch N 32 M D.Q _ _ (by omega) h.exists_integral_tuple_of_valuation_bound h.eq_zero_of_grid_vanishing (fun i => h.derivation_on_valuation_witness re
      (c (a i).1 • exists_spanning_families_of_power_bound D.exists_integral_matrix_of_real_roots.B (a i).1) (c (a i).2.1 • exists_spanning_families_of_power_bound D.exists_integral_matrix_of_real_roots.B (a i).2.1) (c' (a i).2.2 • exists_spanning_families_of_power_bound D.exists_integral_matrix_of_real_roots.C (a i).2.2)) v
    rw [h3] at h4
    replace h4 := h4.trans (((transformed_chart_value base_field _ _ _).2 v _ fun j => (h.local_factor_pos v chart_linear_comp_eq_transition (by omega) le_rfl j).le).1 _)
    rw [← one_div, le_div_iff₀' (Real.exp_pos y)]
    refine le_of_eq_of_le (congrArg _ (Eq.trans ?_ h4.symm)) h2
    rw [Matrix.det_diagonal, map_prod, mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_mul, map_mul, ← c1, ← c1, ← curve_point_vanishing_of_fiber_hypotheses]
    rfl
  have h5 := Real.log_le_log (h.minor_bound_pos v cl re chart_linear_comp_eq_transition transformed_chart_value sp exists_nonarchimedean_approximation wed_100) h1
  rw [Real.log_inv, Real.log_exp] at h5
  exact le_max_of_le_right (by linarith)

end w_arith.ValuedFieldExtensions_5.wit_100.SignedPairingIdentities
