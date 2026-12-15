import P.BoundedComplexityPolynomialLocus_M57617

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.polynomial_differentiation_condition_1.U finite_scale_index.is_adjoint_weight_basis.Int_101 Submodule
open analytic_matrix_data.MatrixNorms (ind_102 base_point_mem_1 completion_limit_of_lie_relations has_deriv_at_linear_exp_action)
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses BoundedCentralizerWitness SubspaceDivisorData)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix quotient_mk_eq_of_eventually_eq)
open NormedSpace (exp)
open scoped N.monodromy_comparison_condition
theorem le_pow_of_le_exponent {W a : ℕ} (t : 2 ≤ W) {i : ℕ} (l : a ≤ i) : a ≤ W ^ i := Nat.lt_two_pow_self.le.trans
  ((Nat.pow_le_pow_left t a).trans (Nat.pow_le_pow_right (by omega) l))
theorem pow_le_pow_of_two_le {W i j : ℕ} (t : 2 ≤ W) (l : i ≤ j) : W ^ i ≤ W ^ j := Nat.pow_le_pow_right (by omega) l
theorem exists_uniform_exponent_for_scaled_adjoint (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (sp : fib_100.tagged_matrix_inverse_separation_condition) (w : adjoint_differential_measure_condition) (h : wronskian_bounded_approximation) {D₀ H₀ : IsHypersurfacePresentation} {t₀ φ₀ h_loc_16503 c₀ q} (Y : ScaledAdjointPair_1 D₀ H₀ t₀ φ₀ h_loc_16503 c₀ q) (tt : t₀ * t₀ = 1)
    (s₀ : valuative_differential_condition D₀) (n : ℕ) : ∃ k, ∀ W D ι l, AffineRelationSystem n W D → bounded_presentation_embedding D₀ D ι W W → IntegralMatrixLift ι l t₀ → ∃ H φ ψ ι',
      LieStructureConstants n (W ^ k) D H l φ ψ (exists_positive_trace_ratio ι *ᵥ c₀) q ∧ φ * ι' = ι * φ₀ ∧ bounded_presentation_embedding H₀ H ι' (W ^ k) (W ^ k) := by
  by_cases h₀ : ∀ ω ∈ matrix_sequence_congruence D₀, ω * t₀ = t₀ * ω
  swap
  · exact ⟨0, fun W D ι l _ b x => (h₀ (x.adjoint_commutator_estimate b s₀)).elim⟩
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨R, z⟩, ⟨M, d₀⟩, ⟨curve_point_vanishing_of_fiber_hypotheses, h⟩, integer_ring_criterion_of_saturation, w⟩ := Int_101.ext s₀ h₀, Int_101.ext s₀ Y.exists_denominator_dual_derivation_basis, Y.bounded_complexity_polynomial_locus, exists_common_matrix_denominator φ₀, exists_theta_wronskian_bound h n, exists_subst_hom_preserving_constant w n
  obtain ⟨i, ist_101, ite_101⟩ : ∃ i : ℕ, (q ≤ i ∧ q⁻¹ ≤ i) ∧ 3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R)) ≤ i :=
    ⟨max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) _, ⟨Nat.ceil_le.1 (by omega), Nat.ceil_le.1 (by omega)⟩, le_max_right _ _⟩
  refine ⟨i * ((3 + (curve_point_vanishing_of_fiber_hypotheses + 1) * (integer_ring_criterion_of_saturation + 1)) * (n * n + n + 1)), fun W D ι l o b xl => ?_⟩
  have t := o.2.2.2
  obtain ⟨⟨l', a1, a2, a3⟩, π, p1, p2, projection_eq_of_bracket_eq_zero⟩ := e1 D ι W W b, e2 D ι W W b
  obtain rfl := IntegralMatrixLift.eq b xl ⟨a1, a2⟩ rfl
  obtain ⟨H, φ, ψ, rfl, f1, d1, sat, hm, frame_residual, prime_degree_bounds_map_cast_int_matrix⟩ := period_domain_galois_compatibility Y tt b xl ⟨p1, p2⟩ count_le_succ_height_mul_pi sp
  obtain ⟨Λ, e, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := exists_uniform_etale_bound Y tt s₀ o.2.1 b xl ⟨p1, p2⟩ f1 hm frame_residual prime_degree_bounds_map_cast_int_matrix
  have u : ∀ c, (W + 2) ^ c ≤ W ^ (3 * c) := add_two_pow_le_pow (b := 0) t le_rfl W.zero_le
  have differential_subsystem_condition : (i : ℚ) ≤ (W ^ i : ℕ) := Nat.cast_le.2 (le_pow_of_le_exponent t le_rfl)
  have dl := matrix_condition_mono a3 ((u _).trans (pow_le_pow_of_two_le (j := i) t (by omega)))
  have dp := matrix_condition_mono (sat _ _ _ projection_eq_of_bracket_eq_zero) ((u _).trans (pow_le_pow_of_two_le (j := i) t (by omega)))
  have differential_system_pairing := matrix_condition_mono (sat _ _ _ (e ▸ det_den_mul_1 b.1 d₀)) (((Nat.mul_le_mul_left W (le_pow_of_le_exponent t le_rfl)).trans_eq (pow_succ' W M).symm).trans
    (pow_le_pow_of_two_le (j := i) t (by omega)))
  have twm_100 := (inv_le_iff_one_le_mul₀ Y.q0).1 (ist_101.2.trans differential_subsystem_condition)
  have adjoint_conjugate_bracket_coordinates : exists_positive_trace_ratio ι *ᵥ c₀ ∈ span ℝ (integral_matrix_candidates D l (W ^ i)) := (span_le (p := comap (exists_positive_trace_ratio ι).mulVecLin (span ℝ (integral_matrix_candidates D l (W ^ i))))).2 (by
    rintro _ ⟨⟨a, rfl⟩, a1, a2⟩
    obtain ⟨k, com_109, shifted_commutator_sandwich_eq_zero, d⟩ := rational_cast_mul_vec_eq b.1
    have a3 := transformed_vector_mem tt b xl a1
    have m := Y.pow_mul_mem_of_span_mul_le base_point_mem_1
    have v := pullback_quadratic_form_eq_dim_mul s₀ o.2.1 b (exists_positive_trace_ratio φ₀ *ᵥ H₀.y₀ + c₀) (projective_line_zero_count a)
    have m' := (matrix_reduction_of_auxiliary_bounds (b.2.2.2.1 _ m.1)).dot_mul_vec_nonneg_of_mem (exists_positive_trace_ratio ι *ᵥ projective_line_zero_count a)
    rw [quadratic_form_eq_neg_dot_product, quadratic_form_eq_neg_dot_product, quadratic_form_of_zero_bracket (v := projective_line_zero_count a) (a1.2 _ m.2)] at v
    change exists_positive_trace_ratio ι *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ∈ span ℝ _
    refine (smul_mem_iff _ (Nat.cast_ne_zero.2 com_109.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(d a).imp fun z e => (congrArg cartier_operator_of_perfect_field e).trans
      ((real_coordinate_scaling _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (lifted_matrix_mul_vec ι _).symm)), smul_mem _ _ a3, ?_⟩)
    refine ((quadratic_form_of_zero_bracket ((smul_mem _ (k : ℝ) a3).2 _ ((trace_ratio_mul_vec_comp xl.1 _).trans (congrArg _ m.2)))).symm.trans (approximate_quadratic_form_smul_diag _ _)).trans_le ?_
    rw [Nat.cast_pow]
    exact (zero_free_polydisc_mul o.exists_rescaled_parameter_bounds (sq_le_pow_add_of_le_pow o.exists_rescaled_parameter_bounds k.cast_nonneg ((Nat.cast_le.2 shifted_commutator_sandwich_eq_zero).trans_eq (pow_one _).symm)) ((le_mul_of_one_le_left m'
      (Nat.one_le_cast.2 (valuation_eq_uniformizer_pow_2 s₀))).trans (v.trans_le ((mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)).trans
      (zero_free_polydisc_mul o.exists_rescaled_parameter_bounds (nat_cast_le_pow_of_le o.1 o.exists_rescaled_parameter_bounds) (nat_cast_le_pow_of_le le_rfl o.exists_rescaled_parameter_bounds) R.cast_nonneg)))) m').trans (pow_le_restrict_scalars o.exists_rescaled_parameter_bounds (by omega))) z
  replace o := o.mono (Nat.le_self_pow (by omega : i ≠ 0) W)
  replace differential_subsystem_condition := ist_101.1.trans differential_subsystem_condition
  rw [pow_mul]
  generalize W ^ i = W at o differential_subsystem_condition dl dp differential_system_pairing twm_100 adjoint_conjugate_bracket_coordinates
  obtain ⟨x, m, exists_rational_intertwiner_of_weight_vanishing⟩ := h W D l _ o Λ.i dl (ScaledAdjointPair_1.pow_mul_mem_of_span_mul_le Λ base_point_mem_1)
  obtain ⟨P, B⟩ := w D _ x (o.mono (Nat.le_self_pow curve_point_vanishing_of_fiber_hypotheses.succ_ne_zero W)) exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨y, m', rfl⟩ := ScaledAdjointPair_1.lie_bracket_intertwining Λ m.1 m.2
  obtain ⟨k, com_109, exi_145⟩ := ScaledAdjointPair_1.exi_145 Λ dp twm_100 m'
  have tez_100 := Nat.le_self_pow (by omega : 3 + (curve_point_vanishing_of_fiber_hypotheses + 1) * (integer_ring_criterion_of_saturation + 1) ≠ 0) W
  have hn : H.n ≤ n := (Λ.S.hom.2.1.ge.trans (rank_le_height _)).trans o.1
  have bounded_polynomial_projection := (scaled_ball_mean_le_integral hn (o.2.2.2.trans tez_100) m' fun u _ => by
    rw [Nat.cast_pow, pow_add, pow_mul, ← Nat.cast_pow W (curve_point_vanishing_of_fiber_hypotheses + 1), ← smul_mem_iff _ com_109, ← ScaledAdjointPair_1.intertwine_and_conjugate_hom Λ u]
    exact span_mono (Set.image_subset_iff.2 fun v a => by exact exi_145 _ v a) (apply_mem_span_image_of_mem_span (k • (exists_positive_trace_ratio ψ).mulVecLin)
      (span_height_vectors_eq_top B (mem_top (x := exists_positive_trace_ratio φ *ᵥ u))))).trans
    (Nat.cast_le.2 (pow_le_pow_of_two_le (o.2.2.2.trans tez_100) (Nat.le_succ _)))
  replace tez_100 := tez_100.trans (Nat.le_self_pow (n * n + n).succ_ne_zero _)
  rw [pow_mul]
  exact ⟨H, φ, ψ, _, ⟨Λ, o.mono tez_100, ⟨hn, Λ.S.hom.1, bounded_polynomial_projection, o.2.2.2.trans tez_100⟩, d1, sat _ _, matrix_condition_mono dp tez_100, matrix_condition_mono dl tez_100,
    differential_subsystem_condition.trans (Nat.cast_le.2 tez_100), twm_100.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 tez_100) Y.q0.le), candidate_span_mono tez_100 adjoint_conjugate_bracket_coordinates⟩, e,
    eval_eq_zero_of_aeval_eq_zero_of_indep _ _ (matrix_condition_mono differential_system_pairing tez_100) bounded_polynomial_projection⟩
theorem bounded_embedding_mul_1 {D₀ D : IsHypersurfacePresentation} {ι α} {N X B W : ℕ} (b : bounded_presentation_embedding D₀ D ι N X) (a : D.OrderedFamilyIso D α) (c : ∀ ω ∈ matrix_sequence_congruence D, ω * α = α * ω) (d : rational_matrix_bound_2 B α)
    (l : B * N ≤ W) (l' : X ≤ W) : bounded_presentation_embedding D₀ D (α * ι) W W := ⟨matrix_condition_mono (det_den_mul_1 d b.1) l,
  exi_111.2 fun u v e => exi_111.1 b.2.1 (exi_111.1 a.1 (by simpa only [mulVec_mulVec] using e)), fun x => by
    rw [Matrix.mul_assoc, b.2.2.1, ← Matrix.mul_assoc, a.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
  fun y m => ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (matrix_transform_mul_1 α ι).symm) ▸ a.2.2.2 _ (b.2.2.2.1 y m) :),
  b.2.2.2.2.1.trans (Nat.cast_le.2 l'), fun v _ => by
    rw [← one_mulVec v, ← ordered_iso_mul_inv a, ← mulVec_mulVec]
    refine mem_comap.1 (gen b (P := comap α.mulVecLin _) (fun ω w x => ?_) (α⁻¹ *ᵥ v))
    exact mem_comap.2 (subset_span ⟨ω, x, w, by simp only [mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, c ω w]⟩)⟩
theorem differential_integral_condition_of_trace (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (sp : fib_100.tagged_matrix_inverse_separation_condition) (w : adjoint_differential_measure_condition) (z : power_series_evaluation_valuation_condition) (cn : intermediate_field_valuation_extension_property) (h : wronskian_bounded_approximation) : integral_differential_condition_3 := fun D₀ t₀ H₀ φ₀ c₀ s₀ i₀ tt S n => by
  obtain ⟨q, q0, k⟩ := S.scaled_mul_mem_filtration
  have Y : ScaledAdjointPair_1 D₀ H₀ t₀ φ₀ ((q • scaled_mul_mem_filtration H₀.L ℚ)⁻¹ * (φ₀ᵀ * scaled_mul_mem_filtration D₀.L ℚ)) c₀ q := ⟨S, i₀, q0, k, mul_nonsing_inv_cancel_left _ _ (by
    rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ q0.ne') (killing_det_ne_zero H₀.mem)).isUnit)⟩
  obtain ⟨⟨c1, a⟩, ⟨c2, b⟩, curve_point_vanishing_of_fiber_hypotheses, c⟩ := exists_uniform_exponent_for_scaled_adjoint count_le_succ_height_mul_pi sp w h Y tt s₀ n, exists_common_coordinate_indexing w h cn n, exists_nonzero_specialization_factor w z n
  refine ⟨(2 * c1 + 1) * (c2 + curve_point_vanishing_of_fiber_hypotheses + 1), q, fun D ι X t B α l s o e x i f => ?_⟩
  have g := fixes_vectors_of_stabilizer i.2.1
  have t2 := Nat.le_self_pow two_ne_zero (X + B + 2)
  have e' := bounded_embedding_mul_1 (W := (X + B + 2) ^ 2) e i.1 g i.2.2 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have xl : IntegralMatrixLift (α * ι) l t₀ := ⟨by rw [← Matrix.mul_assoc, f, Matrix.mul_assoc, (x 0).1, Matrix.mul_assoc], fun ω v =>
    (exists_adjoin_coeffs_of_valuation_cover.1 i.1.1).mul_right_cancel (by
      rw [mul_assoc, f, ← mul_assoc, g ω v, mul_assoc, (x 0).2 ω v, ← mul_assoc, ← f, mul_assoc, mul_assoc, g ω v])⟩
  obtain ⟨H, φ, ψ, ι', I, p, r⟩ := a _ D _ l ⟨o, s, e'.2.2.2.2.1, by omega⟩ e' xl
  rw [← pow_mul] at I r
  have u : ∀ V T, X + B + 2 ≤ V → T ≤ V → (X + B + 2) ^ (2 * c1) ≤ V ^ (2 * c1 + 1) ∧ T ≤ V ^ (2 * c1 + 1) ∧
      ∀ j ≤ c2 + curve_point_vanishing_of_fiber_hypotheses + 1, (V ^ (2 * c1 + 1)) ^ j ≤ V ^ ((2 * c1 + 1) * (c2 + curve_point_vanishing_of_fiber_hypotheses + 1)) := fun V T v v' =>
    ⟨(Nat.pow_le_pow_left v _).trans (pow_le_pow_of_two_le (by omega) (by omega)), v'.trans (Nat.le_self_pow (by omega) V), fun j l =>
      (pow_mul _ _ _).ge.trans (pow_le_pow_of_two_le (by omega) (Nat.mul_le_mul_left _ l))⟩
  have u0 := (u _ _ le_rfl le_rfl).1.trans ((pow_one _).ge.trans ((u _ _ le_rfl le_rfl).2.2 1 (by omega)))
  refine ⟨H, φ, ι', I.L.S, I.d1, p, ⟨matrix_condition_mono r.1 u0, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1.trans (Nat.cast_le.2 u0), r.2.2.2.2.2⟩,
    I.L.k, I.L.i, (involution_and_ordered_iso Y tt e' xl).1, matrix_condition_mono I.dl u0, fun Γ V v => ?_, fun y m T => ?_⟩
  · obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := u (X + V + B + 2) V (by omega) (by omega)
    obtain ⟨Γ', v', k⟩ := b _ D H l φ ψ _ q Γ (I.mono u1) ⟨v.1, v.2.1, v.2.2.trans mem_subfield_of_algebraic_sequence⟩
    exact ⟨Γ', ⟨v'.1, v'.2.1, v'.2.2.trans (triple_sub_one_mul_eq_zero _ (by omega))⟩, fun γ m e => (I.exists_residue_specialization (v.1 m) e).imp fun _ a =>
      ⟨a.2, (arithmetic_action_block_formula _ _).trans (I.sub_one_annihilates_and_commutes_ad (v.1 m) e)⟩, k⟩
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := u (X + B + T + 2) T (by omega) (by omega)
  exact (c _ D H l φ ψ _ q (I.mono u1) y m).imp (fun a s => germ_bound_of_dvd (a (germ_bound_of_dvd s mem_subfield_of_algebraic_sequence)) (triple_sub_one_mul_eq_zero _ (by omega)))
    fun a s => germ_bound_of_dvd (a (germ_bound_of_dvd s mem_subfield_of_algebraic_sequence)) (triple_sub_one_mul_eq_zero _ (by omega))

end finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
