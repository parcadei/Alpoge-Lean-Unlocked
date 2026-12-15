import P.ExistsUniversalSupportPolynomial_M78183
import P.ExistsComplexAutomorphismExtending_M52192

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.AnalyticFieldExtensions
open Filter Topology Matrix Complex SiegelGeometry is_admissible_matrix.galois_equivariant_correspondence_growth NumberField SiegelGeometry.weighted_degree_sequence_condition.I
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison act_on_analytic_coordinates weight_submonoid BlockNormalFormConditions)
open SiegelGeometry.scalar_extension_condition_1 (divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (finite_witness_condition has_normalized_inverse_data complex_coordinate_bound bounded_weighted_family_estimate rename_option_variables complexify_polynomial_1 Pol_100)
open SiegelGeometry.weighted_degree_sequence_condition.R (sym_of_symmetric)
variable {g r M m n : ℕ}

theorem log_height_le_finrank_mul {k κ : Type} [Field k] [NumberField k] [Fintype κ] {x : κ → k} {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ ∀ φ : k →+* ℂ, ‖φ (x i)‖ ≤ Real.exp η) :
    Height.logHeight x ≤ Module.finrank ℚ k * η := by
  obtain rfl | x0 := eq_or_ne x 0
  · rw [Height.logHeight_zero]; positivity
  have : Nonempty κ := ⟨(Function.ne_iff.1 x0).choose⟩
  rw [Height.logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (Height.mulHeight_pos _),
    NumberField.mulHeight_eq x0, Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have f := finprod_induction (f := fun v : FinitePlace k => ⨆ i, v (x i)) (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
    ⟨zero_le_one, le_rfl⟩ (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) fun v =>
    ⟨Real.iSup_nonneg fun i => apply_nonneg v _, ciSup_le fun i => by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one k v.maximalIdeal ⟨_, (h i).1⟩⟩
  have a : ∀ v : InfinitePlace k, 0 ≤ ⨆ i, v (x i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (a v) _) f.2).trans
    (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (a v) _) fun v _ => pow_le_pow_left₀ (a v) (ciSup_le fun i => ?_) _)
  rw [← InfinitePlace.norm_embedding_eq]
  exact (h i).2 v.embedding

theorem lie_factor_iso_scale (X : ℕ) : (2 : ℝ) ^ X ≤ Real.exp X := by
  rw [← mul_one (X : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X

theorem normalized_inverse_data_mul_2 {a b c R : Type} [Fintype b] [SeminormedRing R] {A : Matrix a b R} {B : Matrix b c R} {x y : ℝ}
    (h : has_normalized_inverse_data x A) (h' : has_normalized_inverse_data y B) : has_normalized_inverse_data (Fintype.card b * (x * y)) (A * B) := fun i j =>
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i l) (h' l j) (norm_nonneg _) ((norm_nonneg _).trans (h i l)))).trans_eq (nsmul_eq_mul _ _))

theorem normalized_inverse_symplectic_matrix (R : Type) [NormedField R] : has_normalized_inverse_data 1 (J (Fin g) R) := by
  rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite norm] <;> split_ifs <;> simp

theorem normalized_inverse_of_entry_bounds (number_field_polynomial_data_2 : upper_half_plane_action_laws) : ∃ K : ℕ, ∀ (T : WittCoordinateLift (g + r)) (c P : ℝ), period_matrix_bound_3 c T → 1 ≤ P → has_normalized_inverse_data P (complex_of_rooted_direction_system (local_component_lifting T)) →
    (∀ i j, |(is_semisimple_ad_of_commuting T i j).im| ≤ P) → has_normalized_inverse_data (K * P) (transfer_invariant_valuation_predicate T) := by
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (power_series_order_ideal g) = q := ⟨_, rfl⟩
  refine ⟨q ^ 3 + q ^ 2 + q + 4, fun T c P h scaled_corrections_mem_valuation_subring h1 h2 => ?_⟩
  have v : has_normalized_inverse_data 1 (elliptic_quotient_parameter T) := h.2.2.1
  have w := normalized_inverse_data_mul_2 h1 v
  have x : has_normalized_inverse_data (1 + Fintype.card (power_series_order_ideal g) * (P * 1)) (I • exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [exists_nonzero_twisted_power_sum] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := normalized_inverse_data_mul_2 (A := _ᵀ) (fun i j => x j i) (normalized_inverse_symplectic_matrix ℂ)
  have y := normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (A := _ᵀ) (fun i j => w j i) (normalized_inverse_symplectic_matrix ℝ)) v
  have y' := normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (A := _ᵀ) (fun i j => v j i) (normalized_inverse_symplectic_matrix ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left scaled_corrections_mem_valuation_subring q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans scaled_corrections_mem_valuation_subring)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans scaled_corrections_mem_valuation_subring)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : IteratedIdealBounds r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(number_field_polynomial_data_2 g r T h.1).2.2.1]
  intro i j
  rw [bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_apply]
  generalize (spe_100 g r).symm i = a, (spe_100 g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem exists_nonzero_frame_coordinate_1 {I : ExtendedLieSubalgebraData g r M m} {c₀ T T'} {s : Fin m → ℂ} (h : EtaleSolution I c₀ T T' s) (j) : cond j T' T ∈ theta_coordinate_value_pow_four_transform g r ∧
    is_admissible_matrix.co M (cond j T' T) (none, c₀) ≠ 0 ∧ F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) (cond j T' T) = s ∘ cond j I.u' I.u :=
  j.rec ⟨h.1, h.2.2.1, funext fun c => (h.2.2.2.2.2 c).1.symm⟩
    ⟨h.2.1, h.2.2.2.1, funext fun c => (h.2.2.2.2.2 c).2.symm⟩

theorem exists_uniform_integral_span_bound (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (level_subgroup_of_matrix_and_polynomial : finite_place_chordal_distance_properties.level_subgroup) (polynomial_bound_of_joint_filtration : finite_place_chordal_distance_properties.bounded_integral_relation_of_rational) (f2 : MatrixSubmoduleGeometry.joint_observable_filtration) (c1 : MatrixSubmoduleGeometry.exists_dvd_of_box_dimension) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws)
    (card_budget_le : analytic_continuation_condition_4) (evr_100 : vector_submodule_of_matrix) {c 𝒯} (g_of_lefschetz_and_symmetric_operators : Num_100 g M c 𝒯) (b : ThetaMonodromyCriterion g r M 𝒯) (lc : level_condition_1 (g + g) M) :
    ∃ C e : ℕ, ∀ (I : ExtendedLieSubalgebraData g r M m) c₀ T T' (s : Fin m → ℂ) (k : Equ_100) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      EtaleSolution I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) → C * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_bound T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : GermExpressionBound (g + r), laurent_series_compatible α ∧ has_normalized_inverse_data P (transfer_invariant_valuation_predicate (arithmeticAction_1 α.1 (cond j T' T))) := by
  obtain ⟨C1, H1⟩ := polynomial_bound_of_joint_filtration g M c 𝒯 g_of_lefschetz_and_symmetric_operators.base g_of_lefschetz_and_symmetric_operators.red.1
  obtain ⟨h_arg_12741, h1⟩ := exists_nat_ge C1
  obtain ⟨card_common_zeros_le_of_not_dvd, H2⟩ := scaled_span_pow_mul_mem b g_of_lefschetz_and_symmetric_operators.base.card
  obtain ⟨K, siegel_uniformization_of_galois_compatibility⟩ := normalized_inverse_of_entry_bounds (g := g) (r := r) number_field_polynomial_data_2
  obtain ⟨e, lattice_hermite_polynomial⟩ := lc (r + r)
  obtain ⟨π₁, π₂, hπ, -⟩ := (evr_100 g r).2 g r M
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (is_admissible_complex_matrix (g + g) (r + r) M × is_admissible_complex_matrix (g + g) (r + r) M) = q := ⟨_, rfl⟩
  refine ⟨K * (h_arg_12741 + card_common_zeros_le_of_not_dvd + 1) + (2 * q + 2), e, fun I c₀ T T' s k _ D η P h padic_field_derivation hη hs hP => ?_⟩
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have commuting_span_involution_bound : ∀ j c, is_admissible_matrix.co M (cond j T' T) c = is_admissible_matrix.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (exists_nonzero_frame_coordinate_1 h j).2.2 c, F.exists_intermediate_field_with_indep_generators, ← mul_assoc,
        div_mul_cancel₀ _ padic_field_derivation, mul_div_cancel₀ _ (exists_nonzero_frame_coordinate_1 h j).2.1]
  have n0 := fun j => div_ne_zero (exists_nonzero_frame_coordinate_1 h j).2.1 padic_field_derivation
  have decode_assignment := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have inverse_matrix_relations : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : is_admissible_complex_matrix (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := MatrixSubmoduleGeometry.exists_complex_automorphism_extending c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := lattice_hermite_polynomial (polynomial_sum_bound T T') k (fun i => a i.1 / a i.2) ⟨((card_budget_le g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, is_admissible_matrix.co M (polynomial_sum_bound T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (commuting_span_involution_bound false _) (commuting_span_involution_bound true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [definable_coordinate_bounds, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (log_height_le_finrank_mul (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, power_growth_estimate_of_le_pow.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (h_arg_12741 + card_common_zeros_le_of_not_dvd + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := exists_nonzero_frame_coordinate_1 h j
    replace commuting_span_involution_bound := commuting_span_involution_bound j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 commuting_span_involution_bound n0
    have nu : ∀ c, number_field_evaluation_estimate M (local_component_lifting T₀) c = _ := fun c => (((evr_100 g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (commuting_span_involution_bound _)
    obtain ⟨α, a1, a2⟩ := (ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c g_of_lefschetz_and_symmetric_operators.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, le_one_sub_inv_mul⟩ := exists_lift_of_arithmetic_action exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply a1 t1
    obtain ⟨ist_101, ite_101⟩ := (level_subgroup_of_matrix_and_polynomial g γ (local_component_lifting T₀)).2 M c 𝒯 k g_of_lefschetz_and_symmetric_operators.base g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : galois_equivariant_correspondence_growth.dou_100 M ∈ k), fun c c' => by
      rw [tangent_minor_cross_identity, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have evr_100 := H1 _ k η (a3 ▸ a2.2.1) ist_101 (ite_101 η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have blm_100 := H2 T₀ t1 (is_admissible_matrix.co M T₀ · ≠ 0) E inverse_matrix_relations ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [commuting_span_involution_bound c, commuting_span_involution_bound c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (commuting_span_involution_bound c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at evr_100
    have := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans inverse_matrix_relations)
    have : 0 ≤ h_arg_12741 * E := by positivity
    have : 0 ≤ card_common_zeros_le_of_not_dvd * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (siegel_uniformization_of_galois_compatibility _ c ((h_arg_12741 + card_common_zeros_le_of_not_dvd + 1) * E) a2 (by linarith) (fun i j => (evr_100 i j).trans (by linarith))
      (fun i j => le_one_sub_inv_mul i j ▸ (blm_100 i j).trans (by linarith)) x y).trans (by linarith)⟩

section
variable {L : Type} [Field L] [CharZero L] {C X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L} {ξ : Fin m → L}
  {ev : divisor_section_space_1 T →+* ℂ} {I : ExtendedLieSubalgebraData g r M m} {t : coordinate_transform_condition g r M}

theorem exists_equivariant_coordinate_algebra_1 [IsAlgClosed L] (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (h3 : scalar_extension_condition_1.binary_cubic_covariant) (MonomialPhaseOperator : ProjectiveImageCriterion S X Z T ξ ev N) (φ : divisor_section_space_1 T →+* ℂ) {W : ℝ}
    (hW : 0 ≤ W) (h : complex_coordinate_bound W (bounded_weighted_family_estimate fun i => val φ (T i))) : ∃ (k : Equ_100) (D : ℂ), FiniteDimensional ℚ k ∧
      Module.finrank ℚ k ≤ X ^ m ∧ D ≠ 0 ∧ ∀ i, val φ (ξ i) ∈ k ∧ D * val φ (ξ i) ∈ k ∧ IsIntegral ℤ (D * val φ (ξ i)) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * val φ (ξ i))‖ ≤ Real.exp (X + 2 * (X * W)) := by
  obtain ⟨q, a, q0, bracket_quadratic_form_le, ha⟩ := h
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by rw [← (ha _).2]; simp [bounded_weighted_family_estimate]
  have wed_100 : ∀ i, val φ (N * ξ i) = N * val φ (ξ i) := fun i => by
    rw [scalar_extension_condition_1.residue_congr_mul φ (natCast_mem _ N) (coordinate_mem_divisor_section_space MonomialPhaseOperator i), scalar_extension_condition_1.val_nat_cast]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * val φ (ξ i))) ∧
      (minpoly ℚ ((q : ℂ) ^ X * (N * val φ (ξ i)))).natDegree ≤ X := fun i => by
    obtain ⟨P, a1, a2, a3, le_one_sub_inv_mul⟩ := h3 _ L T MonomialPhaseOperator.basis _ (MonomialPhaseOperator.hs i).1
    have iterate_two_pow_le_ack := weighted_degree_sequence_condition.R.eval_eq_zero_of_specialization φ (MonomialPhaseOperator.hs i).matrix_relation_of_mem (P := P) (by
      rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
    simp only [hT, wed_100] at iterate_two_pow_le_ack
    have := number_field_prime_condition_16.specialized_polynomial_root_bound a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (le_one_sub_inv_mul _ _ (one_le_pow₀ one_le_two) (MonomialPhaseOperator.hs i) k)).1) _ iterate_two_pow_le_ack
    exact ⟨this.1, this.2.trans (a2 ▸ weighted_degree_sequence_condition.R.finite_conjugates_of_integral_tuple MonomialPhaseOperator i)⟩
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := number_field_prime_condition_16.eventually_bounded_projective_degree _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast MonomialPhaseOperator.pos.ne')
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  refine ⟨k, _, shifted_commutator_sandwich_eq_zero, by simpa using mul_106, s0, fun i => ⟨?_, ?_⟩⟩
  · have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  rw [mul_assoc]
  refine ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
  have sum_mul_map_sub_sum : ∀ x ∈ divisor_section_space_1 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
    rw [scalar_extension_condition_1.val_of_cross_mul _ hx, scalar_extension_condition_1.val_of_cross_mul _ hx]; rfl
  have evr_100 := (MonomialPhaseOperator.hs i).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
    rw [sum_mul_map_sub_sum _ (scalar_extension_condition_1.coordinate_mem_generated T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
    exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
  rw [sum_mul_map_sub_sum _ (MonomialPhaseOperator.hs _).matrix_relation_of_mem, wed_100] at evr_100
  have blm_100 := lie_factor_iso_scale X
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
    Real.exp_add, Real.exp_nat_mul, mul_comm]
  exact mul_le_mul (evr_100.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

omit [CharZero L] in
theorem realization_map_val (h : Is I C X ξ t) (a1 : ∀ i, ξ i ∈ divisor_section_space_1 T) (φ : divisor_section_space_1 T →+* ℂ) : Is I C X (fun i => val φ (ξ i)) t := by
  lift ξ to Fin m → divisor_section_space_1 T using a1
  have K : ∀ a b : divisor_section_space_1 T, (a : L) = b → φ a = φ b := fun a b e => congrArg φ (Subtype.ext e)
  simp only [scalar_extension_condition_1.val_eq_hom]
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨q, h1, h2, h3, h4⟩ := h
    exact ⟨q, by simpa using K (ξ I.χ * ∏ c ∈ U, ξ (I.u c)) 1 (by push_cast; exact h1),
      by simpa using K (ξ I.χ' * ∏ c ∈ U, ξ (I.u' c)) 1 (by push_cast; exact h2), by simpa using K _ (_ - _) h3,
      fun c => by simpa using K (_ - _) (_ * _) (h4 c)⟩
  · obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, h1, h2, h3, h4, q⟩ := h
    exact ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, K _ _ h1, fun c => K _ _ (h2 c), fun c hc => (K _ 0 (h3 c hc)).trans (map_zero φ), fun c hc =>
      ⟨(map_pow φ _ _).symm.trans ((K _ _ (by exact (h4 c hc).1)).trans ((map_mul φ _ _).trans
        (congrArg (· * _) (map_pow φ _ _)))), by simpa using K (ξ _ * ξ _) 1 (h4 c hc).2⟩, q⟩

theorem mab_100 (D : IsHypersurfacePresentation I C t S X Z T ξ ev N) (J : MvPolynomial (Fin (n + 1)) ℤ) : ∃ A : ℝ, ∀ p ∈ weighted_degree_sequence_condition.I.TorusCoordinateRealization T ξ,
    MvPolynomial.eval p.1 (complexify_polynomial_1 (rename_option_variables J)) ≠ 0 → Is I C X p.2 t ∧ p.2 I.z ≠ 0 ∧ ∀ R, 1 ≤ R → ‖p.1‖ ≤ Real.exp R →
      (∀ i, ‖p.2 i‖ ≤ Real.exp (2 * X * R)) ∧
        (Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (complexify_polynomial_1 (rename_option_variables J))‖ → |Real.log ‖p.2 I.z‖| ≤ A * R) := by
  obtain ⟨Y, hY⟩ := (eventually_closed_projective_embedding_1 J).exists
  obtain ⟨Q, hQ, e⟩ := D.div
  have a1 := coordinate_mem_divisor_section_space D.mod
  refine ⟨2 * X + X * (2 * X) + 2 * Y + 1, ?_⟩
  rintro ⟨_, s⟩ ⟨φ, rfl, h2⟩ h
  obtain rfl : s = _ := funext h2
  rw [eval_rename_option_variables, map_mul, MvPolynomial.aeval_X, e, scalar_extension_condition_1.residue_congr_mul φ (a1 _) (scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ a1 Q), scalar_extension_condition_1.place_aeval φ a1] at h ⊢
  have z := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  refine ⟨realization_map_val D.ty a1 φ, z, fun R hR hw => ?_⟩
  have k : ∀ {x y : ℝ} (a : ℕ), x ≤ 2 ^ a * Real.exp y ^ a → x ≤ Real.exp (a * R + a * y) := fun a h => h.trans (by
    rw [Real.exp_add, Real.exp_nat_mul _ a, Real.exp_nat_mul _ a]
    gcongr
    linarith [Real.add_one_le_exp R])
  have local_pair_relation := zero_le_one.trans hR
  have t1 : ∀ i, ‖val φ (T i)‖ ≤ Real.exp R := fun i => le_trans (by
    simpa [bounded_weighted_family_estimate] using norm_le_pi_norm (bounded_weighted_family_estimate fun i => val φ (T i)) (finSuccEquiv n i)) hw
  have t2 : ∀ i, ‖val φ (ξ i)‖ ≤ Real.exp (2 * X * R) := fun i =>
    (k X (norm_val_le_pow_mul_pow D.mod φ (Real.one_le_exp local_pair_relation) t1 i)).trans_eq (by ring_nf)
  refine ⟨t2, fun h' => ?_⟩
  rw [norm_mul, norm_mul] at h'
  replace h' := h'.trans (mul_le_mul (mul_le_mul_of_nonneg_left (k X (hQ _ _ (Real.one_le_exp (by positivity)) t2))
    (norm_nonneg _)) (k Y (hY _ _ (Real.one_le_exp local_pair_relation) t1)) (norm_nonneg _) (by positivity))
  rw [← Real.exp_log (norm_pos_iff.2 z), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h'
  have := (Real.log_le_iff_le_exp (norm_pos_iff.2 z)).2 (t2 _)
  have : 0 ≤ X * R := by positivity
  have : 0 ≤ X * (X * R) := by positivity
  have : 0 ≤ Y * R := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

theorem exists_finite_quotient_detecting_level (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : GermExpressionBound G →* R),
    ∀ γ, f γ = 1 → congruent_at_prime 32 γ.1 1 :=
  ⟨_, _, inferInstance, (number_field_prime_condition_16.lie_representation_of_adjoint_generation 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype, fun _ h =>
    number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 (h.trans (map_one _).symm)⟩

theorem flat_bound_of_surjective_tests (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (ci : holds_for_admissible_forms.analytic_local_inverse_criterion) (c2 : holds_for_admissible_forms.automorphic_period_and_dual_lattice_laws) (dot_product_singleton_words : matrix_translation_half_bound)
    (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (card_budget_le : analytic_continuation_condition_4) (evr_100 : vector_submodule_of_matrix) {𝒯} (b : ThetaMonodromyCriterion g r M 𝒯) {R : Type} [Monoid R] [Fintype R]
    {f : GermExpressionBound (configuration_permutation_subgroup g r) →* R} (hf : ∀ γ, f γ = 1 → congruent_at_prime 32 γ.1 1) {X a : ℕ} {I : ExtendedLieSubalgebraData g r M m} {c₀ h}
    {Q : BlockNormalFormConditions (Option (Fin n)) (Fin m)} {𝒟} (eva_104 : Q.h = h ^ (a + 1)) (definable_exists_finite_coefficient_data : ∀ k, (Q.P k).natDegree ≤ X) (B : GaloisRigidEquations Q 𝒟)
    (hD : ∀ p ∈ 𝒟, MvPolynomial.eval p.1 h ≠ 0 → ∃ T T', EtaleSolution I c₀ T T' p.2) {w s T T'} (h0 : (w, s) ∈ 𝒟)
    (h1 : MvPolynomial.eval w h ≠ 0) (h2 : EtaleSolution I c₀ T T' s) : ∃ (𝒮 : Set (TM g r n m)) (Γ : Subgroup (GermExpressionBound (configuration_permutation_subgroup g r)))
      (ρ : Bool → Γ →* GermExpressionBound (g + r)),
      holds_for_admissible_forms.InvariantPrincipalOpenData h 𝒮 Γ ∧ IsConnected 𝒮 ∧ weighted_degree_sequence_condition.bounded_orbit_condition (X ^ m * Fintype.card R : ℕ) 𝒮 Γ ∧
      (∀ γ : Γ, γ.1.1 = sum_root_multiplicity_eq_degree (ρ false γ).1 (ρ true γ).1 ∧ congruent_at_prime 4 γ.1.1 1 ∧ ∀ j, RationalBoxApproximation M (ρ j γ)) ∧
      (∀ p ∈ 𝒮, (p.1, p.2.2) ∈ 𝒟 ∧ sym p.2.1 = polynomial_sum_bound (affine_row_derivative false p.2.1) (affine_row_derivative true p.2.1) ∧
        EtaleSolution I c₀ (affine_row_derivative false p.2.1) (affine_row_derivative true p.2.1) p.2.2) ∧
      ∃ p ∈ 𝒮, p.1 = w ∧ affine_row_derivative false p.2.1 = T ∧ affine_row_derivative true p.2.1 = T' ∧ p.2.2 = s := by
  obtain ⟨φ, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := homogeneous_span_bound_of_nullstellensatz exists_square_decomposition_of_quartic deriv_eq_sub_base_value dot_product_singleton_words ad_cube_apply_eq_ad_apply card_budget_le fun γ h => ((b.mem γ).1 h).1
  have on : ∀ {T T' s}, EtaleSolution I c₀ T T' s → ∀ j, power_series_evaluation_condition {v | sym v ∈ theta_coordinate_value_pow_four_transform g r} (fun v => is_admissible_matrix.co M (sym v)) (none, c₀)
      (scalar_tower_polynomial_comparison (cond j T' T)) (s ∘ cond j I.u' I.u) := fun h j => by
    have := exists_nonzero_frame_coordinate_1 h j
    rwa [← sym_of_symmetric this.1.1] at this
  obtain ⟨c, tr⟩ := exists_ring_model_of_galois_rat_func (exists_universal_support_polynomial exists_square_decomposition_of_quartic deriv_eq_sub_base_value tensor_valuation_bound dot_product_singleton_words ad_cube_apply_eq_ad_apply evr_100 b) c0 ci h_le_2310 B eva_104 analytic_at_paired_vector_map (π := fun v j => scalar_tower_polynomial_comparison (affine_row_derivative j v))
    (continuous_pi fun j => symmetric_submatrix_comparison _) (fun v => funext fun j => by rw [affine_row_derivative_eq_sym deriv_eq_sub_base_value, ((deriv_eq_sub_base_value _).2.1 _).1]) φ map_ring_bifiltration_exp_mul_exp
    (u := fun j => cond j I.u' I.u) fun p hp h j => (hD p hp h).elim fun _ h => h.elim fun _ h => ⟨_, on h j⟩
  have p0 : (w, mul_vec_mem_ideal fun j => scalar_tower_polynomial_comparison (cond j T' T), s) ∈ paired_coordinate_locus_1 _ _ _ mul_vec_mem_ideal h 𝒟 fun j => cond j I.u' I.u :=
    ⟨h1, h0, _, rfl, on h2⟩
  obtain ⟨Γ, g1, g2, lift_compatibility_of_intertwining⟩ := mat_100 c2 h_le_2310 c tr f (N := X ^ m) (fun w => (integral_coordinate_specialization Q definable_exists_finite_coefficient_data w).imp fun F h =>
      ⟨by simpa using h.1, fun q hq => h.2 (by rw [eva_104, map_pow]; exact pow_ne_zero _ hq.1) _ (B.root _ hq.2.1)⟩) p0
  obtain ⟨l, hl⟩ : ∃ l : Γ →* (Bool → iterated_ratio_analytic_criterion g r M), ∀ γ, φ (l γ) = γ.1 :=
    ⟨(MonoidHom.ofInjective f1).symm.toMonoidHom.comp (Subgroup.inclusion (g1.trans inf_le_left)),
      fun γ => MonoidHom.apply_ofInjective_symm f1 ⟨γ.1, (g1 γ.2).1⟩⟩
  have e0 := affine_row_derivative_eq_sym deriv_eq_sub_base_value fun j => scalar_tower_polynomial_comparison (cond j T' T)
  refine ⟨_, Γ, fun j => (iterated_ratio_analytic_criterion g r M).subtype.comp ((Pi.evalMonoidHom _ j).comp l), g2,
    isConnected_connectedComponentIn_iff.2 p0, lift_compatibility_of_intertwining, fun γ => ?_, fun p hp => ?_, _, mem_connectedComponentIn p0, rfl,
    (e0 false).trans (sym_of_symmetric h2.1.1), (e0 true).trans (sym_of_symmetric h2.2.1.1), rfl⟩
  · have e : γ.1.1 = sum_root_multiplicity_eq_degree (l γ false).1.1 (l γ true).1.1 :=
      (congrArg Subtype.val (hl γ)).symm.trans (f2 _)
    have k : congruent_at_prime 32 γ.1.1 1 := hf _ (g1 γ.2).2
    have k' := block_projections_congruent_one ((congrArg (congruent_at_prime 32 · 1) e).mp k)
    exact ⟨e, number_field_prime_condition_16.ConjugatePeriodLattice.integral_condition_of_dvd k (by norm_num), Bool.forall_bool.2 ⟨⟨(l γ false).2, k'.1⟩, (l γ true).2, k'.2⟩⟩
  · obtain ⟨a1, a2, v, e, o⟩ := connectedComponentIn_subset _ _ hp
    obtain ⟨_, _, a3⟩ := hD _ a2 a1
    simp only [e, affine_row_derivative_eq_sym deriv_eq_sub_base_value, sym_paired_vector deriv_eq_sub_base_value, true_and]
    exact ⟨a2, Set.mem_setOf.1 (o false).1, Set.mem_setOf.1 (o true).1, (o false).2.1, (o true).2.1, a3.2.2.2.2.1, fun c =>
      ⟨(congrFun (o false).2.2 c).symm, (congrFun (o true).2.2 c).symm⟩⟩

theorem field_extension_of_differential_bounds (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (ci : holds_for_admissible_forms.analytic_local_inverse_criterion) (c2 : holds_for_admissible_forms.automorphic_period_and_dual_lattice_laws) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring)
    (matrix_lattice_of_coprime_level : scalar_extension_condition_1.intermediate_field_matrix_condition_4) (h3 : scalar_extension_condition_1.binary_cubic_covariant) (dq : weighted_degree_sequence_condition.valuation_extension_condition_22) (re : weighted_degree_sequence_condition.siegel_family_number_field_valuation_condition) (exists_polynomial_relations_of_integral : weighted_degree_sequence_condition.valuation_restriction_neighborhood_condition) (op : weighted_degree_sequence_condition.intermediate_field_valuation_bound_7) (level_subgroup_of_matrix_and_polynomial : finite_place_chordal_distance_properties.level_subgroup) (polynomial_bound_of_joint_filtration : finite_place_chordal_distance_properties.bounded_integral_relation_of_rational)
    (f2 : MatrixSubmoduleGeometry.joint_observable_filtration) (c1 : MatrixSubmoduleGeometry.exists_dvd_of_box_dimension) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (card_budget_le : analytic_continuation_condition_4) (evr_100 : vector_submodule_of_matrix) (combine_algebra_blocks : admissible_weight)
    (gc : conjugate_lift_and_filtered_expansion) (cl : intermediate_field_matrix_condition_8) : field_valuation_constraint := fun g r M m n ⟨_, lv, lc⟩ => by
  obtain ⟨c', 𝒯, g_of_lefschetz_and_symmetric_operators, hT⟩ := lv g (.inl rfl)
  have b := combine_algebra_blocks g r M c' 𝒯 g_of_lefschetz_and_symmetric_operators
  obtain ⟨𝔭, -, hp⟩ := (core_condition_22 g r).2.1
  obtain ⟨C, C', C0, lo⟩ := rank_preserving_evaluation_bound (m := m) ad_cube_apply_eq_ad_apply evr_100 b hT
  obtain ⟨card_common_zeros_le_of_not_dvd, exists_ring_maps_with_nilpotent_images⟩ := both (m := m) b hT
  obtain ⟨vanishing_of_many_curve_points_2, e, ar⟩ := exists_uniform_integral_span_bound (m := m) exists_square_decomposition_of_quartic level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration f2 c1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 card_budget_le evr_100 g_of_lefschetz_and_symmetric_operators b lc
  obtain ⟨e', he⟩ := weighted_degree_sequence_condition.R.exists_common_power_bound_of_le_pow m 0 vanishing_of_many_curve_points_2
  choose 𝓔 decode_assignment E2 using alg_hom_eq_of_separable_pow dq (Y := theta_coordinate_value_pow_four_transform g r) (θ := is_admissible_matrix.co M) (ζ := galois_equivariant_correspondence_growth.dou_100 M)
    (O := fun x => (theta_coordinate_value_pow_four_transform g r).Nonempty ∧ uniform_polynomial_criterion 𝒯 x) (fun x ⟨⟨T, h⟩, o⟩ => (hp T h).2.1 ▸
      (cl g r M c' 𝒯 g_of_lefschetz_and_symmetric_operators 𝔭 T (hp T h).1).2.2.2 x o) fun σ u p v => (gc g r M g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion.1 g_of_lefschetz_and_symmetric_operators.exists_independent_descent σ (by
        rw [CompatibleRealComplexCoordinates.double_pair_locus_eq_fourth_power, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2
  obtain ⟨nat_matrix_to_real, R⟩ := re m
  obtain ⟨c, Eq⟩ := exists_polynomial_relations_of_integral n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_closed_projective_embedding_1 (MvPolynomial.X (none : Option (is_admissible_complex_matrix g r M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_closed_projective_embedding_1 f))
  obtain ⟨R', _, _, f, hf⟩ := exists_finite_quotient_detecting_level (configuration_permutation_subgroup g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * nat_matrix_to_real +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D is_term_eval_section int_109 => ?_⟩
  have deformed_anticommutator := D.two
  have local_congruence_of_intertwining : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := coordinate_mem_divisor_section_space D.mod
  have h_loc_10038 := is_term_eval_section.2.2.2.2.1
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self deformed_anticommutator).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : is_admissible_complex_matrix g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (deformed_anticommutator.trans xl) xl
    (pow_mul X _ nat_matrix_to_real ▸ (local_congruence_of_intertwining (by omega)).trans int_109) _ (zero_free_polydisc_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le deformed_anticommutator fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      finite_conjugates_of_integral_tuple D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have definable_exists_of_reindexing : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) deformed_anticommutator
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have h_loc_15742 := fun Y (h : X ^ (c + 1) ≤ Y) => ((ClosedProjectiveEmbedding.X 0).mul definable_formula_exists_arrays).mono (definable_exists_of_reindexing.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, galois_valuation_estimate⟩ := mab_100 D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, dominates_ackermann_of_graded_generators⟩ := flat_bound_of_surjective_tests exists_square_decomposition_of_quartic deriv_eq_sub_base_value h_le_2310 tensor_valuation_bound c0 ci c2 dot_product_singleton_words ad_cube_apply_eq_ad_apply card_budget_le evr_100 b hf eva_104 definable_exists_finite_coefficient_data (is_transcendence_basis_sum_elim matrix_lattice_of_coprime_level op D.mod
    (fun φ i => normal_level_polynomial_bound φ i _ (by simp [scalar_extension_condition_1.residue_congr_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ mixed_anticommutator_eq_scaled_delta (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, h_loc_10038,
          galois_equivariant_correspondence_growth.dou_100, CompatibleRealComplexCoordinates.ex_pow_eq_imaginary_unit, sub_eq_zero]
        convert number_field_prime_condition_16.quadratic_exp_invariant_int_shift 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, power_growth_estimate_of_le_pow, -⟩ := galois_valuation_estimate p hp.2 h
      choose U u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← decode_assignment _ _ (exists_nonzero_frame_coordinate_1 is_term_eval_section j).1 (exists_nonzero_frame_coordinate_1 is_term_eval_section j).2.1 f hf, (exists_nonzero_frame_coordinate_1 is_term_eval_section j).2.2, ← h_loc_10038]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [scalar_extension_condition_1.place_aeval φ a1, ← funext h2, scalar_extension_condition_1.place_val_zero, MvPolynomial.aeval_rename] at this
        rw [← this, ← h_loc_10038, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨⟨_, is_term_eval_section.1⟩, by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, le_mul_pow_succ_of_div_le, -⟩ := affine_chart_of_stalk_condition n1 C0 power_growth_estimate_of_le_pow (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (le_mul_pow_succ_of_div_le _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (le_mul_pow_succ_of_div_le _ hc).1⟩⟩
      exact ⟨U false, U true, u1 _, u1 _, mem_subfield_of_algebraic_sequence _, mem_subfield_of_algebraic_sequence _, hp.1.trans h_loc_10038, fun c =>
        ⟨(congrFun (triple_sub_one_mul_eq_zero false) c).symm, (congrFun (triple_sub_one_mul_eq_zero true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.eval_eq_quadratic_remainder i).symm⟩ (fun h => bracket_quadratic_form_le (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (h_loc_15742 Z ((local_congruence_of_intertwining (by omega)).trans int_109)) ((eval_rename_option_variables _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) is_term_eval_section
  clear R mixed_anticommutator_eq_scaled_delta y2 decode_assignment E2 hk Eq normal_level_polynomial_bound
  replace galois_valuation_estimate := fun p hp => galois_valuation_estimate _ (det_102 p hp).1.2 (s1.mem p hp).1
  have scaled_matrix_product_expansion : ∀ j (v : invariant_forms_submodule (configuration_permutation_subgroup g r)), cond j (affine_row_derivative true v) (affine_row_derivative false v) = affine_row_derivative j v := fun j v => j.rec rfl rfl
  have eval_tensor_polynomial := fun p hp j => scaled_matrix_product_expansion j _ ▸ exists_nonzero_frame_coordinate_1 (det_102 p hp).2.2 j
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 deformed_anticommutator
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨bracket_quadratic_form_le, ⟨size p1 (zero_free_polydisc_rename (h_loc_15742 _ le_rfl) _) (le_trans ?_ (local_congruence_of_intertwining (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(det_102 p hp).2.1 ▸ ((card_budget_le g r g r).1 _ _).1.2 ⟨(eval_tensor_polynomial p hp _).1, (eval_tensor_polynomial p hp _).1⟩, (det_102 p hp).2.1⟩,
    fun γ => ⟨(determinant_product_equations_of_pos γ).1, (determinant_product_equations_of_pos γ).2.1, fun j => ((b.mem _).1 ((determinant_product_equations_of_pos γ).2.2 j).1).1⟩, fun w => (mul_vec_eq_zero_of_det_ne_zero w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self deformed_anticommutator).le).trans
        ((pow_add _ _ _).ge.trans (local_congruence_of_intertwining (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (eval_tensor_polynomial p hp j).1
      (galois_valuation_estimate p hp).1 (galois_valuation_estimate p hp).2.1 (one hR) ((galois_valuation_estimate p hp).2.2 R hR hw).1 (eval_tensor_polynomial p hp j).2.1 (eval_tensor_polynomial p hp j).2.2 ?_,
    ⟨card_common_zeros_le_of_not_dvd * (2 * X + X * A), fun p hp R hR hw hh j i i' => (exists_ring_maps_with_nilpotent_images I C X t _ _ _ j _ _ (eval_tensor_polynomial p hp j).1 (galois_valuation_estimate p hp).1 C0
      (galois_valuation_estimate p hp).2.1 (one hR) ((galois_valuation_estimate p hp).2.2 R hR hw).1 (eval_tensor_polynomial p hp j).2.1 (eval_tensor_polynomial p hp j).2.2
      (((galois_valuation_estimate p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (determinant_product_equations_of_pos γ).2.2 j, fun p hp => ⟨(det_102 p hp).2.2, (det_102 p hp).1.2⟩, definable_determinant_product_equations⟩, dominates_ackermann_of_graded_generators⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self deformed_anticommutator).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self deformed_anticommutator).le).trans ((pow_succ _ _).ge.trans
      (local_congruence_of_intertwining (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := det_102 p hp
    obtain ⟨k, d, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := exists_equivariant_coordinate_algebra_1 p1 h3 D.mod φ hW (e1 ▸ h)
    have definable_bounded_exists := (pow_one X).ge.trans (local_congruence_of_intertwining (by omega))
    have singleton_height_bound_iff : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, add_le_mul_add_div⟩ := ar I c₀ _ _ _ k d _ _ finite_prime_condition_of_max_valuation_diff ad_mul_vec_eq_inclusion_mul_ad_mul_projection (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ scaled_product_le_scaled_sq i) (he X _ _ W deformed_anticommutator definable_bounded_exists hW mul_106).2
    simp only [scaled_matrix_product_expansion] at add_le_mul_add_div
    refine ⟨⟨N', spe_100 ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ singleton_height_bound_iff (by omega)))⟩, fun j =>
      (add_le_mul_add_div j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ singleton_height_bound_iff (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end is_admissible_matrix.AnalyticFieldExtensions
