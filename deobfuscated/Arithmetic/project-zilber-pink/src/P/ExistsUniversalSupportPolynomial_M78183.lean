import P.EventuallyConstantAdjoinOfUltralimit_M02080
import P.IsHypersurfacePresentation_M18356
import P.FiniteConjugatesOfIntegralTuple_M37943

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.AnalyticFieldExtensions
open Filter Topology Matrix Complex SiegelGeometry is_admissible_matrix.galois_equivariant_correspondence_growth
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym scalar_tower_polynomial_comparison act_on_analytic_coordinates weight_submonoid)
open SiegelGeometry.weighted_degree_sequence_condition (finite_witness_condition has_normalized_inverse_data)
open SiegelGeometry.weighted_degree_sequence_condition.R (sym_of_symmetric)
variable {g r M m G : ℕ}

def invariant_form_coordinates_1 (G : ℕ) : invariant_forms_submodule G →L[ℂ] Fin G → Fin G → ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v i j => sym v i j
    map_add' := fun v w => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.add_apply]; split_ifs <;> rfl
    map_smul' := fun c v => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.smul_apply]; split_ifs <;> rfl }

theorem analytic_at_sym_apply (v : invariant_forms_submodule G) (i j) : AnalyticAt ℂ (fun v => sym v i j) v :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((invariant_form_coordinates_1 G).analyticAt v) i) j

theorem symmetric_submatrix_comparison {G' : ℕ} (f : Fin G' → Fin G) : Continuous fun v : invariant_forms_submodule G => scalar_tower_polynomial_comparison ((sym v).submatrix f f) :=
  continuous_pi fun _ => continuous_iff_continuousAt.2 fun v => (analytic_at_sym_apply v _ _).continuousAt

theorem exists_lift_of_arithmetic_action (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) {γ : GermExpressionBound (g + r)} (hγ : laurent_series_compatible γ) {T} (h : T ∈ theta_coordinate_value_pow_four_transform g r) :
    (den γ.1 T).det ≠ 0 ∧ arithmeticAction_1 γ.1 T ∈ theta_coordinate_value_pow_four_transform g r ∧ (∃ γ₀ : GermExpressionBound g, local_component_lifting (arithmeticAction_1 γ.1 T) = arithmeticAction_1 γ₀.1 (local_component_lifting T)) ∧
      ∀ i j, (is_semisimple_ad_of_commuting (arithmeticAction_1 γ.1 T) i j).im = (is_semisimple_ad_of_commuting T i j).im := by
  obtain ⟨a1, -, a2, -⟩ := dot_product_singleton_words g r
  obtain ⟨evr_100, blm_100, def_100, -⟩ := ad_cube_apply_eq_ad_apply g r
  obtain ⟨p, γ₀, -, -, e, -⟩ := a2 γ hγ
  obtain ⟨α, hα, b, c, hc, e'⟩ := ((a1 ℚ).1 _).1 p
  obtain rfl : exists_derivation_over_algebraic_extension γ₀.1 = α := by rw [← ((a1 ℚ).2.2 α hα b c).1, ← e', e]; rfl
  have k := (blm_100 _ h.2 (elliptic_quotient_parameter T) _ (evr_100 T h).2.1).2.2.2.2 _ hα b c hc
  rw [show field_range_le_of_ratios_generate (submatrix T _ _) _ _ = T from (evr_100 T h).1, ← e', ← (exists_square_decomposition_of_quartic _).1, ← (exists_square_decomposition_of_quartic _).1] at k
  obtain ⟨c1, c2, -, curve_point_vanishing_of_fiber_hypotheses, -⟩ := blm_100 _ (number_field_prime_condition_16.valuation_estimate_action exists_square_decomposition_of_quartic γ₀ h.2).1 (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T + exists_positive_trace_ratio b) (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c +
    (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T))) ((evr_100 T h).2.1.add (((hc.map _).add (IsSymm.smul (by
      simp [IsSymm, bilinear_operation_bound, transpose_sub, transpose_mul, Matrix.mul_assoc, neg_add_eq_sub]) _)).map _))
  rw [← k] at c1 c2 curve_point_vanishing_of_fiber_hypotheses
  exact ⟨by rw [def_100 γ hγ, ← e]; exact (((exists_square_decomposition_of_quartic g).2.1 γ₀).2 _ h.2).1, c1, ⟨γ₀, c2⟩, fun i j => by simp [curve_point_vanishing_of_fiber_hypotheses, exists_nonzero_twisted_power_sum]⟩

theorem exists_universal_support_polynomial (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (evr_100 : vector_submodule_of_matrix) {𝒯} (b : ThetaMonodromyCriterion g r M 𝒯) :
    EquivariantThetaMap (iterated_ratio_analytic_criterion g r M) {v | sym v ∈ theta_coordinate_value_pow_four_transform g r} fun v => is_admissible_matrix.co M (sym v) := by
  have ana_103 : AnalyticOnNhd ℂ (fun v => is_admissible_matrix.co M (sym v)) {v : invariant_forms_submodule (g + r) | sym v ∈ theta_coordinate_value_pow_four_transform g r} := fun v wed_100 =>
    analyticAt_pi_iff.2 fun k => (((evr_100 g r).1 _ wed_100).2.2.1 _).comp_of_eq ((invariant_form_coordinates_1 _).analyticAt v) rfl
  have cs := fun v => ((deriv_eq_sub_base_value (g + r)).2.1 v).1
  have auxiliary_polynomial_substitution_1 := fun v => ((deriv_eq_sub_base_value (g + r)).2.1 v).2
  refine ⟨?_, ana_103, fun v wed_100 h => ((b.off _ wed_100).2 none).elim fun c hc => hc (congrFun h _), fun γ hγ v wed_100 => ?_,
    fun v wed_100 v' hv' p => (b.sep _ wed_100 _ hv' p).imp fun γ h => ⟨h.1, (cs v').symm.trans (congrArg scalar_tower_polynomial_comparison h.2)⟩,
    fun v wed_100 w s e => (cs w).symm.trans (congrArg scalar_tower_polynomial_comparison (b.scalar_eq_zero_of_tangent_relation _ wed_100 _ s (auxiliary_polynomial_substitution_1 w) fun k => ?_)), ?_⟩
  · convert (tensor_valuation_bound g).1.preimage (symmetric_submatrix_comparison (Fin.castAdd r)) using 1
    ext v
    simp only [Set.mem_preimage, weight_submonoid, theta_coordinate_value_pow_four_transform, Set.mem_ofPred_eq, auxiliary_polynomial_substitution_1, true_and, sym_of_symmetric ((auxiliary_polynomial_substitution_1 v).submatrix _)]
  · obtain ⟨p, q⟩ := (b.mem γ).1 hγ
    obtain ⟨a1, a2, -⟩ := exists_lift_of_arithmetic_action exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply p wed_100
    simp only [Set.mem_ofPred_eq, act_on_analytic_coordinates, sym_of_symmetric a2.1]
    exact ⟨a1, a2, q _ wed_100⟩
  · have := (hasDerivAt_pi.1 ((ana_103 v wed_100).differentiableAt.hasFDerivAt.hasLineDerivAt w) k).deriv
    simp only [show ∀ t : ℂ, sym (v + t • w) = sym v + t • sym w from fun t =>
      ((invariant_form_coordinates_1 _).map_add _ _).trans (congrArg _ ((invariant_form_coordinates_1 _).map_smul t w)), e] at this
    exact this
  · rintro v wed_100 _ ⟨s, s0, rfl⟩
    obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off _ wed_100
    choose c hc using h2
    obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := local_compact_nhds (eventually_all.2 fun k : {k // is_admissible_matrix.co M (sym v) k ≠ 0} =>
      (continuousAt_apply k.1 (s • is_admissible_matrix.co M (sym v))).eventually_ne (mul_ne_zero s0 k.2))
    obtain ⟨K', a1, a2, a3⟩ := b.proper K ad_mul_vec_eq_inclusion_mul_ad_mul_projection fun x hx => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun c hc =>
      mul_106 hx ⟨_, Finset.prod_ne_zero_iff.1 h1 c hc⟩⟩, fun o => ⟨c o, mul_106 hx ⟨_, hc o⟩⟩⟩
    refine ⟨scalar_tower_polynomial_comparison '' K', Set.forall_mem_image.2 fun T hT => show sym (scalar_tower_polynomial_comparison T) ∈ _ from (sym_of_symmetric (a1 hT).1).symm ▸ a1 hT,
      a2.image (continuous_pi fun p => by unfold scalar_tower_polynomial_comparison; fun_prop), mem_of_superset shifted_commutator_sandwich_eq_zero ?_⟩
    rintro _ hy v' hv' ⟨t, -, rfl⟩
    obtain ⟨γ, hγ, T, hT, e⟩ := a3 _ hv' t hy
    exact ⟨γ, hγ, _, ⟨T, hT, rfl⟩, by rw [act_on_analytic_coordinates, sym_of_symmetric (a1 hT).1, ← e, cs]⟩

def mul_vec_mem_ideal (v : Bool → invariant_forms_submodule (g + r)) : invariant_forms_submodule (configuration_permutation_subgroup g r) := scalar_tower_polynomial_comparison (polynomial_sum_bound (sym (v false)) (sym (v true)))

theorem sym_paired_vector (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (v : Bool → invariant_forms_submodule (g + r)) : sym (mul_vec_mem_ideal v) = polynomial_sum_bound (sym (v false)) (sym (v true)) :=
  sym_of_symmetric ((IsSymm.fromBlocks ((deriv_eq_sub_base_value _).2.1 _).2 transpose_zero ((deriv_eq_sub_base_value _).2.1 _).2).submatrix _)

theorem affine_row_derivative_eq_sym (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (v : Bool → invariant_forms_submodule (g + r)) (j) : affine_row_derivative j (mul_vec_mem_ideal v) = sym (v j) := by
  rw [affine_row_derivative, sym_paired_vector deriv_eq_sub_base_value]
  ext a b
  cases j <;> simp [reindex_sigma_of_admissible, polynomial_sum_bound]

theorem analytic_at_paired_vector_map (v : Bool → invariant_forms_submodule (g + r)) : AnalyticAt ℂ mul_vec_mem_ideal v := analyticAt_pi_iff.2 fun p => by
  have := fun j a b => (analytic_at_sym_apply (v j) a b).comp_of_eq (analyticAt_pi_iff.1 (analyticAt_id (z := v)) j) rfl
  change AnalyticAt ℂ (fun v : Bool → invariant_forms_submodule (g + r) => fromBlocks (sym (v false)) 0 0 (sym (v true))
    ((cone_add_add_swap g r g r).symm p.1.1) ((cone_add_add_swap g r g r).symm p.1.2)) v
  generalize (cone_add_add_swap g r g r).symm p.1.1 = a, (cone_add_add_swap g r g r).symm p.1.2 = b
  cases a <;> cases b
  exacts [this _ _ _, analyticAt_const, analyticAt_const, this _ _ _]

theorem block_projections_congruent_one {N : ℕ} {A B : upper_half_plane_relation (g + r) ℤ} (h : congruent_at_prime N (sum_root_multiplicity_eq_degree A B) 1) :
    congruent_at_prime N (algebraic_descent_of_valuation_tests A) 1 ∧ congruent_at_prime N (algebraic_descent_of_valuation_tests B) 1 := by
  let e : power_series_order_ideal (g + r) ⊕ power_series_order_ideal (g + r) ≃ power_series_order_ideal (configuration_permutation_subgroup g r) :=
    (Equiv.sumSumSumComm _ _ _ _).trans ((cone_add_add_swap g r g r).sumCongr (cone_add_add_swap g r g r))
  have k : ∀ i j, (N : ℤ) ∣ fromBlocks A 0 0 B i j - fromBlocks 1 0 0 1 i j := fun i j => by
    have : (N : ℤ) ∣ fromBlocks A 0 0 B (e.symm (e i)) (e.symm (e j)) - (1 : upper_half_plane_relation _ ℤ).submatrix e e i j := h _ _
    rwa [e.symm_apply_apply, e.symm_apply_apply, submatrix_one_equiv, ← fromBlocks_one] at this
  rw [← submatrix_one (α := ℤ) _ (Sum.map_injective.2 ⟨Fin.castAdd_injective g r, Fin.castAdd_injective g r⟩)]
  exact ⟨fun i j => k (.inl _) (.inl _), fun i j => k (.inr _) (.inr _)⟩

theorem homogeneous_span_bound_of_nullstellensatz (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (card_budget_le : analytic_continuation_condition_4) {Γ : Subgroup (GermExpressionBound (g + r))}
    (h : ∀ γ ∈ Γ, laurent_series_compatible γ) : ∃ φ : (Bool → Γ) →* GermExpressionBound (configuration_permutation_subgroup g r), Function.Injective φ ∧
      (∀ γ, (φ γ).1 = sum_root_multiplicity_eq_degree (γ false).1.1 (γ true).1.1) ∧ ∀ γ (v : Bool → invariant_forms_submodule (g + r)), (∀ j, sym (v j) ∈ theta_coordinate_value_pow_four_transform g r) →
        (den (φ γ).1 (sym (mul_vec_mem_ideal v))).det ≠ 0 ∧ act_on_analytic_coordinates (φ γ) (mul_vec_mem_ideal v) = mul_vec_mem_ideal fun j => act_on_analytic_coordinates (γ j) (v j) := by
  choose δ d1 d2 d3 using fun γ : Bool → Γ => (card_budget_le g r g r).2.1 _ _ (h _ (γ false).2) (h _ (γ true).2)
  refine ⟨MonoidHom.mk' δ fun a b => Subtype.ext ?_, fun a b e => ?_, d2, fun γ v wed_100 => ⟨?_, ?_⟩⟩
  · change _ = (δ a).1 * (δ b).1
    simp only [d2, sum_root_multiplicity_eq_degree, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    rfl
  · have := fromBlocks_inj.1 ((reindex _ _).injective ((d2 a).symm.trans ((congrArg Subtype.val e).trans (d2 b))))
    exact funext fun j => Subtype.ext (Subtype.ext (j.rec this.1 this.2.2.2))
  · rw [sym_paired_vector deriv_eq_sub_base_value]
    exact (exists_lift_of_arithmetic_action exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply (d1 γ) (((card_budget_le g r g r).1 _ _).1.2 ⟨wed_100 _, wed_100 _⟩)).1
  · have := fun j => sym_of_symmetric (exists_lift_of_arithmetic_action exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply (h _ (γ j).2) (wed_100 j)).2.1.1
    simp only [act_on_analytic_coordinates, sym_paired_vector deriv_eq_sub_base_value, MonoidHom.mk'_apply, d3 γ _ (wed_100 _) _ (wed_100 _)]
    simp only [mul_vec_mem_ideal, this]

theorem scaled_span_pow_mul_mem {𝒯} (b : ThetaMonodromyCriterion g r M 𝒯) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : ∃ C : ℕ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
    ∀ (P : is_admissible_complex_matrix g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖is_admissible_matrix.co M T c'‖ ≤ Real.exp β * ‖is_admissible_matrix.co M T c‖) → ∀ i j, |(is_semisimple_ad_of_commuting T i j).im| ≤ C * β := by
  obtain ⟨C, H⟩ := b.scaled_span_pow_mul_mem
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨k * 4 ^ g, fun T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j => ?_⟩
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => is_admissible_matrix.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem localized_indicator_weight_sub_eq {A : Matrix (Fin r) (Fin r) ℝ} (h : A.IsSymm) {b t : ℝ} (hb : ∀ i j, |A i j| ≤ b) (ht : r * b < t) :
    (A + t • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  refine .of_dotProduct_mulVec_pos (h.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  have h2 : -(r * b * (x ⬝ᵥ x)) ≤ x ⬝ᵥ A *ᵥ x := by
    have : -(r * b * (x ⬝ᵥ x)) = ∑ i, ∑ j, (-(b / 2) * (x i * x i) + -(b / 2) * (x j * x j)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, dotProduct]
      ring
    rw [this]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    obtain ⟨a1, a2⟩ := abs_le.1 (hb i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a2) (sq_nonneg (x i - x j))]
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_pos (sub_pos.2 ht) h1]

theorem affine_chart_of_stalk_condition {I : ExtendedLieSubalgebraData g r M m} {C X : ℕ} {t} {s : Fin m → ℂ} (h : Is I C X s t) (hC : 0 < C) (hz : s I.z ≠ 0) {β : ℝ}
    (hβ : 0 ≤ β) (hs : ∀ i, ‖s i‖ ≤ Real.exp β) (j : Bool) : ∃ (U : Finset (is_admissible_complex_matrix g r M)) (μ : ℝ), admissible_matrix_set_condition U ∧ 0 ≤ μ ∧
      (∀ c ∈ U, s (cond j I.u' I.u c) ≠ 0 ∧ -((Fintype.card (is_admissible_complex_matrix g r M) + 1) * β + μ / C) ≤
        Real.log ‖s (cond j I.u' I.u c)‖ + μ * (exi_110 c.1 ⬝ᵥ exi_110 c.1 : ℚ) ∧ -((Fintype.card (is_admissible_complex_matrix g r M) + 1) * β +
          X * |Real.log ‖s I.z‖|) ≤ Real.log ‖s (cond j I.u' I.u c)‖) ∧ ∀ c, s (cond j I.u' I.u c) ≠ 0 →
      Real.log ‖s (cond j I.u' I.u c)‖ + μ * (exi_110 c.1 ⬝ᵥ exi_110 c.1 : ℚ) ≤ (Fintype.card (is_admissible_complex_matrix g r M) + 1) * β + μ / C := by
  classical
  have l : ∀ i, s i ≠ 0 → Real.log ‖s i‖ ≤ β := fun i h => (Real.log_le_iff_le_exp (norm_pos_iff.2 h)).2 (hs i)
  have lm : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 → Real.log ‖a * b‖ = Real.log ‖a‖ + Real.log ‖b‖ := fun a b => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 a) (norm_ne_zero_iff.2 b)]
  have K := mul_nonneg (Fintype.card (is_admissible_complex_matrix g r M)).cast_nonneg hβ
  have K' := mul_nonneg X.cast_nonneg (abs_nonneg (Real.log ‖s I.z‖))
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨i, e⟩ : ∃ i, s i * ∏ c ∈ U, s (cond j I.u' I.u c) = 1 := j.rec ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩
    have n := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    refine ⟨U, 0, h.1, le_rfl, fun c hc => ⟨n c hc, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
    have e1 := lm (left_ne_zero_of_mul_eq_one e) (right_ne_zero_of_mul_eq_one e)
    rw [e, norm_one, Real.log_one, norm_prod, Real.log_prod fun c hc => norm_ne_zero_iff.2 (n c hc),
      ← Finset.add_sum_erase _ _ hc] at e1
    have e2 := ((Finset.sum_le_card_nsmul (U.erase c) _ _ fun c hc => l _ (n c (Finset.mem_of_mem_erase hc))).trans
      (nsmul_le_nsmul_left hβ (Finset.card_le_univ _))).trans_eq (nsmul_eq_mul _ _)
    constructor <;> linarith [l _ (left_ne_zero_of_mul_eq_one e), zero_div (C : ℝ)]
  · obtain ⟨-, h1, hX, -, h2, h3, h4, ⟨U, h5, abv_100⟩, -, N, h7⟩ := h
    simp only [show ∀ c, s (cond j I.u' I.u c) = s (I.u c) from fun c => j.rec rfl (h2 c)]
    have a1 : (1 : ℝ) ≤ a (none, c₁) := Nat.one_le_cast.2 h1
    have k : ∀ c ∉ Z, s (I.u c) ≠ 0 ∧ |a (none, c₁) * Real.log ‖s (I.u c)‖ - a c * Real.log ‖s I.z‖| ≤ β :=
      fun c hc => by
        obtain ⟨e1, e2⟩ := h4 c hc
        have n1 := left_ne_zero_of_mul_eq_one e2
        have power_growth_estimate_of_le_pow := right_ne_zero_of_mul_eq_one e2
        have spe_100 := lm (pow_ne_zero (a c) hz) n1
        have finite_prime_condition_of_max_valuation_diff := lm n1 power_growth_estimate_of_le_pow
        rw [← e1, norm_pow, norm_pow, Real.log_pow, Real.log_pow] at spe_100
        rw [e2, norm_one, Real.log_one] at finite_prime_condition_of_max_valuation_diff
        exact ⟨ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ hz) n1),
          abs_le.2 ⟨by linarith [l _ power_growth_estimate_of_le_pow], by linarith [l _ n1]⟩⟩
    have d := fun c (hc : c ∈ U) => Finset.disjoint_left.1 abv_100 hc
    obtain z | z := le_total 0 (Real.log ‖s I.z‖)
    · refine ⟨U, 0, h5, le_rfl, fun c hc => ⟨(k c (d c hc)).1, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
      have := le_of_mul_le_mul_left (a := (a (none, c₁) : ℝ)) (b := -β) (c := Real.log ‖s (I.u c)‖) (by
        nlinarith [(abs_le.1 (k c (d c hc)).2).1, mul_nonneg (a c).cast_nonneg z]) (by linarith)
      constructor <;> linarith [zero_div (C : ℝ)]
    · have C0 : (0 : ℝ) < C := Nat.cast_pos.2 hC
      have k' : ∀ c ∉ Z, |Real.log ‖s (I.u c)‖ + N * -Real.log ‖s I.z‖ * (exi_110 c.1 ⬝ᵥ exi_110 c.1 : ℚ)| ≤
          β + N * -Real.log ‖s I.z‖ / C := fun c hc => by
        have e : |(a c : ℝ) - N * a (none, c₁) * (exi_110 c.1 ⬝ᵥ exi_110 c.1 : ℚ)| ≤ N / C :=
          (le_div_iff₀' C0).2 (by exact_mod_cast h7 c hc)
        refine (le_mul_of_one_le_left (abs_nonneg _) (a1.trans (le_abs_self _))).trans ?_
        refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (k c hc).2 (((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right e (abs_nonneg _))).trans_eq (by rw [abs_of_nonpos z, div_mul_eq_mul_div]))))
        rw [← abs_mul]
        congr 1
        ring
      exact ⟨U, _, h5, mul_nonneg N.cast_nonneg (neg_nonneg.2 z), fun c hc => ⟨(k c (d c hc)).1, by
        linarith [(abs_le.1 (k' c (d c hc))).1], le_trans (by linarith) (le_of_mul_le_mul_left
          (a := (a (none, c₁) : ℝ)) (b := -(β + X * |Real.log ‖s I.z‖|)) (by
            have := mul_le_mul_of_nonpos_right (Nat.cast_le.2 (hX c)) z
            have := mul_nonneg (sub_nonneg.2 a1) (add_nonneg hβ K')
            rw [abs_of_nonpos z] at this ⊢
            linarith [(abs_le.1 (k c (d c hc)).2).1]) (by linarith))⟩, fun c hc => by linarith [(abs_le.1 (k' c fun h => hc (h3 c h))).2]⟩

theorem rank_preserving_evaluation_bound (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (evr_100 : vector_submodule_of_matrix) {𝒯} (b : ThetaMonodromyCriterion g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ finite_witness_condition U) : ∃ C C' : ℕ, 0 < C ∧
    ∀ (I : ExtendedLieSubalgebraData g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, Is I C X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → is_admissible_matrix.co M T c₀ ≠ 0 → F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) c₀ T = s ∘ cond j I.u' I.u → C' * β ≤ t' →
      ((is_semisimple_ad_of_commuting T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨C, H⟩ := scaled_span_pow_mul_mem b fun U hU => ((hT U).1 hU).1
  refine ⟨8 * (r * C) + 1, 2 * (r * C) * (Fintype.card (is_admissible_complex_matrix g r M) + 1) + 1, Nat.succ_pos _,
    fun I X t s β t' j c₀ T h hI hz hβ hs h0 e ht => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, mem_subfield_of_algebraic_sequence⟩, triple_sub_one_mul_eq_zero⟩, hμ, u4, h_loc_20248⟩ := affine_chart_of_stalk_condition hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have auxiliary_polynomial_substitution_1 := ((ad_cube_apply_eq_ad_apply g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) h.2 (elliptic_quotient_parameter T) _ auxiliary_polynomial_substitution_1
  generalize field_range_le_of_ratios_generate _ _ _ = T' at a1 a2 a3 le_one_sub_inv_mul
  have n : ∀ c, ‖is_admissible_matrix.co M T' c‖ = ‖is_admissible_matrix.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (exi_110 c.1 ⬝ᵥ exi_110 c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.exists_intermediate_field_with_indep_generators, mul_div_cancel₀ _ h0,
      (((evr_100 g r).1 T h).2.2.2 M c).1, (((evr_100 g r).1 T' a1).2.2.2 M c).1, a2, a3, le_one_sub_inv_mul, add_mulVec, dotProduct_add,
      add_div, number_field_prime_condition_16.determinant_product_equations_add, ← mul_assoc, norm_mul, number_field_prime_condition_16.automorphy_bound_of_finite_cosets, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (exi_110 c.1 j : ℂ)) ⬝ᵥ (fun j => (exi_110 c.1 j : ℂ)) = (((exi_110 c.1 ⬝ᵥ exi_110 c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (is_admissible_complex_matrix g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (is_admissible_complex_matrix g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := localized_indicator_weight_sub_eq (auxiliary_polynomial_substitution_1.map im) (t := μ / Real.pi + t') (le_one_sub_inv_mul ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, mem_subfield_of_algebraic_sequence⟩ triple_sub_one_mul_eq_zero
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, h_loc_20248 c' h']) (by
      have bracket_quadratic_form_le : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have definable_formula_exists_arrays := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q definable_formula_exists_arrays
      push_cast at ht definable_formula_exists_arrays
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem both {𝒯} (b : ThetaMonodromyCriterion g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ finite_witness_condition U) : ∃ C' : ℝ,
    ∀ (I : ExtendedLieSubalgebraData g r M m) C X t (s : Fin m → ℂ) (β β' : ℝ) (j : Bool) c₀, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, Is I C X s t → 0 < C →
      s I.z ≠ 0 → 1 ≤ β → (∀ i, ‖s i‖ ≤ Real.exp β) → is_admissible_matrix.co M T c₀ ≠ 0 →
      F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) c₀ T = s ∘ cond j I.u' I.u → |Real.log ‖s I.z‖| ≤ β' →
      ∀ i i', |(is_semisimple_ad_of_commuting T i i').im| ≤ C' * (β + X * β') := by
  obtain ⟨C', H⟩ := scaled_span_pow_mul_mem b fun U hU => ((hT U).1 hU).1
  refine ⟨C' * (Fintype.card (is_admissible_complex_matrix g r M) + 2), fun I C X t s β β' j c₀ T h hI hC hz hβ hs h0 e hl => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, mem_subfield_of_algebraic_sequence⟩, triple_sub_one_mul_eq_zero⟩, -, u4, -⟩ := affine_chart_of_stalk_condition hI hC hz (zero_le_one.trans hβ) hs j
  have n : ∀ c, ‖is_admissible_matrix.co M T c‖ = ‖is_admissible_matrix.co M T c₀‖ * ‖s (cond j I.u' I.u c)‖ := fun c => by
    rw [← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.exists_intermediate_field_with_indep_generators, mul_div_cancel₀ _ h0]
  have K := mul_nonneg (Fintype.card (is_admissible_complex_matrix g r M)).cast_nonneg (zero_le_one.trans hβ)
  have K1 := mul_le_mul_of_nonneg_left hl X.cast_nonneg
  have K2 := mul_nonneg X.cast_nonneg ((abs_nonneg _).trans hl)
  have prime_level_subgroup_1 := mul_nonneg (Fintype.card (is_admissible_complex_matrix g r M)).cast_nonneg K2
  rw [mul_assoc]
  refine H T h (· ∈ U) _ (by linarith) ⟨U₀, (hT _).2 u1, mem_subfield_of_algebraic_sequence⟩ triple_sub_one_mul_eq_zero fun c hc c' => ?_
  rw [n c, n c', mul_left_comm (Real.exp _), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((hs _).trans (Real.exp_le_exp.2 (by linarith [(u4 c hc).2.2])))
    (norm_nonneg _)

end is_admissible_matrix.AnalyticFieldExtensions
