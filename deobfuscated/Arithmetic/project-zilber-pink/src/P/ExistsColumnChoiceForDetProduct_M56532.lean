import P.FinrankAdjoinLeCardOfGaloisLabels_M71608

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.K
open Matrix MvPolynomial W Filter Topology

variable {D : IsHypersurfacePresentation} {M w r Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {y : complex_coordinate_condition D.n ℝ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ}
  {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ} (c : ConvexCoordinateChart D β cd)
include c
theorem ConvexCoordinateChart.exists_column_choice_for_det_product (h : ∀ j, D.DifferentiablePointGerm (s · j)) (hy : y ∈ D.X) {l : ℂ} (analytic_at_of_local_condition : l ≠ 0) (h0 : exists_auxiliary_polynomial_degree_bound D β s y ≠ 0) :
    ∃ T : ((Fin (differential_anticommutes_with_action D) → ℂ) × ℂ) ≃L[ℂ] (Fin (differential_anticommutes_with_action D + 1) → ℂ),
      HasStrictFDerivAt (fun q : (Fin (differential_anticommutes_with_action D) → ℂ) × ℂ => q.2 • s (field_range_le_of_ratios_generate D β q.1)) T.toContinuousLinearMap (cd y, l) := by
  have a : AnalyticAt ℂ (fun v => s (field_range_le_of_ratios_generate D β v)) (cd y) := analyticAt_pi_iff.2 fun j => c.ana_103 (h j) _ (c.inv y hy).1
  obtain ⟨T, b, hT⟩ : ∃ T : ((Fin (differential_anticommutes_with_action D) → ℂ) × ℂ) →L[ℂ] (Fin (differential_anticommutes_with_action D + 1) → ℂ),
      HasStrictFDerivAt (fun q : (Fin (differential_anticommutes_with_action D) → ℂ) × ℂ => q.2 • s (field_range_le_of_ratios_generate D β q.1)) T (cd y, l) ∧
      ∀ q j, T q j = l * fderiv ℂ (fun v => s (field_range_le_of_ratios_generate D β v)) (cd y) q.1 j + q.2 * s (field_range_le_of_ratios_generate D β (cd y)) j :=
    ⟨_, (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (cd y, l))).smul
      (HasStrictFDerivAt.comp (cd y, l) (f := Prod.fst) a.hasStrictFDerivAt hasStrictFDerivAt_fst), fun _ _ => rfl⟩
  refine ⟨(LinearMap.linearEquivOfInjective T.toLinearMap ((injective_iff_map_eq_zero _).2 fun q hq => ?_)
    (by simp)).toContinuousLinearEquiv, b.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)⟩
  have := (det_ne_zero_iff_trivial_kernel _ _).1 h0 q.2 (l • q.1) fun j => by
    have h1 := (hT q j).symm.trans (congrFun hq j)
    rw [(c.inv y hy).2] at h1
    rw [← c.derivative_coordinates_apply h hy, map_smul, add_comm, mul_comm]
    exact h1
  exact Prod.ext ((smul_eq_zero.1 this.2).resolve_left analytic_at_of_local_condition) this.1
theorem ConvexCoordinateChart.exists_map_of_aeval_eq_zero_iff : IsOpenEmbedding fun p : D.X × ℂˣ => (cd p.1, (p.2 : ℂ)) := by
  let η : D.X ≃ₜ characteristic_locus D β := ⟨⟨fun y => ⟨cd y, (c.inv y y.2).1⟩, fun v => ⟨field_range_le_of_ratios_generate D β v, (c.mem v v.2).1⟩,
    fun y => Subtype.ext (c.inv y y.2).2, fun v => Subtype.ext (c.mem v v.2).2⟩, c.cc.restrict.subtype_mk _,
    c.cp.restrict.subtype_mk _⟩
  exact (c.op.isOpenEmbedding_subtypeVal.comp η.isOpenEmbedding).prodMap Units.isOpenEmbedding_val
theorem ConvexCoordinateChart.automorphy_factor_pow_ne_zero_and_continuous (E : TaggedMatrixPreservation D M w z Δ) {γ : matrix_transformation_group D.n} (hγ : γ ∈ D.norm_kronecker_eq_mul M) : (∀ y ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) y ^ w ≠ 0) ∧
    Continuous fun y : D.X => D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) y ^ w := by
  have m := fun y (hy : y ∈ D.X) => analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ) hy
  have e : ∀ y ∈ D.X, z (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) y ^ w • z y := fun y hy => funext fun i => (E.exists_valuation_comparison_family i).2 γ hγ y hy
  have zc := continuousOn_pi.2 fun i => c.continuous_at_gram_of_coordinates (E.exists_valuation_comparison_family i).1.1
  have n : ∀ y : D.X, star (z y) ⬝ᵥ z y ≠ 0 := fun y h => ne_zero_of_order_eq_one E y.2 (by
    open ComplexOrder in exact dotProduct_star_self_eq_zero.1 h)
  refine ⟨fun y hy h => ne_zero_of_order_eq_one E (m y hy) (by rw [e y hy, h, zero_smul]), ((zc.restrict.star.dotProduct (zc.comp_continuous
    (continuous_const.matrix_mulVec continuous_subtype_val) fun y => m y y.2)).div (zc.restrict.star.dotProduct zc.restrict) n).congr
      fun y => ?_⟩
  show star (z y) ⬝ᵥ z (arithmeticAction_1 γ y) / (star (z y) ⬝ᵥ z y) = _
  rw [e y y.2, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ (n y)]
theorem ConvexCoordinateChart.exists_ring_model_of_galois_rat_func (local_orbit_comparison : matrix_growth_condition_1) (E : TaggedMatrixPreservation D M w z Δ) (fs : ∀ j, D.OrthogonalTripotentDecomposition M w (s · j)) {m : ℕ} (m0 : 0 < m) {G : complex_coordinate_condition D.n ℝ → ℂ}
    (evaluate_relation_family : D.OrthogonalTripotentDecomposition M (w * m) G) (hG : coordinate_function_condition_2 M z m G) (exists_simultaneous_valuation_decomposition : ∀ y ∈ D.X, exists_auxiliary_polynomial_degree_bound D β s y = 0 → G y = 0)
    (H : MvPolynomial (Option (Fin (differential_anticommutes_with_action D + 1))) ℂ)
    (hH : ∀ y ∈ D.X, ∀ l : ℂ, eval (fun o : Option _ => o.elim (l ^ m * G y) (l • s y)) H = 0) {C : ℝ} (C0 : 0 ≤ C)
    (hC : ∀ y ∈ D.X, ‖z y‖ ≤ C * ‖s y‖) :
    IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) {x | eval (fun o : Option _ => o.elim 0 x) H ≠ 0} := by
  have hc : Continuous fun q : ℂ × (Fin (differential_anticommutes_with_action D + 1) → ℂ) => eval (fun o : Option _ => o.elim q.1 q.2) H :=
    H.continuous_eval.comp (continuous_pi fun o => by cases o <;> simp only [Option.elim] <;> fun_prop)
  have hc0 : Continuous fun x : Fin (differential_anticommutes_with_action D + 1) → ℂ => eval (fun o : Option _ => o.elim 0 x) H :=
    H.continuous_eval.comp (continuous_pi fun o => by cases o <;> simp only [Option.elim] <;> fun_prop)
  let g : D.norm_kronecker_eq_mul M → D.X × ℂˣ → D.X × ℂˣ := fun γ p => (⟨arithmeticAction_1 γ.1 p.1, analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level γ.2) p.1.2⟩,
    p.2 * (Units.mk0 _ ((c.automorphy_factor_pow_ne_zero_and_continuous E γ.2).1 _ p.1.2))⁻¹)
  refine local_orbit_comparison _ _ _ _ (Set.range g) ((Units.continuous_val.comp continuous_snd).smul
    ((continuousOn_pi.2 fun j => c.continuous_at_gram_of_coordinates (fs j).1.1).restrict.comp continuous_fst))
    (isOpen_ne_fun hc0 continuous_const) ?_ ?_ fun b hb => ?_
  · have h1 : IsLocalHomeomorphOn (fun q : (Fin (differential_anticommutes_with_action D) → ℂ) × ℂ => q.2 • s (field_range_le_of_ratios_generate D β q.1))
        {q | ∃ y ∈ D.X, exists_auxiliary_polynomial_degree_bound D β s y ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 = cd y} := by
      rintro ⟨_, l⟩ ⟨y, hy, h1, h2, rfl⟩
      obtain ⟨T, hT⟩ := c.exists_column_choice_for_det_product (fun j => (fs j).1.1) hy h2 h1
      exact ⟨_, hT.mem_toOpenPartialHomeomorph_source, rfl⟩
    have h2 := h1.comp (s := (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) ⁻¹' {x | eval (fun o : Option _ => o.elim 0 x) H ≠ 0})
      c.exists_map_of_aeval_eq_zero_iff.isLocalHomeomorph.isLocalHomeomorphOn fun p hp => ⟨p.1, p.1.2, fun h => hp (by
        simpa [exists_simultaneous_valuation_decomposition _ p.1.2 h] using hH _ p.1.2 p.2), p.2.ne_zero, rfl⟩
    convert h2 using 1
    exact funext fun p => by simp [(c.inv _ p.1.2).2]
  · rintro _ ⟨γ, rfl⟩
    refine ⟨((continuous_const.matrix_mulVec (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (continuous_snd.mul (Continuous.inv (Units.isEmbedding_val₀.continuous_iff.2 ((c.automorphy_factor_pow_ne_zero_and_continuous E γ.2).2.comp continuous_fst)))),
      fun p => funext fun j => ?_⟩
    have := (c.automorphy_factor_pow_ne_zero_and_continuous E γ.2).1 _ p.1.2
    simp only [g, Pi.smul_apply, smul_eq_mul, show s (arithmeticAction_1 γ.1 p.1) j = _ from (fs j).2 _ γ.2 _ p.1.2, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
  have h1 := (hc.continuousAt (x := (0, b))).eventually_ne hb
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨pa, a1, pb, a2, a3⟩ := h1
  obtain ⟨η, eta_pos, le_one_sub_inv_mul⟩ := Metric.eventually_nhds_iff.1 a1
  generalize hR : C * (‖b‖ + 1) = R
  have local_pair_relation : 0 ≤ R := by rw [← hR]; positivity
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := hG (η / (R ^ m + 1)) (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := c.low E shifted_commutator_sandwich_eq_zero mul_106
  obtain ⟨B, hB⟩ := mul_106.exists_bound_of_continuousOn ((c.continuous_at_gram_of_coordinates evaluate_relation_family.1.1).mono shifted_commutator_sandwich_eq_zero)
  refine ⟨(Subtype.val ⁻¹' K) ×ˢ (Units.val ⁻¹' (Metric.closedBall 0 (R / δ) ∩ {l : ℂ | η ≤ ‖l‖ ^ m * B})),
    (IsInducing.subtypeVal.isCompact_preimage' mul_106 (by simpa using shifted_commutator_sandwich_eq_zero)).prod (Units.isOpenEmbedding_val.isInducing.isCompact_preimage'
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))) fun l hl =>
        ⟨Units.mk0 l (by rintro rfl; simpa [m0.ne', eta_pos.not_ge] using hl.2), rfl⟩), ?_⟩
  filter_upwards [a2, continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one ‖b‖)]
  rintro _ evr_100 blm_100 ⟨⟨y, hy⟩, l⟩ rfl
  have h2 : η ≤ ‖(l : ℂ) ^ m * G y‖ := not_lt.1 fun h => a3 (le_one_sub_inv_mul (by rwa [dist_zero_right])) evr_100 (hH y hy l)
  have h3 : ‖(l : ℂ) • z y‖ ≤ R := by
    rw [norm_smul] at blm_100 ⊢
    rw [← hR]
    exact (mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)).trans (by rw [mul_left_comm]; gcongr)
  obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K := by
    by_contra hn
    rw [norm_mul, norm_pow] at h2
    have h4 := h2.trans (mul_le_mul_of_nonneg_left (ad_mul_vec_eq_inclusion_mul_ad_mul_projection y ⟨hy, hn⟩) (by positivity))
    rw [mul_left_comm, ← mul_pow, ← norm_smul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h4
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 m]
  rw [evaluate_relation_family.2 γ hγ x (shifted_commutator_sandwich_eq_zero hx), pow_mul, ← mul_assoc, ← mul_pow, norm_mul, norm_pow] at h2
  rw [show z (arithmeticAction_1 γ x) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) x ^ w • z x from funext fun i => (E.exists_valuation_comparison_family i).2 γ hγ x (shifted_commutator_sandwich_eq_zero hx), smul_smul,
    norm_smul] at h3
  exact ⟨_, ⟨⟨γ, hγ⟩, rfl⟩, (⟨x, shifted_commutator_sandwich_eq_zero hx⟩, l * Units.mk0 _ ((c.automorphy_factor_pow_ne_zero_and_continuous E hγ).1 _ (shifted_commutator_sandwich_eq_zero hx))), ⟨hx, mem_closedBall_zero_iff.2
    ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx) (norm_nonneg _)).trans h3)),
    h2.trans (mul_le_mul_of_nonneg_left (hB x hx) (by positivity))⟩, Prod.ext rfl (mul_inv_cancel_right _ _).symm⟩

end finite_scale_index.polynomial_differential_condition_15.K
