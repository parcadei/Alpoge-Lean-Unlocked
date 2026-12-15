import P.RationalBoxApproximation_M64158

set_option autoImplicit false

noncomputable section
namespace differential_continuity_condition.matrix_norm_bound_1
open Matrix Complex
open SiegelGeometry hiding IsForm_1 filtered_piece_le_homogeneous_image
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w M k : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → WittCoordinateLift g → WittCoordinateLift g} {j : G → WittCoordinateLift g → ℂ} {G₀ : Subgroup G}
  {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} {f : WittCoordinateLift g → ℂ}

structure IrreducibleChartCriterion : Prop where
  l1 : coefficientNorm_1
  exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions
  polynomial_matrix_data_5 : small_range_lie_subspace_laws
  determinant_product_equations_of_pos : binary_relation_polynomials
  inv_seven_mem_valuation_subring : LieComparisonWitness
  a2 : binary_lie_comparison_property
  st : polynomial_degree_condition_73
  witt_linear_map : multivariate_polynomial_data_condition
  ac : complex_tuple_arithmetic_condition

theorem matrix_mul_action_eq_comp_apply (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (γ δ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 (γ * δ).1 τ = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 τ) := by
  obtain ⟨a1, a2, -, le_one_sub_inv_mul⟩ := exists_square_decomposition_of_quartic g
  rw [a1, a1, a1, ← ((le_one_sub_inv_mul _ (a2 δ).1).2 τ h).2.2 _ (a2 γ).1]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

theorem inverse_action_action (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 γ⁻¹.1 (arithmeticAction_1 γ.1 τ) = τ := by
  rw [← matrix_mul_action_eq_comp_apply exists_square_decomposition_of_quartic _ _ h, inv_mul_cancel, (exists_square_decomposition_of_quartic g).1]
  refine Eq.trans ?_ ((exists_square_decomposition_of_quartic g).2.2.1 τ).1
  congr 1
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem det_im_arithmetic_action (ac : complex_tuple_arithmetic_condition) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 γ.1 τ ∈ exi_130 g ∧
    complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ) = graph_coordinates γ * complex_of_rooted_direction_system τ * (graph_coordinates γ)⁻¹ ∧ ‖(den γ.1 τ).det‖ ^ 2 * ((arithmeticAction_1 γ.1 τ).map im).det = (τ.map im).det := by
  obtain ⟨a1, a2, -, le_one_sub_inv_mul⟩ := ac g
  obtain ⟨evr_100, blm_100, def_100, -⟩ := (le_one_sub_inv_mul _ (a2 γ)).2.2 τ h
  rw [(a1 γ τ).1] at evr_100 blm_100 def_100
  rw [(a1 γ τ).2] at def_100
  exact ⟨evr_100, blm_100, def_100⟩

theorem exists_trace_quadratic_bound {n : Type} [Fintype n] (P Q : Matrix n n ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Matrix n n ℝ) (x : ℝ),
    (∀ p q, |Y p q| ≤ x) → ((P * Y * Q)ᵀ * (P * Y * Q)).trace ≤ K * x ^ 2 := by
  refine ⟨∑ q, ∑ p, (∑ t, ∑ s, |P p s| * |Q t q|) ^ 2, by positivity, fun Y x h => ?_⟩
  simp only [trace, diag_apply, Matrix.mul_apply (M := (P * Y * Q)ᵀ), transpose_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ => ?_
  rw [← sq, ← mul_pow, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_))
  rw [abs_mul, abs_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (h s t) (by positivity)

theorem exp_neg_mul_pow_bounded {δ : ℝ} (h : 0 < δ) (n : ℕ) : ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (-(δ * t)) * (1 + t) ^ n ≤ K := by
  refine ⟨n.factorial * Real.exp δ / δ ^ n, fun t ht => ?_⟩
  have := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at this
  rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

theorem normalized_inverse_of_reduced_period (determinant_product_equations_of_pos : binary_relation_polynomials) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 < B ∧ ∀ ρ : WittCoordinateLift g, Med_100 c ρ → 0 ≤ witt_lift_scale ρ ∧
    (∀ p q, |complex_of_rooted_direction_system ρ p q| ≤ B * (1 + witt_lift_scale ρ)) ∧ 1 ≤ B * (ρ.map im).det ∧ (ρ.map im).det ≤ B * (1 + witt_lift_scale ρ) ^ g := by
  obtain ⟨c', h', h⟩ := determinant_product_equations_of_pos g c hc
  have ist_101 := inv_pos.2 hc
  have ite_101 := inv_pos.2 h'
  have p1 : (0 : ℝ) ≤ g.factorial * c'⁻¹ ^ g := by positivity
  have p2 : (0 : ℝ) ≤ g.factorial * c⁻¹ ^ g := by positivity
  refine ⟨c⁻¹ + c'⁻¹ + g.factorial * c'⁻¹ ^ g + g.factorial * c⁻¹ ^ g, by linarith, fun ρ r => ?_⟩
  have frame_residual : ∀ i, 0 ≤ (ρ i i).im := fun i => hc.le.trans (r.2.1 i)
  have t0 : 0 ≤ witt_lift_scale ρ := Finset.sum_nonneg fun i _ => frame_residual i
  have evr_100 : ∀ p q, |(ρ p q).im| ≤ c⁻¹ * (1 + witt_lift_scale ρ) := fun p q => by
    rw [le_inv_mul_iff₀ hc]
    linarith [r.2.2.1 p q, show (ρ p p).im ≤ witt_lift_scale ρ from
      Finset.single_le_sum (f := fun i => (ρ i i).im) (fun i _ => frame_residual i) (Finset.mem_univ p)]
  have blm_100 : ∀ p q, |(complex_of_rooted_direction_system ρ + aeval_zero_of_universal_vanishing (ρ.map im)) p q| ≤ c'⁻¹ := fun p q => by
    rw [← mul_one c'⁻¹, le_inv_mul_iff₀ h']
    exact (h ρ r).2 p q
  have d0 : 0 < (ρ.map im).det := r.1.2.det_pos
  refine ⟨t0, fun p q => ?_, ?_, ?_⟩
  · have def_100 : |aeval_zero_of_universal_vanishing (ρ.map im) p q| ≤ c⁻¹ * (1 + witt_lift_scale ρ) := by
      have : 0 ≤ c⁻¹ * (1 + witt_lift_scale ρ) := by positivity
      rcases p with p | p <;> rcases q with q | q <;> simp [aeval_zero_of_universal_vanishing, evr_100, this]
    have par_102 := abs_sub ((complex_of_rooted_direction_system ρ + aeval_zero_of_universal_vanishing (ρ.map im)) p q) (aeval_zero_of_universal_vanishing (ρ.map im) p q)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at par_102
    nlinarith [blm_100 p q]
  · have := Matrix.det_le (A := (ρ.map im)⁻¹) (abv := AbsoluteValue.abs) (x := c'⁻¹) fun p q => by
      simpa [complex_of_rooted_direction_system, aeval_zero_of_universal_vanishing] using blm_100 (.inr p) (.inl q)
    rw [det_nonsing_inv, Ring.inverse_eq_inv', AbsoluteValue.abs_apply, abs_of_pos (inv_pos.2 d0), Fintype.card_fin,
      nsmul_eq_mul, inv_le_iff_one_le_mul₀ d0] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) d0.le)
  · have := Matrix.det_le (A := ρ.map im) (abv := AbsoluteValue.abs) evr_100
    rw [AbsoluteValue.abs_apply, abs_of_pos d0, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem weighted_norm_sq_invariant (d : ApproximateRootTranslations 𝔥 a j w) (γ : G) {τ : WittCoordinateLift g} (t : τ ∈ exists_uniform_specialization_bounds 𝔥) (x : ℂ) :
    ‖j γ τ ^ k * x‖ ^ 2 * ((a γ τ).map im).det ^ (w * k) = ‖x‖ ^ 2 * (τ.map im).det ^ (w * k) := by
  rw [pow_mul, pow_mul, ← d.exists_universal_support_polynomial γ τ t, norm_mul, norm_pow]
  ring

theorem weighted_norm_of_arithmetic_action (H : IrreducibleChartCriterion) (S : RationalBoxApproximation 𝔥 a j w G₀ M 𝒯) (hf : IsForm_1 𝔥 a j w G₀ k f) {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ∀ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ) →
      ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + witt_lift_scale (arithmeticAction_1 γ.1 τ)) ^ n := by
  obtain ⟨τ₀, t₀, Y, mixed_anticommutator_eq_scaled_delta, y2⟩ := S.exists_limit_polynomial_system.ne
  obtain ⟨n1, power_growth_estimate_of_le_pow, -⟩ := (H.polynomial_matrix_data_5 g τ₀).2.1 𝔥 ⟨t₀, S.exists_limit_polynomial_system.sp, (((H.l1 g).1 τ₀ t₀).2.2.2.2 Y).1 y2 ▸ mixed_anticommutator_eq_scaled_delta⟩
  have fin := H.witt_linear_map g c 𝔥 τ₀ hc n1
  rw [← power_growth_estimate_of_le_pow] at fin
  haveI := (H.a2 g M 𝒯 S.field_tower_polynomial_criterion).2.2.1
  obtain ⟨C, n, hC⟩ := hf.scaled_span_pow_mul_mem
  obtain ⟨B, constantZero_1, hB⟩ := normalized_inverse_of_reduced_period (g := g) H.determinant_product_equations_of_pos hc
  choose K K0 hK using fun γ : GermExpressionBound g => exists_trace_quadratic_bound (graph_coordinates γ⁻¹) (graph_coordinates γ⁻¹)⁻¹
  let φ : GermExpressionBound g → Set (WittCoordinateLift g) × (GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) := fun γ => (arithmeticAction_1 γ.1 '' exists_uniform_specialization_bounds 𝔥, γ)
  obtain ⟨L, hL⟩ := ((fin.prod Set.finite_univ).image fun x => K (Function.invFun φ x)).bddAbove
  refine ⟨|C| * (1 + |L| * B ^ 2) ^ n, 2 * n, by positivity, fun τ t γ r => ?_⟩
  have kl := (hL ⟨φ γ, ⟨⟨⟨γ, rfl⟩, _, ⟨τ, t, rfl⟩, r⟩, trivial⟩, rfl⟩).trans (le_abs_self L)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (Function.invFun_eq (f := φ) ⟨γ, rfl⟩)
  dsimp only at kl
  generalize Function.invFun φ (φ γ) = β at kl e1 e2
  obtain ⟨σ, s, e⟩ : arithmeticAction_1 γ.1 τ ∈ arithmeticAction_1 β.1 '' exists_uniform_specialization_bounds 𝔥 := e1.superset ⟨τ, t, rfl⟩
  have spe_100 : arithmeticAction_1 β⁻¹.1 (arithmeticAction_1 γ.1 τ) = σ := by rw [← e, inverse_action_action H.exists_square_decomposition_of_quartic β s.1]
  obtain ⟨γ', m, x⟩ := S.sep _ (QuotientGroup.eq.1 e2) τ t (by rwa [matrix_mul_action_eq_comp_apply H.exists_square_decomposition_of_quartic _ _ t.1, spe_100])
  have finite_prime_condition_of_max_valuation_diff : a γ' τ = σ := by rw [(x τ t).1, matrix_mul_action_eq_comp_apply H.exists_square_decomposition_of_quartic _ _ t.1, spe_100]
  obtain ⟨t0, evr_100, -⟩ := hB _ r
  have blm_100 := hK β _ _ evr_100
  rw [← (det_im_arithmetic_action H.ac β⁻¹ r.1).2.1, spe_100] at blm_100
  have exi_122 : 0 ≤ ((complex_of_rooted_direction_system σ)ᵀ * complex_of_rooted_direction_system σ).trace := Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg (s := Finset.univ) fun q _ => mul_self_nonneg (complex_of_rooted_direction_system σ q p)
  rw [← weighted_norm_sq_invariant S.exists_limit_polynomial_system γ' t, ← hf.inv γ' m τ t, finite_prime_condition_of_max_valuation_diff, pow_mul _ 2, mul_assoc, ← mul_pow]
  refine (hC σ s _ ((((H.l1 g).1 σ s.1).2.2.2.2 _).2 rfl)).trans
    (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by linarith) ?_ n) (by positivity) (abs_nonneg C))
  nlinarith [mul_le_mul_of_nonneg_right kl (sq_nonneg (B * (1 + witt_lift_scale (arithmeticAction_1 γ.1 τ))))]

theorem large_degree_power_bounds (H : IrreducibleChartCriterion) (S : RationalBoxApproximation 𝔥 a j w G₀ M 𝒯) (hf : IsForm_1 𝔥 a j w G₀ k f) : ∃ (C δ : ℝ) (n : ℕ), 0 ≤ C ∧ 0 < δ ∧
    ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ∃ t : ℝ, 0 ≤ t ∧ ‖f τ‖ ^ 2 ≤ C * (1 + t) ^ n * ‖number_field_evaluation_estimate M τ‖ ^ (4 * (w * k)) ∧
      (∀ T ∈ 𝒯, ‖exists_bounded_eliminant_of_invariant_family M T τ‖ ≤ C * Real.exp (-(δ * t)) * ‖number_field_evaluation_estimate M τ‖ ^ 4 ^ g) ∧
      ‖number_field_evaluation_estimate M τ‖ ^ 4 * (τ.map im).det ≤ C * (1 + t) ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id S.field_tower_polynomial_criterion
  obtain ⟨C, n, C0, hC⟩ := weighted_norm_of_arithmetic_action H S hf hc
  obtain ⟨B, constantZero_1, hB⟩ := normalized_inverse_of_reduced_period (g := g) H.determinant_product_equations_of_pos hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  have p1 : 0 ≤ C * (B / δ ^ 4) ^ (w * k) := by positivity
  have p2 : 0 ≤ |D| / δ ^ 4 ^ g := by positivity
  have projection_eq_of_bracket_eq_zero : 0 ≤ |D| ^ 4 * B := by positivity
  refine ⟨C * (B / δ ^ 4) ^ (w * k) + |D| / δ ^ 4 ^ g + |D| ^ 4 * B, δ, n, by linarith, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t.1
  replace r := (H.inv_seven_mem_valuation_subring g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, evr_100, blm_100⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have d0 : 0 < (τ.map im).det := t.1.2.det_pos
  have h_loc_19278 : 0 < ((arithmeticAction_1 γ.1 τ).map im).det := r.1.2.det_pos
  have e : ‖number_field_evaluation_estimate M τ‖ ^ 4 * (τ.map im).det = ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)‖ ^ 4 * ((arithmeticAction_1 γ.1 τ).map im).det := by
    rw [← (det_im_arithmetic_action H.ac γ t.1).2.2, pow_mul ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)‖ 2 2, (H.a2 g M 𝒯 S.field_tower_polynomial_criterion).2.2.2.2.2.2.1 γ τ t.1]
    ring
  refine ⟨_, t0, ?_, fun T hT => ?_, ?_⟩
  · have l1 : 1 ≤ B / δ ^ 4 * (‖number_field_evaluation_estimate M τ‖ ^ 4 * (τ.map im).det) := by
      rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
      exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans
        (le_mul_of_one_le_right (by positivity) evr_100)
    refine le_trans (le_of_mul_le_mul_right ?_ (pow_pos d0 (w * k))) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C * (B / δ ^ 4) ^ (w * k) ≤ _ by linarith) (by positivity)) (by positivity))
    refine ((hC τ t γ r).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l1 (n := w * k)))).trans_eq ?_
    rw [mul_pow, mul_pow, pow_mul _ 4]
    ring
  · obtain ⟨π, ζ, z, tt, local_congruence_of_intertwining⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := local_congruence_of_intertwining τ t.1
    have map_zeta_ratio_inv_action : ∀ i, ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ) (π i)‖ = ‖s‖ * ‖number_field_evaluation_estimate M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have determinant_product_equations_of_fintype := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, map_zeta_ratio_inv_action, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at determinant_product_equations_of_fintype
    have unit_equation_ratio_height_le : δ ≤ ‖s‖ * ‖number_field_evaluation_estimate M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (map_zeta_ratio_inv_action i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show |D| / δ ^ 4 ^ g ≤ _ by linarith) (Real.exp_pos _).le) (by positivity))
    rw [exists_bounded_eliminant_of_invariant_family, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le unit_equation_ratio_height_le _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (determinant_product_equations_of_fintype.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le))
      (by positivity)
  · rw [e]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) blm_100 h_loc_19278.le (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem homogeneous_theta_variable (l : Sig_100 g M 𝒯) {T : Finset (FiniteRelationWitnesses g M)} (hT : T ∈ 𝒯) :
    (∏ i ∈ T, MvPolynomial.X i : MvPolynomial (FiniteRelationWitnesses g M) ℂ).IsHomogeneous (4 ^ g) := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  simpa [bs.card T hT] using MvPolynomial.IsHomogeneous.prod T (fun i => MvPolynomial.X i) (fun _ => 1)
    fun i _ => MvPolynomial.isHomogeneous_X ℂ i

theorem matrix_norm_bound_of_irreducible_chart (H : IrreducibleChartCriterion) : matrix_norm_bound_1 := by
  rintro g 𝔥 G _ a j w G₀ M 𝒯 S f ⟨k, hf⟩ T hT
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 S.field_tower_polynomial_criterion
  obtain ⟨-, -, -, nz, -, -, -, prepend_two_weights⟩ := H.a2 g M 𝒯 S.field_tower_polynomial_criterion
  have ch : InvariantPeriodFunction M (4 ^ g) (exists_bounded_eliminant_of_invariant_family M T) := by
    convert prepend_two_weights _ _ (homogeneous_theta_variable S.field_tower_polynomial_criterion hT) using 1
    funext τ
    simp [exists_bounded_eliminant_of_invariant_family]
  refine ⟨2 * e, 4 ^ g + 4 * (w * k) * e, by omega, (ch.integral_of_derivation_valuation_bounds.mono fun τ t => t.1).mul (hf.holo.pow _),
    fun τ t τ' t' s hs => ?_, ?_⟩
  · obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := S.field_tower_polynomial_criterion
    obtain ⟨δ, m, rfl⟩ := bs.sep τ t.1 τ' t'.1 ⟨s, fun z => nz τ' t'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, u, x⟩ := S.sep δ m τ t t'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (nz τ t.1)
    have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t.1
    simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
    have e2 := mul_right_cancel₀ (pow_ne_zero _ hi) e1
    have spe_100 : (j γ τ ^ k) ^ (2 * e) = s ^ (4 * (w * k) * e) :=
      calc _ = (j γ τ ^ 2) ^ (k * e) := by ring
        _ = (s ^ (2 * e)) ^ (2 * w * k) := by rw [(x τ t).2, e2]; ring
        _ = _ := by ring
    rw [ch.inv τ t.1 _ t'.1 s hs, ← (x τ t).1, hf.inv γ u τ t, mul_pow, spe_100]
    ring
  · obtain ⟨C, δ, n, C0, δ0, h⟩ := large_degree_power_bounds H S hf
    obtain ⟨K, hK⟩ := exp_neg_mul_pow_bounded δ0 (n * e)
    refine ⟨C * C ^ e * K, fun τ t => ?_⟩
    obtain ⟨x, x0, h1, h2, -⟩ := h τ t
    rw [norm_mul, norm_pow, pow_mul]
    refine (mul_le_mul (h2 T hT) (pow_le_pow_left₀ (by positivity) h1 e) (by positivity) (by positivity)).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK x x0)
        (show 0 ≤ C * C ^ e by positivity)) (by positivity)))
    generalize 4 ^ g = q
    generalize 1 + x = z
    ring

end differential_continuity_condition.matrix_norm_bound_1
