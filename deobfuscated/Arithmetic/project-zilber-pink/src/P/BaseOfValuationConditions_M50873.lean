import P.ExistsIntegralAdjointSeparator_M28303
import P.ExistsCommonNumberField_M05032
import P.DifferentialContinuityConditionHolds_M27063
import P.ExistsSymplecticPeriodReduction_M79796
import P.SymmetricMatrixOfUpperEntries_M99317

set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.SchemeSetting_1
open w_arith.AbelianHeights_1 Matrix Complex MvPolynomial

variable {g : ℕ}

theorem valuation_reduction_principle_holds_1 : valuation_reduction_principle := by
  intro g
  obtain ⟨c, hc, h⟩ := exists_symplectic_period_reduction g
  refine ⟨c, hc, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ, h1, h2, h3, h4⟩ := h τ hτ
  exact ⟨⟨γ, hγ⟩, (matrix_group_condition_holds g γ hγ τ hτ).2.1, h1,
    fun i j => (h2 i j).trans (min_le_left _ _), h3, h4⟩

theorem polynomial_chart_theorem : polynomial_chart_condition_1 :=
  chart_condition_of_elimination (polynomial_elimination_of_relations matrix_group_condition_holds exists_symplectic_period_reduction)

theorem upper_triangular_deformation_symmetric (τ : WittCoordinateLift g) {Δ : WittCoordinateLift g} (hΔ : Δ.IsSymm) (s : ℂ) :
    upper_triangular_deformation τ (s • upper_triangular_entries Δ) = τ + s • Δ := by
  have := symmetric_matrix_of_upper_entries hΔ
  rw [symmetric_matrix_of_upper] at this
  rw [upper_triangular_deformation]
  conv_rhs => rw [← this, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_assoc]

theorem theta_deformation_differentiable_at_zero (M : ℕ) {τ : WittCoordinateLift g} (hτ : Siegel_1 τ) (c : Der_100 g M) :
    DifferentiableAt ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) 0 := by
  obtain ⟨ε, hε, -, h⟩ := polynomial_relation_condition_holds_15 g M τ hτ
  exact ((h c).contDiffAt (Metric.ball_mem_nhds _ hε)).differentiableAt one_ne_zero

theorem eventually_deriv_ray {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ} (hF : DifferentiableAt ℂ F 0)
    (v : E) : deriv (fun s : ℂ => F (s • v)) 0 = fderiv ℂ F 0 v := by
  have h1 : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have h2 : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • v) := by rw [zero_smul]; exact hF.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv

section Level
variable {M : ℕ} [NeZero M]

theorem analytic_on_theta_coordinates (i : FiniteRelationWitnesses g M) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => number_field_evaluation_estimate M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ exi_130 g} := by
  intro τ₀ h₀
  have h1 : DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => upper_triangular_entries (Matrix.of τ - Matrix.of τ₀)) τ₀ := by
    refine differentiableAt_pi.2 fun p => ?_
    by_cases hp : p.1.1 = p.1.2
    · simp only [upper_triangular_entries, if_pos hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
    · simp only [upper_triangular_entries, if_neg hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
  have h2 : DifferentiableAt ℂ (fun t => theta_value_at_level M (upper_triangular_deformation (Matrix.of τ₀) t) (exi_103 i))
      (upper_triangular_entries (Matrix.of τ₀ - Matrix.of τ₀)) := by
    have : upper_triangular_entries (Matrix.of τ₀ - Matrix.of τ₀) = 0 := by
      ext p; simp [upper_triangular_entries]
    rw [this]; exact theta_deformation_differentiable_at_zero M h₀ _
  have e : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ exi_130 g}, number_field_evaluation_estimate M (Matrix.of τ) i = exists_integral_adjoint_separator i *
      theta_value_at_level M (upper_triangular_deformation (Matrix.of τ₀) (upper_triangular_entries (Matrix.of τ - Matrix.of τ₀))) (exi_103 i) := by
    intro τ hτ
    have := upper_triangular_deformation_symmetric (Matrix.of τ₀) (hτ.1.sub h₀.1) 1
    rw [one_smul, one_smul, add_sub_cancel] at this
    rw [this, theta_value_eq_scaled_eval]
  exact ((h2.comp τ₀ h1).const_mul (exists_integral_adjoint_separator i)).differentiableWithinAt.congr e (e τ₀ h₀)

theorem exists_theta_relation_witness (h2 : 2 ∣ M) (γ : GermExpressionBound g) : ∃ (π : FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M) (ζ : FiniteRelationWitnesses g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ (∀ T ∈ relation_witness_subsets g M, T.map π.toEmbedding ∈ relation_witness_subsets g M) ∧ ∀ τ ∈ exi_130 g, ∃ s : ℂ,
      s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
        ∀ i, number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ) (π i) = s * ζ i * number_field_evaluation_estimate M τ i := by
  obtain ⟨σ, ζ, hζ, hT, h⟩ := polynomial_continuity_of_multivariate_condition matrix_group_condition_holds g M h2
    (Nat.pos_of_ne_zero (NeZero.ne M)) γ.1 γ.2
  refine ⟨(exi_103.trans σ.symm).trans exi_103.symm, fun i => exists_integral_adjoint_separator (exi_103.symm (σ.symm (exi_103 i))) * ζ (σ.symm (exi_103 i)) / exists_integral_adjoint_separator i,
    fun i => by rw [div_pow, mul_pow, ex_reciprocal_pow_eq_one, ex_reciprocal_pow_eq_one, hζ]; simp, fun T hT' => ?_, fun τ hτ => ?_⟩
  · have hb := ((Set.toFinite {T : Finset (Der_100 g M) | admissible_rank_indices M T}).injOn_iff_bijOn_of_mapsTo
      (f := Finset.map σ.toEmbedding) fun T h => hT T h).1 (Finset.map_injective _).injOn
    obtain ⟨T', h1, e⟩ := hb.2.2 ((admissible_iff_mapped_rank_indices T).1 (mem_relation_witness_subsets_iff.1 hT'))
    have e' : T.map ((exi_103.trans σ.symm).trans exi_103.symm).toEmbedding = T'.map exi_103.symm.toEmbedding := by
      ext c
      have := Finset.ext_iff.1 e (σ (exi_103 c))
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply, Equiv.symm_symm]
      exact this.symm
    rw [e']
    exact mem_relation_witness_subsets_iff.2 (map_symm_map_eq_self T' h1).1
  · obtain ⟨s, hs, e⟩ := h τ hτ
    refine ⟨s, ?_, fun i => ?_⟩
    · rw [show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul, hs]; rfl
    · have := e (σ.symm (exi_103 i))
      rw [σ.apply_symm_apply] at this
      have ho := first_period_ne_zero_of_im_div_pos i
      rw [theta_value_eq_scaled_eval, theta_value_eq_scaled_eval]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [show arithmeticAction_1 γ.1 τ = siegel_transform γ.1 τ from rfl, this]
      field_simp

theorem exists_nonzero_witness_product (h4 : 4 ∣ M) (τ : WittCoordinateLift g) (hτ : τ ∈ exi_130 g) : ∃ T ∈ relation_witness_subsets g M, ∏ i ∈ T, number_field_evaluation_estimate M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := polynomial_degree_condition_holds_4 g M (Nat.pos_of_ne_zero (NeZero.ne M)) h4 τ hτ
  refine ⟨_, mem_relation_witness_subsets_iff.2 (map_symm_map_eq_self T hT).1, ?_⟩
  rw [prod_eq, (map_symm_map_eq_self T hT).2, evaluation_lift_eq_theta_value]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => first_period_ne_zero_of_im_div_pos i) h

theorem symmetric_direction_of_proportional_deriv (blo_104 : ∀ τ : WittCoordinateLift g, Siegel_1 τ → ∃ f : Frame g M, derivation_divergence M τ f ≠ 0) (τ : WittCoordinateLift g)
    (hτ : τ ∈ exi_130 g) (Δ : WittCoordinateLift g) (s : ℂ) (hΔ : Δ.IsSymm)
    (h : ∀ i, deriv (fun t : ℂ => number_field_evaluation_estimate M (τ + t • Δ) i) 0 = s * number_field_evaluation_estimate M τ i) : Δ = 0 := by
  classical
  obtain ⟨f, hf⟩ := blo_104 τ hτ
  have key : ∀ c : Der_100 g M, theta_value_at_level M τ c * -s +
      ∑ p, period_upper_entry M τ c p * (2 * Real.pi * I * upper_triangular_entries Δ p) = 0 := by
    intro c
    obtain ⟨i, rfl⟩ := exi_103.surjective c
    have h1 := h i
    simp only [theta_value_eq_scaled_eval, deriv_const_mul_field', ← upper_triangular_deformation_symmetric τ hΔ] at h1
    rw [eventually_deriv_ray (theta_deformation_differentiable_at_zero M hτ (exi_103 i))] at h1
    have h2 : ∀ p, period_upper_entry M τ (exi_103 i) p * (2 * Real.pi * I) =
        fderiv ℂ (fun t => theta_value_at_level M (upper_triangular_deformation τ t) (exi_103 i)) 0 (Pi.single p 1) := by
      intro p
      rw [period_upper_entry, div_mul_cancel₀ _ two_pi_I_ne_zero, ← eventually_deriv_ray (theta_deformation_differentiable_at_zero M hτ (exi_103 i))]
      have : ∀ t : ℂ, upper_triangular_deformation τ (t • (Pi.single p 1 : upper_triangular_indices g → ℂ)) = τ + t • upper_triangular_basis_matrix p := by
        intro t
        simp [upper_triangular_deformation, Pi.single_apply]
      simp only [this]
    have h3 : upper_triangular_entries Δ = ∑ p, upper_triangular_entries Δ p • (Pi.single p 1 : upper_triangular_indices g → ℂ) := by
      ext p; simp [Pi.single_apply]
    rw [h3, map_sum] at h1
    simp only [map_smul, smul_eq_mul, ← h2] at h1
    refine mul_left_cancel₀ (first_period_ne_zero_of_im_div_pos i) ?_
    rw [mul_add, show ∑ p, period_upper_entry M τ (exi_103 i) p * (2 * Real.pi * I * upper_triangular_entries Δ p) =
      ∑ p, upper_triangular_entries Δ p * (period_upper_entry M τ (exi_103 i) p * (2 * Real.pi * I)) from
        Finset.sum_congr rfl fun p _ => by ring, h1]
    ring
  have wed_100 := Matrix.eq_zero_of_mulVec_eq_zero hf
    (v := fun o : Option (upper_triangular_indices g) => o.elim (-s) fun p => 2 * Real.pi * I * upper_triangular_entries Δ p)
    (funext fun r => by
      rw [mulVec, dotProduct, Fintype.sum_option]
      exact key (f r))
  have h0 : upper_triangular_entries Δ = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun wed_100 (some p))).resolve_left two_pi_I_ne_zero
  rw [← symmetric_matrix_of_upper_entries hΔ, h0]
  simp [symmetric_matrix_of_upper]

omit [NeZero M] in
theorem theta_coordinates_arithmetic_action {γ : GermExpressionBound g} (h : γ ∈ trace_span_of_paired_scalars g M) : ∀ τ ∈ exi_130 g, HomogeneousEliminationData (number_field_evaluation_estimate M τ) (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)) := by
  have hS := differential_integral_condition_holds g
  have hM := differential_integrality_property_holds g
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by
      rw [show arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ from integer_matrix_bound g τ, one_smul]⟩
  | mul γ δ _ _ h1 h2 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h2 τ hτ
    obtain ⟨r, hr, e'⟩ := h1 (arithmeticAction_1 δ.1 τ) (hS _ _ δ.2 hτ).2
    exact ⟨r * s, mul_ne_zero hr hs, by
      rw [show arithmeticAction_1 (γ * δ).1 τ = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 τ) from (hM _ _ _ γ.2 δ.2 hτ).1, e', e, smul_smul]⟩
  | inv γ _ h1 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h1 (arithmeticAction_1 γ⁻¹.1 τ) (hS _ _ γ⁻¹.2 hτ).2
    rw [← show arithmeticAction_1 (γ * γ⁻¹).1 τ = arithmeticAction_1 γ.1 (arithmeticAction_1 γ⁻¹.1 τ) from (hM _ _ _ γ.2 γ⁻¹.2 hτ).1, mul_inv_cancel,
      show arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ from integer_matrix_bound g τ] at e
    exact ⟨s⁻¹, inv_ne_zero hs, by rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

end Level

theorem matrix_relation_condition_1 : base_condition_at_levels_divisible_by_four := by
  intro g c hc
  obtain ⟨M₁, h₁⟩ := multivariate_relation g c hc
  obtain ⟨M₂, p₂, h₂⟩ := polynomial_chart_theorem g
  obtain ⟨M₃, p₃, h₃⟩ := matrix_group_condition_4 g
  obtain ⟨M₄, p₄, h₄⟩ := matrix_group_generation_condition_holds g 2 le_rfl
  obtain ⟨M₅, p₅, h₅⟩ := polynomial_relation_holds_1 g
  refine ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄ * M₅, by positivity, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have analytic_complexity_bound : 4 ∣ M := dvd_trans ⟨(M₁ + 1) * M₂ * M₃ * M₄ * M₅, by ring⟩ hd
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ analytic_complexity_bound
  replace h₁ := h₁ M (Nat.le_of_succ_le (Nat.le_of_dvd hM
    (dvd_trans (⟨4 * M₂ * M₃ * M₄ * M₅, by ring⟩ : M₁ + 1 ∣ _) hd)))
  replace h₂ := h₂ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₃ * M₄ * M₅, by ring⟩ hd)
  replace h₃ := h₃ M hM (dvd_trans ⟨2 * (M₁ + 1) * M₂ * M₄ * M₅, by ring⟩ hd)
  replace h₄ := h₄ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₅, by ring⟩ hd) d2
  replace h₅ := h₅ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄, by ring⟩ hd)
  refine ⟨analytic_complexity_bound, analytic_on_theta_coordinates, fun T hT => card_admissible_eq_four_pow (mem_relation_witness_subsets_iff.1 hT), exists_theta_relation_witness d2, exists_nonzero_witness_product analytic_complexity_bound, ?_, ?_, ?_, ?_,
    symmetric_direction_of_proportional_deriv h₅⟩
  · obtain ⟨C, δ, hδ, h⟩ := h₁
    refine ⟨C, δ, hδ, fun τ ⟨hτ, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ => ?_⟩
    obtain ⟨⟨c', shifted_commutator_sandwich_eq_zero⟩, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h τ hτ
      ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), add_le_mul_add_div, mul_pow_add_sq_le⟩
    refine ⟨⟨exi_103.symm c', ?_⟩, fun i => ?_, fun T hT => ?_⟩
    · rwa [theta_value_eq_scaled_eval, norm_mul, norm_separator_eq_one, one_mul, Equiv.apply_symm_apply]
    · rw [theta_value_eq_scaled_eval, norm_mul, norm_separator_eq_one, one_mul]; exact mul_106 _
    · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => norm_separator_eq_one i, one_mul, evaluation_lift_eq_theta_value]
      exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ ((admissible_iff_mapped_rank_indices T).1 (mem_relation_witness_subsets_iff.1 hT))
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (toScaledLaurentMonomialData x) (fun P h_loc_542 => by
        show eval (toScaledLaurentMonomialData x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, complex_auxiliary_function_1⟩ := ValuedEmbeddingAgreement.is_form_of_homogeneous_eval_comp (homogeneousComponent_isHomogeneous k P) (toScaledLaurentMonomialData (g := g) (M := M))
        refine (complex_auxiliary_function_1 x).trans (hP k Q hQ fun τ hτ => (complex_auxiliary_function_1 _).symm.trans ?_)
        show eval (toScaledLaurentMonomialData (number_field_evaluation_estimate M τ)) _ = 0
        rw [evaluation_lift_eq_theta_value]
        exact homogeneous_coefficient_transform P _ (fun s => h_loc_542 _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (admissible_iff_mapped_rank_indices T).1 (mem_relation_witness_subsets_iff.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • number_field_evaluation_estimate M τ := relation_witness_map_injective (by rw [map_smul, evaluation_lift_eq_theta_value]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [card_admissible_eq_four_pow (mem_relation_witness_subsets_iff.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, h_loc_24655⟩ := (theta_elimination_iff τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, h_loc_24655⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (theta_elimination_iff _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', h_loc_23187, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (h_loc_23187 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := complex_matrix_polynomial_property CoordinateMap.differentiability_holds g M τ c hM d2 hτ
    have shifted_commutator_sandwich_eq_zero := e1 0 c'
    have mul_106 := e2 0 c
    rw [mulVec_zero] at shifted_commutator_sandwich_eq_zero mul_106
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : κ * theta_value_at_level M τ c' = h 0 * ε c' * theta_value_at_level M τ c' := by
      rw [← e] at shifted_commutator_sandwich_eq_zero
      exact (congrFun h_loc_24655 c').symm.trans shifted_commutator_sandwich_eq_zero
    have scaled_product_le_scaled_sq : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_div_cancel_left₀ _ (h0 0)]
    rw [scaled_product_le_scaled_sq] at mul_106
    exact mul_106
  · intro γ hγ
    obtain ⟨τ, hτ, hme_109⟩ := matrix_group_property_holds g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (arithmeticAction_1 γ.1 τ) hτ (differential_integral_condition_holds g _ _ γ.2 hτ).2
      ((theta_elimination_iff _ _).1 (theta_coordinates_arithmetic_action hγ τ hτ))
    let d : GermExpressionBound g := ⟨δ, hδ⟩
    have hM' := differential_integrality_property_holds g
    have hfix : siegel_action (d⁻¹ * γ).1 τ = τ := by
      rw [show siegel_action (d⁻¹ * γ).1 τ = siegel_action d⁻¹.1 (arithmeticAction_1 γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show siegel_action (d⁻¹ * d).1 τ = siegel_action d⁻¹.1 (siegel_action δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact integer_matrix_bound g τ
    have h_loc_15429 : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases hme_109 _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [h_loc_15429, h1, mul_one]; exact hcg
    · right; rw [h_loc_15429, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem base_of_valuation_conditions : absolute_value_hypothesis := absolute_value_hypothesis_of_matrix_condition matrix_relation_condition_1

theorem matrix_bound_of_lie_comparison (hA : uniform_lie_comparison) : signed_level_relation_witness_backward_orbit := matrix_bound_of_uniform_lie_comparison matrix_relation_condition_1 valuation_reduction_principle_holds_1 hA

end SiegelGeometry.SchemeSetting_1
