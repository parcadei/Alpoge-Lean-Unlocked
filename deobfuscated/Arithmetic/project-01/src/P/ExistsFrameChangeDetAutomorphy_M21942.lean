import P.BoundedDoubledCoordinates_M38260
import P.ExistsUniformLocalOscillationBound_M03768
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem arithmetic_action_mul_2 (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (δ γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : arithmeticAction_1 (δ * γ).1 τ = arithmeticAction_1 δ.1 (arithmeticAction_1 γ.1 τ) := by
  obtain ⟨a1, a2, -, le_one_sub_inv_mul⟩ := exists_square_decomposition_of_quartic g
  rw [a1, a1, a1, ← ((le_one_sub_inv_mul _ (a2 γ).1).2 τ h).2.2 _ (a2 δ).1]
  exact congrArg (upper_half_plane_action · τ) (integral_matrix_mul (R := ℚ) δ γ)

theorem arithmetic_action_one_9 (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  obtain ⟨a1, -, a3, -⟩ := exists_square_decomposition_of_quartic g
  rw [a1]
  exact (congrArg (upper_half_plane_action · τ) (integral_matrix_one (R := ℚ))).trans (a3 τ).1

theorem inverse_period_action_mem_iff {γ : GermExpressionBound g} {𝔩 h_arg_6425 : Lie g} (h : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) (A : upper_half_plane_relation g ℚ) : period_relation_action ℚ γ⁻¹ A ∈ 𝔩 ↔ A ∈ h_arg_6425 := by
  have := h (period_relation_action ℚ γ⁻¹ A)
  rw [show exists_derivation_over_algebraic_extension γ.1 = integral_matrix_over_ring ℚ γ from rfl, integral_matrix_inv] at this
  rw [this]
  exact iff_of_eq (congrArg (· ∈ h_arg_6425) (period_action_inv_cancel γ A))

theorem exists_compatible_arithmetic_action (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (α : GermExpressionBound g) {τ : WittCoordinateLift g} {𝔥 : Lie g} (h : root_coordinate_condition 𝔥 τ) :
    ∃ h_arg_9587, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension α.1) 𝔥 h_arg_9587 ∧ root_coordinate_condition h_arg_9587 (arithmeticAction_1 α.1 τ) ∧ ∀ N, subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N → subalgebra_compatibility (h_arg_9587 : Set (upper_half_plane_relation g ℚ)) N := by
  obtain ⟨evr_100, blm_100, def_100⟩ := lie_compatible_arithmetic_action g _ ((exists_square_decomposition_of_quartic g).2.1 α).1
  obtain ⟨h_arg_9587, hc⟩ := evr_100 𝔥
  obtain ⟨-, par_102, auxiliary_height_bound⟩ := def_100 _ _ hc
  rw [(exists_square_decomposition_of_quartic g).1]
  refine ⟨h_arg_9587, hc, ⟨(auxiliary_height_bound τ h.1.1).2.2.1 h.1, fun A hA B hB => ?_⟩, par_102 α rfl⟩
  rw [← inverse_period_action_mem_iff (blm_100 τ h.1.1).1, period_action_sub, period_relation_action_mul_1, period_relation_action_mul_1]
  exact h.2 _ ((inverse_period_action_mem_iff hc A).2 hA) _ ((inverse_period_action_mem_iff hc B).2 hB)

theorem projective_point_field_arithmetic_action (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (α : GermExpressionBound g) {τ : WittCoordinateLift g} {Y : ℝ} (h : projective_point_field_condition τ Y) : projective_point_field_condition (arithmeticAction_1 α.1 τ) Y := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨evr_100, blm_100, def_100⟩ := lie_compatible_arithmetic_action g _ ((exists_square_decomposition_of_quartic g).2.1 α).1
  obtain ⟨h_arg_8307, hc⟩ := evr_100 𝔫
  obtain ⟨-, par_102, auxiliary_height_bound⟩ := def_100 _ _ hc
  rw [(exists_square_decomposition_of_quartic g).1]
  refine ⟨h_arg_8307, N, fun h => h1 (eq_bot_iff.2 fun A hA => ?_), (auxiliary_height_bound τ h2.1.1).2.1 h2,
    fun A hA => (inverse_period_action_mem_iff (blm_100 τ h2.1.1).1 A).1 (h3 ((inverse_period_action_mem_iff hc A).2 hA)), par_102 α rfl N h4, h5⟩
  have abv_100 := (inverse_period_action_mem_iff hc (period_relation_action ℚ α A)).1 (by rwa [period_action_inv])
  rw [h, LieSubalgebra.mem_bot] at abv_100
  rw [LieSubalgebra.mem_bot, ← period_action_inv α A, abv_100]
  simp [period_relation_action]

theorem mul_mem_real_lattice_span (P Q : HomogeneousDerivationPolynomial g ℤ) {Λ Λ' : Set (HomogeneousDerivationPolynomial g ℤ)} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ real_span_of_lattice Λ, etale_solution_span_pow P * y * etale_solution_span_pow Q ∈ real_span_of_lattice Λ' := fun y hy => by
  refine Submodule.span_le (p := (real_span_of_lattice Λ').comap ((LinearMap.mulRight ℝ (etale_solution_span_pow Q)).comp (LinearMap.mulLeft ℝ (etale_solution_span_pow P))))
    |>.2 ?_ hy
  rintro _ ⟨z, hz, rfl⟩
  exact Submodule.subset_span ⟨_, h z hz, by rw [homogeneous_eval_mul, homogeneous_eval_mul]; rfl⟩

theorem conjugate_germ_representation_apply {G : Type} [Group G] (α : GermExpressionBound g) (ρ : G →* GermExpressionBound g) (γ : G) : conjugate_germ_representation α ρ γ = α * ρ γ * α⁻¹ := rfl

theorem arithmetic_action_intertwines_2 (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (α δ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) :
    arithmeticAction_1 (α * δ * α⁻¹).1 (arithmeticAction_1 α.1 τ) = arithmeticAction_1 α.1 (arithmeticAction_1 δ.1 τ) := by
  rw [← arithmetic_action_mul_2 exists_square_decomposition_of_quartic _ _ h, ← arithmetic_action_mul_2 exists_square_decomposition_of_quartic _ _ h, inv_mul_cancel_right]

theorem germ_representation_image (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) {G : Type} [Group G] {ρ : Bool → G →* GermExpressionBound g} {𝒯 : Set (Bool → WittCoordinateLift g)} (h : Inv_100 ρ 𝒯)
    (α : Bool → GermExpressionBound g) : Inv_100 (fun j => conjugate_germ_representation (α j) (ρ j)) (aeval_preserves_congruence α '' 𝒯) where
  mem := by
    rintro _ ⟨τ, hτ, rfl⟩ j
    exact (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (h.mem τ hτ j)).1
  trace_span_of_paired_scalars := by
    rintro γ _ ⟨τ, hτ, rfl⟩
    exact ⟨_, h.trace_span_of_paired_scalars γ τ hτ, funext fun j => (arithmetic_action_intertwines_2 exists_square_decomposition_of_quartic _ _ (h.mem τ hτ j)).symm⟩
  conn := h.conn.image _ (continuousOn_pi.2 fun j => by
    simp only [aeval_preserves_congruence, (exists_square_decomposition_of_quartic g).1]
    exact ContinuousOn.comp (f := fun τ : Bool → WittCoordinateLift g => τ j) ((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 (α j)).1).1
      (continuous_apply j).continuousOn fun τ hτ => h.mem τ hτ j)
  four := fun j γ => by
    have e : (α j * ρ j γ * (α j)⁻¹).1 - 1 = (α j).1 * ((ρ j γ).1 - 1) * ((α j)⁻¹).1 := by
      rw [mul_sub, sub_mul, mul_one, coe_mul_inv]
      rfl
    have : Isr_100 4 ((α j * ρ j γ * (α j)⁻¹).1 - 1) := e ▸ relative_derivation_mul_right (relative_derivation_mul_left _ (h.four j γ)) _
    exact this
  key := by
    rintro i j Λ hΛ _ ⟨τ, hτ, rfl⟩ _ ⟨τ', hτ', rfl⟩ y hy
    have h1 := h.key i j {z | germ_derivation_polynomial (α j) * z * germ_derivation_polynomial (α i)⁻¹ ∈ Λ} (fun γ z hz => by
      have := hΛ γ _ hz
      simp only [conjugate_germ_representation_apply, _root_.mul_inv_rev, inv_inv, germ_map_mul, mul_assoc] at this
      rw [← mul_assoc (germ_derivation_polynomial (α j)⁻¹), germ_polynomial_inv_mul, one_mul, ← mul_assoc (germ_derivation_polynomial (α i)⁻¹), germ_polynomial_inv_mul, one_mul] at this
      simpa only [Set.mem_setOf_eq, mul_assoc] using this) τ hτ τ' hτ' _
      (mul_mem_real_lattice_span (germ_derivation_polynomial (α j)⁻¹) (germ_derivation_polynomial (α i)) (fun z hz => by
        simp only [Set.mem_setOf_eq, mul_assoc]
        rwa [germ_matrix_mul_inv, mul_one, ← mul_assoc, germ_matrix_mul_inv, one_mul]) y hy)
    have h2 := mul_mem_real_lattice_span (germ_derivation_polynomial (α j)) (germ_derivation_polynomial (α i)⁻¹) (Λ' := Λ) (fun z hz => hz) _ h1
    rw [← domain_scale_bound_transform] at h2
    simp only [mul_assoc] at h2
    rw [germ_mul_inverse_eq_one, mul_one, ← mul_assoc, germ_mul_inverse_eq_one, one_mul] at h2
    simpa only [aeval_preserves_congruence, (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (h.mem τ hτ _)).2, (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (h.mem τ' hτ' _)).2, period_action_sub] using h2
  split := fun j => by
    obtain ⟨Z, h1, h2⟩ := h.split j
    refine ⟨period_relation_action ℝ (α j) Z, fun γ => by rw [conjugate_germ_representation_apply, period_action_map_mul, period_action_map_mul, period_action_inv, h1], ?_⟩
    rintro U hU _ ⟨τ, hτ, rfl⟩ a ha
    have h3 : period_relation_action ℝ (α j) _ ∈ U := h2 (U.comap ((LinearMap.mulRight ℝ (integral_matrix_over_ring ℝ (α j)⁻¹)).comp
      (LinearMap.mulLeft ℝ (integral_matrix_over_ring ℝ (α j))))) (fun γ x hx => by
        have := hU γ (period_relation_action ℝ (α j) x) hx
        rw [conjugate_germ_representation_apply, period_action_map_mul, period_action_map_mul, period_action_inv] at this
        exact this) τ hτ (period_relation_action ℝ (α j)⁻¹ a) (by
        show period_relation_action ℝ (α j) _ ∈ U
        rwa [period_action_inv_cancel])
    simpa only [aeval_preserves_congruence, (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (h.mem τ hτ _)).2, period_action_sub, period_relation_action_mul_1, period_action_inv_cancel] using h3

theorem map_beta_apply (f : invariant_forms_submodule g → invariant_forms_submodule g) (a : HasComplexityBound g) (t : ℂ) : (a.map f).β t = f (a.β t) := rfl
theorem paired_action_apply (α : Bool → GermExpressionBound g) (τ : Bool → WittCoordinateLift g) (j : Bool) : aeval_preserves_congruence α τ j = arithmeticAction_1 (α j).1 (τ j) := rfl

theorem split_lie_quotient_of_maps_agree {a : HasComplexityBound g} {f₁ f₂ f₃ f₄ : invariant_forms_submodule g → invariant_forms_submodule g} (h : ((a.map f₁).map f₂).projective_chart_valuation_estimate)
    (he : ∀ t ∈ ball a.c a.R, f₂ (f₁ (a.β t)) = f₄ (f₃ (a.β t))) : SplitLieQuotient ((a.map f₁).map f₂) ((a.map f₃).map f₄) :=
  split_quotient_of_eq_on_ball_1 h rfl rfl he

theorem exists_frame_change_det_automorphy : differential_elimination_condition_1 := by
  intro deriv_eq_sub_base_value tensor_valuation_bound exists_square_decomposition_of_quartic lie_compatible_arithmetic_action specializes_of_normalized_monomials valuation_aeval_eq_one_map _ _ g
  refine ⟨fun c₀ G _ ρ 𝒯 A a τ₀ Y α h => ?_, fun α τ hτ => ⟨fun Y h => ?_, fun 𝔥 h =>
    (exists_compatible_arithmetic_action exists_square_decomposition_of_quartic lie_compatible_arithmetic_action α h).imp fun _ h => ⟨h.1, h.2.1⟩⟩⟩
  swap
  · have := projective_point_field_arithmetic_action exists_square_decomposition_of_quartic lie_compatible_arithmetic_action α⁻¹ h
    rwa [← arithmetic_action_mul_2 exists_square_decomposition_of_quartic _ _ hτ, inv_mul_cancel, arithmetic_action_one_9 exists_square_decomposition_of_quartic] at this
  obtain ⟨C, -, hE⟩ := valuation_aeval_eq_one_map g
  obtain ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := h.base
  have h2 := h.two
  have han : ∀ δ : GermExpressionBound g, AnalyticOnNhd ℂ (act_on_analytic_coordinates δ) (weight_submonoid g) := fun δ => ((tensor_valuation_bound g).2.2 δ).1
  have hmp : ∀ δ : GermExpressionBound g, Set.MapsTo (act_on_analytic_coordinates δ) (weight_submonoid g) (weight_submonoid g) := fun δ v wed_100 => ((deriv_eq_sub_base_value g).2.2.2 δ v wed_100).2.1
  have hsy : ∀ τ ∈ 𝒯, ∀ t, τ false = sym (a.β t) → aeval_preserves_congruence α τ false = sym ((a.map (act_on_analytic_coordinates (α false))).β t) :=
    fun τ hτ v wed_100 => by rw [map_beta_apply, act_on_analytic_coordinates, ← wed_100, (deriv_eq_sub_base_value g).1 _ (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic _ (h.pro_100.mem τ hτ _)).1, paired_action_apply]
  refine ⟨by linarith, germ_representation_image exists_square_decomposition_of_quartic h.pro_100 α, h.gen, ⟨chart_valuation_estimate_map evr_100 (han _) (hmp _), blm_100,
    (Real.exp_le_exp.2 (by linarith)).trans def_100, ⟨_, par_102, rfl⟩, hsy _ par_102 _ auxiliary_height_bound⟩, ?_, fun γ hγ j => ?_,
    fun m Q hQ hm hR => ?_⟩
  · obtain ⟨k, hk, hs⟩ := h.ch
    refine ⟨k + 1, by push_cast; linarith, fun γ hγ => ?_⟩
    refine (specializes_of_normalized_monomials _ _ SplitLieQuotient (SplitLieQuotient (g := g)) k 1 _ _ _).2.1 (arithmetic_hypotheses_map_1 (hs γ hγ) (han _) (hmp _))
      ((specializes_of_normalized_monomials _ _ SplitLieQuotient (SplitLieQuotient (g := g)) 0 0 _ _ a).2.2.2.1.1
        (split_lie_quotient_of_maps_agree (chart_valuation_estimate_map (chart_valuation_estimate_map evr_100 (han _) (hmp _)) (han _) (hmp _)) fun t ht => ?_))
    rw [← ((deriv_eq_sub_base_value g).2.2.2 _ _ (evr_100.2.2 ht)).2.2.2, ← ((deriv_eq_sub_base_value g).2.2.2 _ _ (evr_100.2.2 ht)).2.2.2, conjugate_germ_representation_apply,
      inv_mul_cancel_right]
  · have m1 := h.pro_100.mem _ par_102 j
    have dot_product_singleton_words := (symplectic_action_mem_and_intertwine exists_square_decomposition_of_quartic (ρ j γ) m1).1
    have e1 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
    have e2 : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
    have h3 := (((hE _ m1).2.2.2 _ dot_product_singleton_words).2 _ e1 (h.eq γ hγ j)).2.1 _ e2
    have h4 := (((hE _ m1).2.2.2 _ dot_product_singleton_words).2 _ (e1.trans e2) h3).2.2.2.1 (α j)
    rwa [paired_action_apply, conjugate_germ_representation_apply, arithmetic_action_intertwines_2 exists_square_decomposition_of_quartic _ _ m1]
  · obtain ⟨τ, hτ, h3, 𝔥, N, h4, h5, abv_100⟩ := h.pairing_bound_of_geometric_decay m Q hQ hm hR
    obtain ⟨h_arg_9587, -, h7, h_loc_9582⟩ := exists_compatible_arithmetic_action exists_square_decomposition_of_quartic lie_compatible_arithmetic_action (α false) h4
    have := Real.log_natCast_nonneg Q
    exact ⟨_, ⟨τ, hτ, rfl⟩, hsy τ hτ _ h3, h_arg_9587, N, by rwa [paired_action_apply], h_loc_9582 N h5,
      abv_100.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩

end SiegelGeometry.weighted_degree_sequence_condition
