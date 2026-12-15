import P.InvariantSiegelFamily_M85262
import P.PermutedCoordinateValuationGap_M68241
import P.ExistsUniformTraceBound_M45529

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix Complex Metric Filter Topology finite_scale_index.L finite_scale_index.Z.PolynomialDifferentials_2
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
variable {D : IsHypersurfacePresentation}

theorem exists_interpolating_coordinates {M κ : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [Fintype κ] (S : Submodule ℂ M) {e : ℕ}
    (h : Module.finrank ℂ S = e) (Λ : M →ₗ[ℂ] κ → ℂ) (inj : ∀ ξ ∈ S, Λ ξ = 0 → ξ = 0) :
    ∃ I : Fin e → κ, ∀ τ, ∃ ξ ∈ S, Λ ξ ∘ I = τ ∧ ‖Λ ξ‖ ≤ e * ‖τ‖ := by
  let b := (Module.finBasisOfFinrankEq ℂ S h).equivFun.symm
  have k : ∀ v, LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap) *ᵥ v = Λ (b v) := fun v => LinearMap.toMatrix'_mulVec _ v
  obtain ⟨I, hI⟩ := exists_complementary_rank_minor (LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap)) fun v z =>
    b.map_eq_zero_iff.1 (Subtype.ext (inj _ (b v).2 ((k v).symm.trans z)))
  refine ⟨I, fun τ => ?_⟩
  obtain ⟨v, a⟩ := hI τ
  rw [k] at a
  exact ⟨_, (b v).2, a⟩

theorem translated_threshold_lie_estimate (c : HomogeneousConePresentation D) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Fin c.N → ℂ) (ε K : ℝ), 0 < ε ∧ 0 < K ∧
    DifferentiableOn ℂ Φ (ball (fif_100 1) ε) ∧ (∀ h ∈ ball (fif_100 1) ε, ‖Φ h - c.cd D.y₀‖ ≤ K * ‖h - fif_100 1‖) ∧
    (∀ Z, fderiv ℂ Φ (fif_100 1) (fif_100 (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, differential_height_family_condition D h → fif_100 (h.map ofReal) ∈ ball (fif_100 1) ε → c.pt (Φ (fif_100 (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (D := D)
  obtain ⟨F, constraint_indicator_product, joint_observable_filtration⟩ := holds_after_finite_extension.AnalyticMap_3.left c
  obtain ⟨Φ, analytic_at_of_det_ne_zero, fderiv_coordinate_map, k⟩ := permuted_coordinate_valuation_gap D _ m0 _ m0
  replace analytic_at_of_det_ne_zero : AnalyticAt ℂ Φ (fif_100 1) := analytic_at_of_det_ne_zero
  have shifted_commutator_sandwich_eq_zero : ∀ᶠ g in 𝓝 (fif_100 (1 : transform_compatible D.n ℂ)), N.ProductFieldAutomorphism D g → ∃ y ∈ Set.univ, N.real_pair_transform_condition D g D.y₀ y ∧ D.co D.y₀ y = Φ g := k _ univ_mem
  have mul_106 : ∀ᶠ g in 𝓝 (fif_100 (1 : transform_compatible D.n ℂ)), ∀ h, differential_height_family_condition D h → fif_100 (h.map ofReal) = g → F (Φ g) = c.cd (h *ᵥ D.y₀) := shifted_commutator_sandwich_eq_zero.mono fun g a h r e => by
    subst e
    obtain ⟨y, -, evr_100, blm_100⟩ := a (product_automorphism_of_real_1 r.1)
    rw [← blm_100, analytic_on_complex_ball.Y.eq_mul_vec_of_real_pair evr_100]
    exact joint_observable_filtration _ (r.2 _ m0)
  have a2 : AnalyticAt ℂ (fun g => F (Φ g)) (fif_100 1) := (holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials F _).comp analytic_at_of_det_ne_zero
  have e1 : F (Φ (fif_100 1)) = c.cd D.y₀ := (mul_106.self_of_nhds 1 ⟨N.AnalyticDerivatives.identity_product_field_automorphism, fun y hy => by rwa [one_mulVec]⟩
    (congrArg fif_100 (Matrix.map_one _ ofReal_zero ofReal_one))).trans (by rw [one_mulVec])
  obtain ⟨K, K0, hK⟩ := Asymptotics.isBigO_iff'.1 a2.differentiableAt.isBigO_sub
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (a2.eventually_analyticAt.and (hK.and mul_106))
  refine ⟨fun g => F (Φ g), F ∘ₗ (D.pm D.y₀).mulVecLin, ε, K, ε0, K0, fun g hg => (hε g hg).1.differentiableAt.differentiableWithinAt,
    fun g hg => e1 ▸ (hε g hg).2.1, fun Z => ⟨?_, ?_⟩, fun h r hg => ?_⟩
  · have := ((LinearMap.toContinuousLinearMap F).hasFDerivAt.comp (fif_100 1) analytic_at_of_det_ne_zero.differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (· (fif_100 (ad D.L ℂ Z))) this).trans (congrArg F (fderiv_coordinate_map Z rfl))
  · obtain ⟨w, hw⟩ := holds_after_finite_extension.AnalyticContinuation_1.is_unit_of_specialized_block_matrix c lie_norm_bound lie_matrix_norm_bound Z
    show c.B *ᵥ F (D.pm D.y₀ *ᵥ Z) = _
    rw [← hw, constraint_indicator_product]
  · exact (congrArg c.pt ((hε _ hg).2.2 h r rfl)).trans (c.bij.2 _ (r.2 _ m0)).2.1

theorem power_series_map_of_derivations {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {n : ℕ} {δ K L ε r W : ℝ} {H A : E → transform_compatible n ℂ} (h : Inv_100 δ K H 1 A) (δ0 : 0 < δ) {Φ : (Fin n → Fin n → ℂ) → F} {v : F}
    (ε0 : 0 < ε) (h_loc_19327 : 0 < L) (d : DifferentiableOn ℂ Φ (ball (fif_100 1) ε)) (l : ∀ g ∈ ball (fif_100 1) ε, ‖Φ g - v‖ ≤ L * ‖g - fif_100 1‖)
    {U : F → G} (tendsto_inv_pow_at_top_zero : 0 < r) (u : DifferentiableOn ℂ U (ball v r)) (eventually_zero_of_wronskian_eq_zero : 0 < W) (tez_100 : δ⁻¹ ≤ W) (twm_100 : 2 * K / δ * ε⁻¹ ≤ W)
    (analytic_tensor_entry : L * (2 * K / δ) * r⁻¹ ≤ W) : (∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ fif_100 (H z) ∈ ball (fif_100 1) ε ∧ Φ (fif_100 (H z)) ∈ ball v r) ∧
      DifferentiableOn ℂ (fun z => U (Φ (fif_100 (H z)))) (ball 0 W⁻¹) ∧
        ∀ w, fderiv ℂ (fun z => U (Φ (fif_100 (H z)))) 0 w = fderiv ℂ U v (fderiv ℂ Φ (fif_100 1) (fif_100 (A w))) := by
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := h.fderiv_block_component δ0
  have s : ∀ {z : E} {k e : ℝ}, z ∈ ball (0 : E) W⁻¹ → 0 < e → k * e⁻¹ ≤ W → k * ‖z‖ < e := fun {z k e} hz e0 a => by
    rw [mul_inv_le_iff₀ e0] at a
    rw [mem_ball_zero_iff, ← mul_one W⁻¹, lt_inv_mul_iff₀ eventually_zero_of_wronskian_eq_zero] at hz
    exact (mul_le_mul_of_nonneg_right a (norm_nonneg z)).trans_lt (by rw [mul_right_comm]; exact mul_lt_of_lt_one_left e0 hz)
  have m : ∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ fif_100 (H z) ∈ ball (fif_100 1) ε ∧ Φ (fif_100 (H z)) ∈ ball v r := fun z hz => by
    have a1 : ‖z‖ < δ := (one_mul _).symm.trans_lt (s hz δ0 (by rwa [one_mul]))
    have a2 := f2 z (mem_ball_zero_iff.2 a1)
    have a3 := mem_ball_iff_norm.2 (a2.trans_lt (s hz ε0 twm_100))
    exact ⟨a1, a3, mem_ball_iff_norm.2 (((l _ a3).trans (mul_le_mul_of_nonneg_left a2 h_loc_19327.le)).trans_lt
      ((mul_assoc _ _ _).symm.trans_lt (s hz tendsto_inv_pow_at_top_zero analytic_tensor_entry)))⟩
  refine ⟨m, u.comp (d.comp (f1.mono fun z hz => mem_ball_zero_iff.2 (m z hz).1) fun z hz => (m z hz).2.1) fun z hz => (m z hz).2.2,
    fun w => ?_⟩
  have e1 : fif_100 1 = fif_100 (H 0) := by rw [h.zero]
  have e2 : v = Φ (fif_100 (H 0)) := by
    have := l _ (mem_ball_self ε0)
    rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
    rw [← e1, this]
  have d1 := (f1.differentiableAt (ball_mem_nhds _ δ0)).hasFDerivAt
  have d2 := (d.differentiableAt (ball_mem_nhds _ ε0)).hasFDerivAt
  have d3 := (u.differentiableAt (ball_mem_nhds _ tendsto_inv_pow_at_top_zero)).hasFDerivAt
  rw [← map_ring_bifiltration_exp_mul_exp]
  generalize fderiv ℂ U v = U' at d3 ⊢
  generalize fderiv ℂ Φ (fif_100 1) = Φ' at d2 ⊢
  rw [e1] at d2
  rw [e2] at d3
  exact congrArg (· w) (HasFDerivAt.comp (f := fun z => Φ (fif_100 (H z))) 0 d3 (HasFDerivAt.comp (f := fun z => fif_100 (H z)) 0 d2 d1)).fderiv

theorem norm_le_of_derivative_det_lower_bound {N : ℕ} {U : (Fin N → ℂ) → Fin N → ℂ} {v : Fin N → ℂ} {E : ℝ} (decode_assignment : 1 ≤ E) (u : DifferentiableOn ℂ U (ball v E⁻¹))
    (b : ∀ z ∈ ball v E⁻¹, ‖U z‖ ≤ 3) (d : E⁻¹ ≤ ‖(fderiv ℂ U v).det‖) (w : Fin N → ℂ) :
    ‖w‖ ≤ E * (N * (N.factorial * (6 * E) ^ N) * ‖fderiv ℂ U v w‖) := by
  have inverse_matrix_relations : 0 < E := one_pos.trans_le decode_assignment
  have s := analytic_coordinate_estimate (inv_pos.2 inverse_matrix_relations) u b
  have k := exists_bounded_inverse_1 (M := LinearMap.toMatrix' (fderiv ℂ U v).toLinearMap) (x := 6 * E) (by linarith) (fun i j =>
    (norm_le_pi_norm (fderiv ℂ U v (Pi.single j 1)) i).trans (((fderiv ℂ U v).le_opNorm _).trans (by
      rw [Pi.norm_single, norm_one, mul_one]; exact s.trans_eq (by rw [div_inv_eq_mul]; norm_num)))) w
  rw [LinearMap.det_toMatrix', LinearMap.toMatrix'_mulVec, Fintype.card_fin] at k
  rw [← inv_mul_le_iff₀ inverse_matrix_relations]
  exact (mul_le_mul_of_nonneg_right d (norm_nonneg w)).trans k

end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
