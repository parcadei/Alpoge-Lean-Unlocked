import P.AnalyticLocalSection_M20876
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

private lemma adjugate_conjugation_identity {n : Type} [Fintype n] [DecidableEq n] (X Y b : Matrix n n ℂ)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    X * Y.adjugate * b * Y * X.adjugate - (X.det * Y.det) • b =
      (X.det * Y.det) • (X * Y⁻¹ * b * (Y * X⁻¹) - b) := by
  have h_loc_2332 : X.adjugate = X.det • X⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hX, one_smul]
  have h_loc_20638 : Y.adjugate = Y.det • Y⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hY, one_smul]
  rw [h_loc_2332, h_loc_20638, smul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma matrix_conjugation_smul_cancel {n : Type} [Fintype n] [DecidableEq n] (k : ℂ) (hk : k ≠ 0)
    (P Q b : Matrix n n ℂ) (hPQ : P * Q = 1) :
    (k • P) * b * (k • P)⁻¹ = P * b * Q := by
  have hinv : (k • P)⁻¹ = k⁻¹ • Q := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul, hPQ])
  rw [hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [inv_mul_cancel₀ hk, one_smul]

private lemma linear_map_matrix_eq_sum_single {n : Type} [Fintype n] [DecidableEq n]
    (ℓ : Matrix n n ℂ →ₗ[ℂ] ℂ) (M : Matrix n n ℂ) :
    ℓ M = ∑ i, ∑ j, M i j * ℓ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

private lemma integral_matrix_mul_inverse_eq_one {g : TranslatedThresholdFamily} (γ : GermExpressionBound g) : integral_matrix_over_ring ℂ γ * integral_matrix_over_ring ℂ γ⁻¹ = 1 := by
  have h1 : g.ρ γ * g.ρ γ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [integral_matrix_over_ring]
  rw [show (Int.cast : ℤ → ℂ) = ⇑(Int.castRingHom ℂ) from rfl, ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem analytic_restriction_continuous : adjoint_eigenvalue_of_geometry := by
  unfold adjoint_eigenvalue_of_geometry adjoint_mem_and_neg_eigenvalue matrix_subspace_map_condition
  intro dedekind_valuation residue_submodule_spec_1 g m d _ _ U v1 C h S Γ 𝔥 s exists_congruent_lift_of_small_coordinates wei_121 hcov hpre hΓ h_mem_2487 hs hgm h0 exi_115 γ hγ V b hV hb
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ℓ : upper_half_plane_relation g ℂ →ₗ[ℂ] ℂ := φ.comp V.mkQ
  have hℓ : ∀ x ∈ V, ℓ x = 0 := fun x hx => by
    simp [ℓ, (Submodule.Quotient.mk_eq_zero V).mpr hx]
  change ℓ (period_relation_action ℂ γ b - b) = 0
  let determinant_product_equations : conjugate_point_condition g d (coordinate_linear_map_2 g × coordinate_linear_map_2 g) → upper_half_plane_relation g ℂ := fun p => Matrix.of fun i j => p.2.2 (i, j)
  let InvolutionPreservingRepresentation : conjugate_point_condition g d (coordinate_linear_map_2 g × coordinate_linear_map_2 g) → upper_half_plane_relation g ℂ := fun p =>
    determinant_product_equations p * (C.extended_automorphy_subgroup p.2.1).adjugate * b * C.extended_automorphy_subgroup p.2.1 * (determinant_product_equations p).adjugate -
      ((determinant_product_equations p).det * (C.extended_automorphy_subgroup p.2.1).det) • b
  let F : conjugate_point_condition g d (coordinate_linear_map_2 g × coordinate_linear_map_2 g) → ℂ := fun p => ℓ (InvolutionPreservingRepresentation p)
  have h_mem_281 : ∀ p ∈ S, AnalyticAt ℝ F p := by
    intro p hp
    refine AnalyticAt.restrictScalars (𝕜' := ℂ) ?_
    obtain ⟨hmul, -, dif_105⟩ := dedekind_valuation ℂ (conjugate_point_condition g d (coordinate_linear_map_2 g × coordinate_linear_map_2 g)) {p}
    have hE : matrix_analytic_on ℂ determinant_product_equations {p} := fun i j q _ => by
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : coordinate_linear_map_2 g × coordinate_linear_map_2 g => ℂ) (i, j)).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt q
    have hG : matrix_analytic_on ℂ (fun q : conjugate_point_condition g d (coordinate_linear_map_2 g × coordinate_linear_map_2 g) => C.extended_automorphy_subgroup q.2.1) {p} := by
      intro i j q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      have hpr : AnalyticAt ℂ (fun r : conjugate_point_condition g d (coordinate_linear_map_2 g × coordinate_linear_map_2 g) => r.2.1) q :=
        ((ContinuousLinearMap.fst ℂ (invariant_forms_submodule g) (coordinate_linear_map_2 g × coordinate_linear_map_2 g → ℂ)).comp
          (ContinuousLinearMap.snd ℂ (d → ℂ) (EquivariantFiltrationFamily g (coordinate_linear_map_2 g × coordinate_linear_map_2 g)))).analyticAt q
      exact AnalyticAt.comp (x := q) (f := fun r : conjugate_point_condition g d (coordinate_linear_map_2 g × coordinate_linear_map_2 g) => r.2.1)
        (C.analytic_domain i j q.2.1 (h_mem_2487 q hp)) hpr
    have hbc : matrix_analytic_on ℂ (fun _ : conjugate_point_condition g d (coordinate_linear_map_2 g × coordinate_linear_map_2 g) => b) {p} := fun i j q _ => analyticAt_const
    obtain ⟨h_ne_zero_1122, h_le_8714, -⟩ := dif_105 _ determinant_product_equations hE
    obtain ⟨h_loc_23365, h_arg_11412, -⟩ := dif_105 _ _ hG
    have h4 := (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ hE h_arg_11412).1 hbc).1
      hG).1 h_le_8714).1
    have hM : ∀ i j, AnalyticAt ℂ (fun q => InvolutionPreservingRepresentation q i j) p := fun i j => by
      simp only [InvolutionPreservingRepresentation, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (h4 i j p rfl).sub (((h_ne_zero_1122 p rfl).mul (h_loc_23365 p rfl)).mul analyticAt_const)
    have hF : F = fun q => ∑ i, ∑ j, InvolutionPreservingRepresentation q i j * ℓ (Matrix.single i j 1) :=
      funext fun q => linear_map_matrix_eq_sum_single ℓ (InvolutionPreservingRepresentation q)
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hM i j).mul analyticAt_const
  let σ : (d → ℂ) → EquivariantFiltrationFamily g (coordinate_linear_map_2 g × coordinate_linear_map_2 g) := fun w => (s w, fun e => exists_congruent_lift_of_small_coordinates w e.1 e.2)
  have hσ : ContinuousAt σ wei_121 :=
    hs.prodMk (continuousAt_pi.2 fun e => (hgm e.1 e.2 wei_121 rfl).continuousAt)
  have h_loc_18084 : ∀ w, determinant_product_equations (w, σ w) = exists_congruent_lift_of_small_coordinates w := fun w => by ext i j; rfl
  have h_loc_2874 : ∀ᶠ w in 𝓝 wei_121, (w, σ w) ∈ S ∧ F (w, σ w) = 0 := by
    filter_upwards [exi_115] with w ⟨h_loc_23872, h_loc_7434, hc⟩
    refine ⟨h_loc_23872, ?_⟩
    obtain ⟨hμ, hY⟩ := C.ne (s w) h_loc_7434
    have h_loc_16047 := hc.1
    have hX : (exists_congruent_lift_of_small_coordinates w).det ≠ 0 := by
      rw [Matrix.det_mul] at h_loc_16047
      exact left_ne_zero_of_mul h_loc_16047
    have h_mem_1021 : IsUnit (C.extended_automorphy_subgroup (s w)).det := isUnit_iff_ne_zero.mpr hY
    have h_loc_20584 : IsUnit (exists_congruent_lift_of_small_coordinates w).det := isUnit_iff_ne_zero.mpr hX
    have h_loc_1853 : (C.G (s w))⁻¹ = C.μ (s w) • (C.extended_automorphy_subgroup (s w))⁻¹ := Matrix.inv_eq_right_inv (by
      rw [LocalSiegelChart.G, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
        Matrix.mul_nonsing_inv _ h_mem_1021])
    have hconj : exists_congruent_lift_of_small_coordinates w * (C.G (s w))⁻¹ * b * (exists_congruent_lift_of_small_coordinates w * (C.G (s w))⁻¹)⁻¹ =
        exists_congruent_lift_of_small_coordinates w * (C.extended_automorphy_subgroup (s w))⁻¹ * b * (C.extended_automorphy_subgroup (s w) * (exists_congruent_lift_of_small_coordinates w)⁻¹) := by
      rw [h_loc_1853, Matrix.mul_smul]
      refine matrix_conjugation_smul_cancel _ hμ _ _ b ?_
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ h_mem_1021, Matrix.mul_nonsing_inv _ h_loc_20584]
    have hmem := hc.2 V b hV hb
    dsimp only at hmem
    rw [hconj] at hmem
    simp only [F, InvolutionPreservingRepresentation, h_loc_18084]
    rw [adjugate_conjugation_identity _ _ _ hX hY, map_smul, hℓ _ hmem, smul_zero]
  have house_zero_2 := residue_submodule_spec_1 g d (coordinate_linear_map_2 g × coordinate_linear_map_2 g) h S Γ hcov hpre F h_mem_281 ⟨wei_121, σ, hσ, h_loc_2874⟩
  obtain ⟨hp0, h_ne_zero_699, hc0⟩ := exi_115.self_of_nhds
  have h_loc_4694 : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hq := hcov.der_100 γ⁻¹ h_loc_4694 (wei_121, σ wei_121) hp0
  have h_mem_542 := house_zero_2 _ hq
  obtain ⟨κ, hκ, h_loc_2815⟩ := C.modular_action_equivariance γ⁻¹ (hΓ h_loc_4694) (s wei_121) (h_mem_2487 _ hp0)
  obtain ⟨hμ0, hA⟩ := C.ne (s wei_121) h_ne_zero_699
  set A := C.extended_automorphy_subgroup (s wei_121) with h_arg_14139
  have h_loc_504 : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hPi : integral_matrix_over_ring ℂ γ⁻¹ * integral_matrix_over_ring ℂ γ = 1 := by
    simpa using integral_matrix_mul_inverse_eq_one γ⁻¹
  have hX : (exists_congruent_lift_of_small_coordinates wei_121).det ≠ 0 := by
    have := hc0.1
    rw [Matrix.det_mul] at this
    exact left_ne_zero_of_mul this
  have h_ne_zero_264 : (integral_matrix_over_ring ℂ γ⁻¹).det ≠ 0 := by
    intro h_loc_23187
    have := congrArg Matrix.det hPi
    rw [Matrix.det_mul, h_loc_23187, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hY : (κ • (integral_matrix_over_ring ℂ γ⁻¹ * A)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero h_ne_zero_264 hA)
  have hXe : exists_congruent_lift_of_small_coordinates wei_121 = (C.μ (s wei_121))⁻¹ • A := h0
  have h_loc_5972 : (exists_congruent_lift_of_small_coordinates wei_121)⁻¹ = C.μ (s wei_121) • A⁻¹ := Matrix.inv_eq_right_inv (by
    rw [hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
      Matrix.mul_nonsing_inv _ h_loc_504])
  have h_loc_18723 : (κ • (integral_matrix_over_ring ℂ γ⁻¹ * A))⁻¹ = κ⁻¹ • (A⁻¹ * integral_matrix_over_ring ℂ γ) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ h_loc_504, hPi])
  have hXY : exists_congruent_lift_of_small_coordinates wei_121 * (κ • (integral_matrix_over_ring ℂ γ⁻¹ * A))⁻¹ = ((C.μ (s wei_121))⁻¹ * κ⁻¹) • integral_matrix_over_ring ℂ γ := by
    rw [h_loc_18723, hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_left _ _ h_loc_504]
  have hYX : κ • (integral_matrix_over_ring ℂ γ⁻¹ * A) * (exists_congruent_lift_of_small_coordinates wei_121)⁻¹ = (κ * C.μ (s wei_121)) • integral_matrix_over_ring ℂ γ⁻¹ := by
    rw [h_loc_5972, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_right _ _ h_loc_504]
  simp only [F, InvolutionPreservingRepresentation, exists_rational_matrix_polynomials] at h_mem_542
  rw [show determinant_product_equations (wei_121, act_on_analytic_coordinates γ⁻¹ (σ wei_121).1, (σ wei_121).2) = exists_congruent_lift_of_small_coordinates wei_121 from by ext i j; rfl,
    show (σ wei_121).1 = s wei_121 from rfl, h_loc_2815, adjugate_conjugation_identity _ _ _ hX hY, hXY, hYX, map_smul,
    smul_eq_mul] at h_mem_542
  have hconj : ((C.μ (s wei_121))⁻¹ * κ⁻¹) • integral_matrix_over_ring ℂ γ * b * ((κ * C.μ (s wei_121)) • integral_matrix_over_ring ℂ γ⁻¹) =
      period_relation_action ℂ γ b := by
    simp only [period_relation_action, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show κ * C.μ (s wei_121) * ((C.μ (s wei_121))⁻¹ * κ⁻¹) = 1 by field_simp, one_smul]
  rw [hconj] at h_mem_542
  exact (mul_eq_zero.mp h_mem_542).resolve_left (mul_ne_zero hX hY)

end finite_scale_index.holds_after_finite_extension
