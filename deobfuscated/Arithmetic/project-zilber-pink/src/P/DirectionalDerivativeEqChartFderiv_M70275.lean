import Mathlib
import P.ExistsIntegralCommutatorExpansion_M20025
import P.ExistsUniformTraceBound_M45529
import P.LieNormBound_M15518
import P.MemHomogeneousSystem_M78420
import P.DehomogenizationCoefficientSpec_M90307
import P.ExistsAuxiliaryPolynomialDegreeBound_M86458

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4
open Matrix MvPolynomial Filter Topology

section h_arg_12858
variable {D : IsHypersurfacePresentation}

theorem inverse_coordinate_affine_line (ch : holds_after_finite_extension.HomogeneousConePresentation D) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) {w : Fin ch.N → ℂ} {s : ℂ} (h : ch.cd y + s • w ∈ ch.Ω) :
    Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) = ch.pt (ch.cd y + s • w) := by
  have e : D.co D.y₀ y + s • (ch.B *ᵥ w) = D.co D.y₀ (ch.pt (ch.cd y + s • w)) := by
    rw [holds_after_finite_extension.AnalyticMap_3.lower_right_block ch h, mulVec_add, mulVec_smul, (ch.bij.2 y hy).2.2]
  have hx := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) ⟨_, (ch.bij.1 _ h).1, e.symm⟩
  set x := Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) with h_arg_1444
  have h1 : ch.B *ᵥ ch.cd x = ch.B *ᵥ (ch.cd y + s • w) := by
    rw [(ch.bij.2 x hx.1).2.2, hx.2, e, holds_after_finite_extension.AnalyticMap_3.lower_right_block ch h]
  have h2 := ch.op.2.2.2.1 h1
  rw [← (ch.bij.2 x hx.1).2.1, h2]

theorem directional_derivative_in_chart (ch : holds_after_finite_extension.HomogeneousConePresentation D) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) (f : complex_coordinate_condition D.n ℝ → ℂ) :
    W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (ch.B *ᵥ w) f y = deriv (fun s : ℂ => f (ch.pt (ch.cd y + s • w))) 0 := by
  unfold W.deriv_eval_eq_sum_linear_coeff_mul_deriv
  apply Filter.EventuallyEq.deriv_eq
  have hc : ContinuousAt (fun s : ℂ => ch.cd y + s • w) 0 := by fun_prop
  have h0 : ch.Ω ∈ 𝓝 ((fun s : ℂ => ch.cd y + s • w) 0) := by
    simpa using ch.op.1.mem_nhds (ch.bij.2 y hy).1
  filter_upwards [hc.preimage_mem_nhds h0] with s hs
  rw [inverse_coordinate_affine_line ch hy hs]

theorem deriv_line_eq_fderiv {N : ℕ} {F : (Fin N → ℂ) → ℂ} {u : Fin N → ℂ} (hF : DifferentiableAt ℂ F u) (w : Fin N → ℂ) :
    deriv (fun s : ℂ => F (u + s • w)) 0 = fderiv ℂ F u w := by
  have hl : HasDerivAt (fun s : ℂ => u + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add u
  have hF' : HasFDerivAt F (fderiv ℂ F u) ((fun s : ℂ => u + s • w) 0) := by simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).deriv

theorem directional_derivative_eq_chart_fderiv (ch : holds_after_finite_extension.HomogeneousConePresentation D) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) {f : complex_coordinate_condition D.n ℝ → ℂ}
    (hf : DifferentiableAt ℂ (fun v => f (ch.pt v)) (ch.cd y)) :
    W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (ch.B *ᵥ w) f y = fderiv ℂ (fun v => f (ch.pt v)) (ch.cd y) w := by
  rw [directional_derivative_in_chart ch hy]; exact deriv_line_eq_fderiv hf w

theorem exists_coordinate_preimages (ch : holds_after_finite_extension.HomogeneousConePresentation D) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) {β : Fin (W.differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} (hβ : W.AnalyticParametrization D β) :
    ∃ ω : Fin (W.differential_anticommutes_with_action D) → Fin ch.N → ℂ, ∀ a, ch.B *ᵥ ω a = β a :=
  ⟨fun a => (holds_after_finite_extension.AnalyticContinuation_1.is_unit_of_specialized_block_matrix ch hc ce (β a)).choose, fun a => (holds_after_finite_extension.AnalyticContinuation_1.is_unit_of_specialized_block_matrix ch hc ce (β a)).choose_spec.trans (hβ.2 a)⟩

theorem chart_differential_product_rule (ch : holds_after_finite_extension.HomogeneousConePresentation D) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cont_diff_at_transition : is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_criterion) {β : Fin (W.differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ}
    (hβ : W.AnalyticParametrization D β) (a : Fin (W.differential_anticommutes_with_action D)) (f g : complex_coordinate_condition D.n ℝ → ℂ) (κ : ℂ) (hf : D.DifferentiablePointGerm f) (hg : D.DifferentiablePointGerm g) :
    D.DifferentiablePointGerm (W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f) ∧ ∀ y ∈ D.X, W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (f * g) y = f y * W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) g y + g y * W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f y ∧
      ∀ u, Set.EqOn u (κ • f + g) D.X → W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) u y = κ * W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f y + W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) g y := by
  obtain ⟨ω, hω⟩ := exists_coordinate_preimages ch hc ce hβ
  have prepend_two_weights := (holds_after_finite_extension.AnalyticMap_3.integral_of_derivation_valuation_bounds ch cont_diff_at_transition f).1 hf
  have integral_projection_criterion := (holds_after_finite_extension.AnalyticMap_3.integral_of_derivation_valuation_bounds ch cont_diff_at_transition g).1 hg
  rw [← hω a]
  refine ⟨(holds_after_finite_extension.AnalyticMap_3.integral_of_derivation_valuation_bounds ch cont_diff_at_transition _).2 ?_, fun y hy => ⟨?_, fun u hu => ?_⟩⟩
  · have e : Set.EqOn (fun v => fderiv ℂ (fun v => f (ch.pt v)) v (ω a))
        (fun v => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (ch.B *ᵥ ω a) f (ch.pt v)) ch.Ω := fun v wed_100 => by
      have hv' := ch.bij.1 v wed_100
      dsimp only
      rw [directional_derivative_eq_chart_fderiv ch hv'.1 (ω a) (by rw [hv'.2]; exact (prepend_two_weights v wed_100).differentiableAt), hv'.2]
    exact (analyticOnNhd_congr ch.op.1 e).1
      (fun v m => ((ContinuousLinearMap.apply ℂ ℂ (ω a)).analyticAt _).comp (prepend_two_weights.fderiv v m))
  · have hfy := prepend_two_weights _ (ch.bij.2 y hy).1
    have hgy := integral_projection_criterion _ (ch.bij.2 y hy).1
    rw [directional_derivative_eq_chart_fderiv ch hy _ (f := f * g) (hfy.mul hgy).differentiableAt, directional_derivative_eq_chart_fderiv ch hy _ hgy.differentiableAt,
      directional_derivative_eq_chart_fderiv ch hy _ hfy.differentiableAt,
      show (fun v => (f * g) (ch.pt v)) = (fun v => f (ch.pt v)) * (fun v => g (ch.pt v)) from rfl,
      (hfy.differentiableAt.hasFDerivAt.mul hgy.differentiableAt.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, (ch.bij.2 y hy).2.1]
  · have hfy := prepend_two_weights _ (ch.bij.2 y hy).1
    have hgy := integral_projection_criterion _ (ch.bij.2 y hy).1
    have hU : (fun v => u (ch.pt v)) =ᶠ[𝓝 (ch.cd y)] fun v => κ * f (ch.pt v) + g (ch.pt v) := by
      filter_upwards [ch.op.1.mem_nhds (ch.bij.2 y hy).1] with v wed_100
      rw [hu (ch.bij.1 v wed_100).1]; rfl
    have hd := (hfy.differentiableAt.hasFDerivAt.const_mul κ).add hgy.differentiableAt.hasFDerivAt
    have hU' := hd.congr_of_eventuallyEq hU
    rw [directional_derivative_eq_chart_fderiv ch hy _ (f := u) hU'.differentiableAt, hU'.fderiv, directional_derivative_eq_chart_fderiv ch hy _ hfy.differentiableAt,
      directional_derivative_eq_chart_fderiv ch hy _ hgy.differentiableAt]
    simp [smul_eq_mul]

theorem ad_real_imag_of_neg_i_eigenvector {ξ : complex_coordinate_condition D.n ℂ} (h : D.complex_structure_intertwine D.y₀ *ᵥ ξ = -Complex.I • ξ) :
    ad D.L ℝ D.y₀ *ᵥ holds_after_finite_extension.NaturalScalarFamilyCondition.real_coordinate_map D.n ξ = holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_sublattice D.n ξ ∧ ad D.L ℝ D.y₀ *ᵥ holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_sublattice D.n ξ = -holds_after_finite_extension.NaturalScalarFamilyCondition.real_coordinate_map D.n ξ := by
  have e := holds_after_finite_extension.NaturalScalarFamilyCondition.complex_block_decomposition ξ
  set a := holds_after_finite_extension.NaturalScalarFamilyCondition.real_coordinate_map D.n ξ
  set b := holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_sublattice D.n ξ
  have h1 : D.complex_structure_intertwine D.y₀ *ᵥ ξ = block_mem_lie_algebra_iff (ad D.L ℝ D.y₀ *ᵥ a) + Complex.I • block_mem_lie_algebra_iff (ad D.L ℝ D.y₀ *ᵥ b) := by
    conv_lhs => rw [e]
    rw [mulVec_add, mulVec_smul, IsHypersurfacePresentation.complex_structure_intertwine, holds_after_finite_extension.NaturalScalarFamilyCondition.ad_mul_vec_block, holds_after_finite_extension.NaturalScalarFamilyCondition.ad_mul_vec_block]
  have h2 : -Complex.I • ξ = block_mem_lie_algebra_iff b + Complex.I • block_mem_lie_algebra_iff (-a) := by
    conv_lhs => rw [e]
    ext j
    simp only [block_mem_lie_algebra_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Complex.ofReal_neg]
    linear_combination (-(b j : ℂ)) * Complex.I_mul_I
  rw [h, h2] at h1
  have r1 := congrArg (holds_after_finite_extension.NaturalScalarFamilyCondition.real_coordinate_map D.n) h1
  have r2 := congrArg (holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_sublattice D.n) h1
  rw [holds_after_finite_extension.NaturalScalarFamilyCondition.real_part_complex_decomposition, holds_after_finite_extension.NaturalScalarFamilyCondition.real_part_complex_decomposition] at r1
  rw [holds_after_finite_extension.NaturalScalarFamilyCondition.imaginary_part_complex_pair, holds_after_finite_extension.NaturalScalarFamilyCondition.imaginary_part_complex_pair] at r2
  exact ⟨r1.symm, by rw [← r2]⟩

theorem twice_chart_dimension_le_ad_rank (ch : holds_after_finite_extension.HomogeneousConePresentation D) : 2 * ch.N ≤ (ad D.L ℝ D.y₀).rank := by
  let φ : (Fin ch.N → ℂ) →ₗ[ℝ] complex_coordinate_condition D.n ℝ := holds_after_finite_extension.NaturalScalarFamilyCondition.real_coordinate_map D.n ∘ₗ (ch.B.mulVecLin.restrictScalars ℝ)
  have hφ : ∀ u, φ u = holds_after_finite_extension.NaturalScalarFamilyCondition.real_coordinate_map D.n (ch.B *ᵥ u) := fun u => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [hφ] at hu
    obtain ⟨h1, -⟩ := ad_real_imag_of_neg_i_eigenvector (holds_after_finite_extension.AnalyticContinuation_1.complex_structure_basis_mul_vec ch u)
    rw [hu, mulVec_zero] at h1
    have e := holds_after_finite_extension.NaturalScalarFamilyCondition.complex_block_decomposition (ch.B *ᵥ u)
    rw [hu, ← h1] at e
    apply ch.op.2.2.2.1
    rw [e, mulVec_zero]
    ext j; simp [block_mem_lie_algebra_iff]
  have hle : LinearMap.range φ ≤ LinearMap.range (ad D.L ℝ D.y₀).mulVecLin := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨-, h2⟩ := ad_real_imag_of_neg_i_eigenvector (holds_after_finite_extension.AnalyticContinuation_1.complex_structure_basis_mul_vec ch u)
    exact ⟨-holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_sublattice D.n (ch.B *ᵥ u), by rw [Matrix.mulVecLin_apply, mulVec_neg, h2, neg_neg]; rfl⟩
  have := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact this

theorem linear_independent_of_matrix_image (ch : holds_after_finite_extension.HomogeneousConePresentation D) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) {β : Fin (W.differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} (hβ : W.AnalyticParametrization D β)
    {ω : Fin (W.differential_anticommutes_with_action D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) : LinearIndependent ℂ ω ∧ W.differential_anticommutes_with_action D = ch.N := by
  have li : LinearIndependent ℂ ω := by
    refine LinearIndependent.of_comp ch.B.mulVecLin ?_
    have : ch.B.mulVecLin ∘ ω = β := funext fun a => hω a
    rw [this]; exact hβ.1
  refine ⟨li, le_antisymm ?_ ?_⟩
  · simpa using li.fintype_card_le_finrank
  · have := twice_chart_dimension_le_ad_rank ch
    change ch.N ≤ (ad D.L ℝ D.y₀).rank / 2
    omega

theorem scaled_linear_forms_identity {m N : ℕ} (x x' t : Fin (m + 1) → ℂ) (l l' : Fin (m + 1) → (Fin N → ℂ) →L[ℂ] ℂ)
    (ω : Fin m → Fin N → ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (μ : (Fin N → ℂ) →L[ℂ] ℂ)
    (A : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) (hx : ∀ r, x' r = t r * x r)
    (hl : ∀ r u, l' r (A u) = t r * (l r u + x r * μ u)) (hC : ∀ a, A (∑ b, C b a • ω b) = ω a) :
    (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      (∏ r, t r) * (of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det * C.det := by
  have key : (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      diagonal t * ((of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        holds_after_finite_extension.AnalyticContinuation_1.eval_sum_elim_eq_algebra_map_mul 1 (fun q => ∑ b, μ (ω b) * C b q) C) := by
    ext r j
    rw [diagonal_mul, mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun q => ?_) j
    · simp [holds_after_finite_extension.AnalyticContinuation_1.eval_sum_elim_eq_algebra_map_mul, hx]
    · simp only [holds_after_finite_extension.AnalyticContinuation_1.eval_sum_elim_eq_algebra_map_mul, of_apply, Fin.cons_zero, Fin.cons_succ]
      rw [← hC q, hl]
      simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
  rw [key, det_mul, det_mul, det_diagonal, holds_after_finite_extension.AnalyticContinuation_1.coordinate_delta_identity, one_mul]
  ring

theorem complex_lift_eq_int_cast (γ : matrix_transformation_group D.n) : Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ = γ.1.map (Int.cast : ℤ → ℂ) := rfl

theorem chart_action_at_point (ch : holds_after_finite_extension.HomogeneousConePresentation D) (γ : matrix_transformation_group D.n) {v : Fin ch.N → ℂ} (h : v ∈ ch.Ω) :
    AnalyticAt ℂ (fun v => D.automorphy_factor_pow_ne_zero_and_continuous (Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ) (ch.pt v)) v := by
  have a : holds_after_finite_extension.AnalyticDifferentiation_5.matrix_regular_at ℂ (fun v => ad D.L ℂ (ch.B *ᵥ v)) v := .ad D.L (holds_after_finite_extension.AnalyticDifferentiation_5.polynomial_expression_bound_map_of_monomials ch.B.mulVecLin v)
  refine (((((holds_after_finite_extension.AnalyticDifferentiation_5.matrix_regular_at.const (D.exi_101 D.y₀ * Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ)).mul (((holds_after_finite_extension.AnalyticDifferentiation_5.matrix_regular_at.const 1).add a).add
    (a.sq_le_sum_norm_pow_sq.smul (2 : ℂ)⁻¹))).mul (.const (D.exi_101 D.y₀))).add (.const (1 - D.exi_101 D.y₀))).det.congr
      ((ch.op.1.eventually_mem h).mono fun x hx => ?_))
  beta_reduce
  rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, holds_after_finite_extension.AnalyticMap_3.lower_right_block ch hx, IsHypersurfacePresentation.e2]

theorem mul_pow_pred_eq_pow_mul_div {J : ℂ} (blo_104 : J ≠ 0) (m : ℕ) : (m : ℂ) * J ^ (m - 1) = J ^ m * ((m : ℂ) / J) := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, pow_succ]; field_simp

theorem deriv_automorphic_chart_transformation (ch : holds_after_finite_extension.HomogeneousConePresentation D) {γ : matrix_transformation_group D.n} (g : real_matrix_condition D.L D.y₀ γ) {v : Fin ch.N → ℂ} (wed_100 : v ∈ ch.Ω)
    {G : (Fin ch.N → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G ch.Ω) (m : ℕ)
    (h_measurable_43 : ∀ u ∈ ch.Ω, G (ch.cd (arithmeticAction_1 γ (ch.pt u))) = D.automorphy_factor_pow_ne_zero_and_continuous (Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ) (ch.pt u) ^ m * G u) (u : Fin ch.N → ℂ) :
    fderiv ℂ G (ch.cd (arithmeticAction_1 γ (ch.pt v))) (fderiv ℂ (fun v => ch.cd (arithmeticAction_1 γ (ch.pt v))) v u) =
      D.automorphy_factor_pow_ne_zero_and_continuous (Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ) (ch.pt v) ^ m * fderiv ℂ G v u +
        G v * ((m : ℂ) * D.automorphy_factor_pow_ne_zero_and_continuous (Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ) (ch.pt v) ^ (m - 1)) * fderiv ℂ (fun v => D.automorphy_factor_pow_ne_zero_and_continuous (Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ) (ch.pt v)) v u := by
  have m1 := (ch.bij.2 _ (holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le g (ch.bij.1 v wed_100).1)).1
  have blo_104 := chart_action_at_point ch γ wed_100
  have e := (HasFDerivAt.comp (g := G) (f := fun v => ch.cd (arithmeticAction_1 γ (ch.pt v))) v
    (hG _ m1).differentiableAt.hasFDerivAt (ch.integral_of_derivation_valuation_bounds γ g v wed_100).differentiableAt.hasFDerivAt).unique
      (((blo_104.differentiableAt.hasFDerivAt.pow m).mul (hG v wed_100).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        ((ch.op.1.eventually_mem wed_100).mono fun x hx => h_measurable_43 x hx))
  have := congrArg (· u) e
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, nsmul_eq_mul] at this
  rw [this]; ring

theorem chart_differential_transform (ch : holds_after_finite_extension.HomogeneousConePresentation D) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) {β : Fin (W.differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} (hβ : W.AnalyticParametrization D β)
    {ω : Fin (W.differential_anticommutes_with_action D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) {γ : matrix_transformation_group D.n} (g : real_matrix_condition D.L D.y₀ γ)
    {v : Fin ch.N → ℂ} (wed_100 : v ∈ ch.Ω) :
    ∃ C : Matrix (Fin (W.differential_anticommutes_with_action D)) (Fin (W.differential_anticommutes_with_action D)) ℂ,
      (∀ a, fderiv ℂ (fun v => ch.cd (arithmeticAction_1 γ (ch.pt v))) v (∑ b, C b a • ω b) = ω a) ∧
        C.det = D.automorphy_factor_pow_ne_zero_and_continuous (Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ) (ch.pt v) := by
  obtain ⟨li, hN⟩ := linear_independent_of_matrix_image ch hc ce hβ hω
  let h_loc_13179 : (Fin (W.differential_anticommutes_with_action D) → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ) := Fintype.linearCombination ℂ ω
  have inj : Function.Injective h_loc_13179 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [Fintype.linearCombination_apply] at hu
    funext a
    exact Fintype.linearIndependent_iff.1 li u hu a
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hN])).1 inj
  let e : (Fin (W.differential_anticommutes_with_action D) → ℂ) ≃ₗ[ℂ] (Fin ch.N → ℂ) := LinearEquiv.ofBijective h_loc_13179 ⟨inj, surj⟩
  have he : ∀ u, e u = ∑ b, u b • ω b := fun u => by
    show Fintype.linearCombination ℂ ω u = _
    rw [Fintype.linearCombination_apply]
  set A := fderiv ℂ (fun v => ch.cd (arithmeticAction_1 γ (ch.pt v))) v with hA
  have j := holds_after_finite_extension.AnalyticContinuation_1.exists_section_derivative_matrix ch hc ce wed_100 g
  rw [LinearMap.det_toMatrix'] at j
  have hd : LinearMap.det (A : (Fin ch.N → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ)) ≠ 0 := right_ne_zero_of_mul_eq_one j
  let prime_bound_condition_1 := LinearMap.equivOfDetNeZero _ hd
  have h_loc_4851 : ∀ z, A z = prime_bound_condition_1 z := fun z => rfl
  let SubspaceDivisorData : (Fin (W.differential_anticommutes_with_action D) → ℂ) →ₗ[ℂ] (Fin (W.differential_anticommutes_with_action D) → ℂ) :=
    (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (prime_bound_condition_1.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (e : (Fin (W.differential_anticommutes_with_action D) → ℂ) →ₗ[ℂ] _)
  refine ⟨LinearMap.toMatrix' SubspaceDivisorData, fun a => ?_, ?_⟩
  · have h0 : e (Pi.single a 1) = ω a := by
      rw [he]; simp [Pi.single_apply]
    have h1 := he (SubspaceDivisorData (Pi.single a 1))
    simp only [LinearMap.toMatrix'_apply]
    rw [← h1, h_loc_4851]
    simp [SubspaceDivisorData, h0]
  · have h_le_1259 : SubspaceDivisorData = (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (prime_bound_condition_1.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ
        (e.symm.symm : (Fin (W.differential_anticommutes_with_action D) → ℂ) →ₗ[ℂ] _) := by rw [LinearEquiv.symm_symm]
    rw [LinearMap.det_toMatrix', h_le_1259, LinearMap.det_conj, LinearEquiv.det_coe_symm]
    exact (eq_inv_of_mul_eq_one_left j).symm

theorem analytic_parametrization_subgroup_criterion (ch : holds_after_finite_extension.HomogeneousConePresentation D) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (fr : Lie.dehomogenization_coeff_spec_1) (cont_diff_at_transition : is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_criterion)
    {β : Fin (W.differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} (hβ : W.AnalyticParametrization D β) (Γ : Subgroup (matrix_transformation_group D.n)) (hΓ : Γ ≤ D.norm_kronecker_eq_mul 3) (w k : ℕ)
    (s : complex_coordinate_condition D.n ℝ → Fin (W.differential_anticommutes_with_action D + 1) → ℂ) (f : complex_coordinate_condition D.n ℝ → ℂ) (i : Fin (W.differential_anticommutes_with_action D + 1))
    (hs : ∀ j, indexed_polynomial_row.is_weight_form D Γ w (s · j)) (hf : indexed_polynomial_row.is_weight_form D Γ (w * k) f) :
    indexed_polynomial_row.is_weight_form D Γ (w * (k + W.differential_anticommutes_with_action D) + 1) (fun y => ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (s · j) y :
      Fin (W.differential_anticommutes_with_action D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f y)).det) := by
  obtain ⟨ω, hω⟩ := exists_coordinate_preimages ch hc ce hβ
  let G : Fin (W.differential_anticommutes_with_action D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then f (ch.pt u) else s (ch.pt u) r
  let X : Fin (W.differential_anticommutes_with_action D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then (k : ℂ) * G r u else G r u
  have h_ne_zero_631 : G i = fun u => f (ch.pt u) := funext fun u => if_pos rfl
  have h_mem_2016 : ∀ r, r ≠ i → G r = fun u => s (ch.pt u) r := fun r h => funext fun u => if_neg h
  have h_mem_309 : ∀ r, AnalyticOnNhd ℂ (G r) ch.Ω := fun r => by
    by_cases h : r = i
    · subst h; rw [h_ne_zero_631]; exact (holds_after_finite_extension.AnalyticMap_3.integral_of_derivation_valuation_bounds ch cont_diff_at_transition _).1 hf.1.1
    · rw [h_mem_2016 r h]; exact (holds_after_finite_extension.AnalyticMap_3.integral_of_derivation_valuation_bounds ch cont_diff_at_transition (s · r)).1 (hs r).1.1
  have h_loc_21243 : ∀ y ∈ D.X, ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (s · j) y :
      Fin (W.differential_anticommutes_with_action D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f y)).det =
      (of fun r => Fin.cons (X r (ch.cd y)) fun a => fderiv ℂ (G r) (ch.cd y) (ω a) :
        Matrix (Fin (W.differential_anticommutes_with_action D + 1)) (Fin (W.differential_anticommutes_with_action D + 1)) ℂ).det := by
    intro y hy
    have h_mem_2362 := (ch.bij.2 y hy).1
    congr 1
    ext r l
    rw [updateRow_apply]
    by_cases h : r = i
    · subst h
      rw [if_pos rfl]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, h_ne_zero_631, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, directional_derivative_eq_chart_fderiv ch hy _ (f := f) ((h_mem_309 r _ h_mem_2362).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun h_ne_zero_631 u).symm)), h_ne_zero_631]
    · rw [if_neg h]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, h_mem_2016 r h, h, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, directional_derivative_eq_chart_fderiv ch hy _ (f := (s · r)) ((h_mem_309 r _ h_mem_2362).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun (h_mem_2016 r h) u).symm)), h_mem_2016 r h]
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · obtain ⟨𝓗, h1, h2, -, -⟩ := holds_after_finite_extension.AnalyticMap_3.is_integral_quotient_of_prime_tests hc ce fr cont_diff_at_transition D ch
    have m : ∀ r, G r ∈ 𝓗 := fun r => by
      refine (h1 _).2 ?_
      by_cases h : r = i
      · subst h; rw [h_ne_zero_631]
        exact holds_after_finite_extension.AnalyticContinuation_1.mem_of_eq_on_domain hf.1 fun y hy => congrArg f (ch.bij.2 y hy).2.1
      · rw [h_mem_2016 r h]
        exact holds_after_finite_extension.AnalyticContinuation_1.mem_of_eq_on_domain (hs r).1 fun y hy => congrArg (s · r) (ch.bij.2 y hy).2.1
    let h_loc_14912 : Matrix (Fin (W.differential_anticommutes_with_action D + 1)) (Fin (W.differential_anticommutes_with_action D + 1)) 𝓗 := of fun r =>
      Fin.cons (if r = i then (k : 𝓗) * ⟨G r, m r⟩ else ⟨G r, m r⟩) fun a => ⟨fun u => fderiv ℂ (G r) u (ω a), h2 _ (m r) (ω a)⟩
    refine holds_after_finite_extension.AnalyticContinuation_1.mem_of_eq_on_domain ((h1 _).1 h_loc_14912.det.2) fun y hy => ?_
    rw [h_loc_21243 y hy]
    refine Eq.trans (congrArg det (Matrix.ext fun r l => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (ch.cd y)).comp 𝓗.val.toRingHom) h_loc_14912).symm
    refine Fin.cases ?_ (fun a => rfl) l
    by_cases h : r = i
    · simp [h_loc_14912, X, h]
    · simp [h_loc_14912, X, h]
  · have g := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (hΓ hγ)
    obtain ⟨v, wed_100, rfl⟩ : ∃ v ∈ ch.Ω, ch.pt v = y := ⟨_, (ch.bij.2 y hy).1, (ch.bij.2 y hy).2.1⟩
    have hy' := (ch.bij.1 v wed_100).1
    have m1 := holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le g hy'
    have h_loc_16021 : D.automorphy_factor_pow_ne_zero_and_continuous (Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ) (ch.pt v) ≠ 0 := left_ne_zero_of_mul_eq_one (holds_after_finite_extension.AnalyticContinuation_1.exists_section_derivative_matrix ch hc ce wed_100 g)
    obtain ⟨C, hC, h_loc_18780⟩ := chart_differential_transform ch hc ce hβ hω g wed_100
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ u ∈ ch.Ω, ch.pt (ch.cd (arithmeticAction_1 γ (ch.pt u))) = arithmeticAction_1 γ (ch.pt u) := fun u hu =>
      (ch.bij.2 _ (holds_after_finite_extension.NaturalScalarFamilyCondition.matrix_action_mem_of_maps_le g (ch.bij.1 u hu).1)).2.1
    beta_reduce
    rw [h_loc_21243 _ m1, h_loc_21243 _ hy', (ch.bij.1 v wed_100).2, ← complex_lift_eq_int_cast]
    rw [scaled_linear_forms_identity (x := fun r => X r v) (x' := fun r => X r (ch.cd (arithmeticAction_1 γ (ch.pt v))))
      (t := fun r => if r = i then D.automorphy_factor_pow_ne_zero_and_continuous (Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ) (ch.pt v) ^ (w * k) else D.automorphy_factor_pow_ne_zero_and_continuous (Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ) (ch.pt v) ^ w)
      (l := fun r => fderiv ℂ (G r) v) (l' := fun r => fderiv ℂ (G r) (ch.cd (arithmeticAction_1 γ (ch.pt v)))) (ω := ω) (C := C)
      (μ := ((w : ℂ) / D.automorphy_factor_pow_ne_zero_and_continuous (Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ) (ch.pt v)) • fderiv ℂ (fun v => D.automorphy_factor_pow_ne_zero_and_continuous (Sym_100.B.exists_congruent_lift_of_small_coordinates ℂ γ) (ch.pt v)) v)
      (A := fderiv ℂ (fun v => ch.cd (arithmeticAction_1 γ (ch.pt v))) v) ?_ ?_ hC, h_loc_18780, Fin.prod_univ_succAbove _ i]
    · simp only [if_pos, Fin.succAbove_ne, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · intro r
      by_cases h : r = i
      · subst h; simp only [X, G, if_pos, exists_ad_nilpotent_eigenvector_of_row_pairings v wed_100, hf.2 γ hγ _ hy', ← complex_lift_eq_int_cast]; ring
      · simp only [X, G, if_neg h, exists_ad_nilpotent_eigenvector_of_row_pairings v wed_100, (hs r).2 γ hγ _ hy', ← complex_lift_eq_int_cast]
    · intro r u
      by_cases h : r = i
      · subst h
        have e := deriv_automorphic_chart_transformation ch g wed_100 (h_mem_309 r) (w * k) (fun u hu => by
          rw [h_ne_zero_631]; simp only [exists_ad_nilpotent_eigenvector_of_row_pairings u hu, hf.2 γ hγ _ (ch.bij.1 u hu).1, ← complex_lift_eq_int_cast]) u
        simp only [if_pos]
        rw [e, mul_pow_pred_eq_pow_mul_div h_loc_16021, h_ne_zero_631]
        simp only [X, if_pos, h_ne_zero_631, _root_.smul_apply, smul_eq_mul, Nat.cast_mul]
        field_simp
        try ring
      · have e := deriv_automorphic_chart_transformation ch g wed_100 (h_mem_309 r) w (fun u hu => by
          rw [h_mem_2016 r h]; simp only [exists_ad_nilpotent_eigenvector_of_row_pairings u hu, (hs r).2 γ hγ _ (ch.bij.1 u hu).1, ← complex_lift_eq_int_cast]) u
        simp only [if_neg h]
        rw [e, mul_pow_pred_eq_pow_mul_div h_loc_16021]
        simp only [X, if_neg h, _root_.smul_apply, smul_eq_mul]
        field_simp
        try ring

end h_arg_12858

theorem field_condition_of_dehomogenization (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cont_diff_at_transition : is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_criterion) (fr : Lie.dehomogenization_coeff_spec_1) : valuation_extension_neighborhood_principle := by
  intro D β hβ
  obtain ⟨ch⟩ := holds_after_finite_extension.AnalyticDifferentiation_5.ex hc ce cont_diff_at_transition D
  exact ⟨fun a f g κ hf hg => chart_differential_product_rule ch hc ce cont_diff_at_transition hβ a f g κ hf hg,
    fun Γ hΓ w k s f i hs hf => analytic_parametrization_subgroup_criterion ch hc ce fr cont_diff_at_transition hβ Γ hΓ w k s f i hs hf⟩

theorem valuation_extension_principle_holds_2 : valuation_extension_neighborhood_principle := field_condition_of_dehomogenization finite_scale_index.L.lie_norm_bound finite_scale_index.L.lie_matrix_norm_bound is_admissible_matrix.holds_for_admissible_forms.Q.cont_diff_at_transition finite_scale_index.L.dehomogenization_coefficient_spec

end finite_scale_index.IntegralFieldExtensions_4
