import P.ExistsUniformAdjointResidualBound_M47487

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector.coefficientNorm_1

theorem tangent_minor_cross_identity {P V : Type} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {K : Set P}
    (hK : IsCompact K) (f : P → V → ℝ) (h : V → ℝ) (hf : Continuous fun p : P × V => f p.1 p.2) (hh : Continuous h)
    (f2 : ∀ p (r : ℝ) v, f p (r • v) = r ^ 2 * f p v) (h2 : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v)
    (pos : ∀ v ≠ 0, 0 < h v) : ∃ C, ∀ p ∈ K, ∀ v, f p v ≤ C * h v := by
  have ne : ∀ v ∈ sphere (0 : V) 1, v ≠ 0 := fun v wed_100 => ne_of_mem_sphere wed_100 one_ne_zero
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : V) 1)).bddAbove_image (f := fun p : P × V => f p.1 p.2 / h p.2)
    (hf.continuousOn.div (hh.comp continuous_snd).continuousOn fun p hp => (pos _ (ne _ hp.2)).ne')
  refine ⟨C, fun p hp v => ?_⟩
  by_cases wed_100 : v = 0
  · have e1 := f2 p 0 v
    have e2 := h2 0 v
    rw [zero_smul] at e1 e2
    rw [wed_100, e1, e2]
    simp
  · have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 wed_100
    have m : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    have e : f p (‖v‖⁻¹ • v) / h (‖v‖⁻¹ • v) ≤ C := hC ⟨(p, ‖v‖⁻¹ • v), ⟨hp, m⟩, rfl⟩
    rwa [f2, h2, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero n0)), div_le_iff₀ (pos v wed_100)] at e

variable {n : ℕ}

theorem transformation_factor_one (w : E n) : transformation_factor 1 w = ∑ j, ‖w j‖ ^ 2 := by
  simp only [transformation_factor, Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem exists_transform_norm_le {A : E n →L[ℝ] E n} (h : ∀ w, transformation_factor 1 (A w) ≤ transformation_factor 1 w) : ‖A‖ ≤ n + 1 := by
  refine A.opNorm_le_bound (by positivity) fun w => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h1 := h w
  rw [transformation_factor_one, transformation_factor_one] at h1
  have h2 : ‖A w j‖ ^ 2 ≤ ∑ j, ‖A w j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖A w j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j, ‖w j‖ ^ 2 ≤ n * ‖w‖ ^ 2 :=
    (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) 2).trans (by simp)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg ‖w‖), mul_nonneg n0 (sq_nonneg ‖w‖), sq_nonneg ‖w‖]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} {y : E n}

theorem jacobian_common_zero [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] (h : cont_diff_on_of_complex_differentiable_on) (hf : analytic_at_point f y) :
    ContDiffAt ℝ ∞ f y := by
  obtain ⟨O, hO, op, m⟩ := _root_.eventually_nhds_iff.1 hf
  exact ((h (E n) F f O op fun z hz => (hO z hz).differentiableWithinAt).contDiffAt (op.mem_nhds m)).restrict_scalars ℝ

theorem polynomial_expression_bound_map_of_monomials [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (hf : DifferentiableAt ℂ f y) (v : E n) :
    fderiv ℝ f y (I • v) = I • fderiv ℝ f y v := by
  rw [hf.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ f y).map_smul I v

theorem polynomial_expression_reindex (hf : DifferentiableAt ℂ f y) (k : Fin n) : exists_simple_lie_algebra_realization k f y = 0 := by
  have e : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [exists_simple_lie_algebra_realization, e, polynomial_expression_bound_map_of_monomials hf, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

theorem parabolic_induction_step (T : F →L[ℂ] F) (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y hf

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)

theorem deriv_adjoint_exponential_congr_1 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.deriv_adjoint_exponential f y = G.deriv_adjoint_exponential f' y := by
  simp only [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, dependent_pair_germ_bound, exists_simple_lie_algebra_realization, h.fderiv_eq]

theorem exists_additive_map_on_derivatives : ∃ Φ : (E n →L[ℝ] V) →+ V, ∀ f y, G.extend_finsupp_equiv f y = Φ (fderiv ℝ f y) := by
  refine ⟨AddMonoidHom.mk' (fun D => ∑ j, G.b j ((1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))))
    fun D D' => ?_, fun _ _ => rfl⟩
  simp only [ContinuousLinearMap.add_apply, smul_add, map_add, Finset.sum_add_distrib]
  abel

theorem adjoint_residual_bound_add (a b c : E n) : G.exists_uniform_adjoint_residual_bound (a - b + c) = G.exists_uniform_adjoint_residual_bound a - G.exists_uniform_adjoint_residual_bound b + G.exists_uniform_adjoint_residual_bound c := by
  simp only [ExteriorOperatorData.exists_uniform_adjoint_residual_bound, smul_add, smul_sub, map_add, map_sub]
  abel

theorem translated_coordinate_zero : G.translated_coordinate_estimate 0 = 0 := by simp [ExteriorOperatorData.translated_coordinate_estimate, dist_le_of_approximates_linear]

variable [FiniteDimensional ℂ V]

theorem exists_extension_matrix_data (h2 : smooth_antirepresentation_and_pullback_laws) (h4 : smoothness_condition_5) {B : E n →L[ℝ] E n} (hB : is_admissible_operator B) (pos : 0 < B.det) (v : V) :
    G.q (G.Γ B v) (G.σ (pull B 1) (G.Γ B v)) / (pull B 1).det = G.q v (G.σ 1 v) := by
  obtain ⟨-, -, -, -, polynomial_bound_of_joint_filtration, -⟩ := h2 n V G
  obtain ⟨-, -, -, -, -, -, -, l⟩ := h4 n V G 1 Matrix.PosDef.one
  obtain ⟨-, d, -, -, s⟩ := l B hB pos.ne'
  have hs : G.σ (pull B 1) (G.Γ B v) = G.Γ B (G.σ 1 v) := (congrArg (fun T : V →L[ℂ] V => T v) s).symm
  rw [d, Matrix.det_one, mul_one, hs, polynomial_bound_of_joint_filtration, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 pos.ne')]

theorem bound (h0 : smooth_map_condition) (h2 : smooth_antirepresentation_and_pullback_laws) (h4 : smoothness_condition_5) (h5 : positive_definite_operator_compatibility) : ∃ C, ∀ (g g' : transform_compatible n)
    (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → is_admissible_operator A → (∀ w, transformation_factor g' (A w) ≤ transformation_factor g w) →
      (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re := by
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, -⟩ := h2 n V G
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -⟩ := h0 n
  haveI : ProperSpace V := FiniteDimensional.proper ℂ V
  haveI : ProperSpace (E n →L[ℝ] E n) := FiniteDimensional.proper ℝ _
  obtain ⟨h, hh⟩ : ∃ h : V → ℝ, ∀ v, h v = (G.q v (G.σ 1 v)).re := ⟨_, fun _ => rfl⟩
  have hc : Continuous h := by
    rw [funext hh]
    exact continuous_re.comp (G.q.continuous.clm_apply (G.σ 1).continuous)
  have hom : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v := fun r v => by
    have hs : r • v = (r : ℂ) • v := rfl
    rw [hh, hh, hs, map_smulₛₗ G.q, conj_ofReal, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, re_ofReal_mul, re_ofReal_mul]
    ring
  obtain ⟨C, hC⟩ := tangent_minor_cross_identity (isCompact_closedBall (0 : E n →L[ℝ] E n) (n + 1)) (fun A v => h (G.Γ A v)) h
    (hc.comp ((lift_compatibility_of_intertwining.continuous.comp continuous_fst).clm_apply continuous_snd)) hc
    (fun A r v => by rw [← hom]; exact congrArg h ((G.Γ A).map_smul (r : ℂ) v)) hom
    fun v wed_100 => by rw [hh]; exact (h5 n V G 1 Matrix.PosDef.one).2.2.1 v wed_100
  refine ⟨C, fun g g' A u hg hg' _ le => ?_⟩
  obtain ⟨-, -, B, IsRationalIsomorphismWithDenominators, h_le_5680, -, e1, e2, pB, rfl⟩ := mul_106 g hg
  obtain ⟨-, -, B', h_arg_10706, h_arg_14085, -, -, h_loc_9570, h_le_8755, rfl⟩ := mul_106 g' hg'
  have ap : ∀ (X Y : E n →L[ℝ] E n) (v : V), G.Γ Y (G.Γ X v) = G.Γ (X ∘L Y) v := fun X Y v =>
    (congrArg (fun T : V →L[ℂ] V => T v) (g2 X Y)).symm
  obtain ⟨v, rfl⟩ : ∃ v, u = G.Γ B' v := ⟨G.Γ h_arg_10706 u, by rw [ap, h_loc_9570, g1]; rfl⟩
  have e : G.Γ A (G.Γ B' v) = G.Γ B (G.Γ ((B' ∘L A) ∘L IsRationalIsomorphismWithDenominators) v) := by
    rw [ap, ap, ContinuousLinearMap.comp_assoc _ IsRationalIsomorphismWithDenominators, e2, ContinuousLinearMap.comp_id]
  rw [e, exists_extension_matrix_data G h2 h4 h_le_5680 pB, exists_extension_matrix_data G h2 h4 h_arg_14085 h_le_8755, ← hh, ← hh]
  refine hC _ (mem_closedBall_zero_iff.2 (exists_transform_norm_le fun w => ?_)) v
  have l := le (IsRationalIsomorphismWithDenominators w)
  rw [((shifted_commutator_sandwich_eq_zero B h_le_5680).2.2.2.2.2 1).2.1, ((shifted_commutator_sandwich_eq_zero B' h_arg_14085).2.2.2.2.2 1).2.1,
    show B (IsRationalIsomorphismWithDenominators w) = w from congrArg (fun T : E n →L[ℝ] E n => T w) e1] at l
  exact l

theorem gamma_commutes_with_normalization (h3 : adjoint_commutator_identity) {A : E n →L[ℝ] E n} (hA : is_admissible_operator A) (v : V) : G.Γ A (G.N v) = G.N (G.Γ A v) := by
  obtain ⟨-, -, -, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, -⟩ := h3 n V G
  have e := (analytic_complexity_bound A (coordinate_relation_set n) (coordinate_relation_set n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1
  rw [valuation_bound_of_zero_free_polydisc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
  exact congrArg (fun T : V →L[ℂ] V => -I • T v) e

theorem derivative_commutator_identity (h : differential_continuity_condition_3) {f : E n → V} {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    (2 : ℂ) • G.extend_finsupp_equiv f y = G.deriv_adjoint_exponential f y - G.N (G.deriv_adjoint_exponential f y) + G.deriv_adjoint_exponential (fun z => G.N (f z)) y := by
  obtain ⟨-, -, -, -, e, -⟩ := h n V G f y hf
  have e' : G.deriv_adjoint_exponential f y = G.transform_function_at f y + G.extend_finsupp_equiv f y := rfl
  linear_combination (norm := module) e - e'

theorem smooth_adjoint_residual (h3 : adjoint_commutator_identity) {W : E n → E n} {f : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.exists_uniform_adjoint_residual_bound (W z) (f z)) y := by
  have h_loc_19698 : ∀ w, G.exists_uniform_adjoint_residual_bound w = ∑ j, w j • G.a' j := fun w => ((h3 n V G).1 0 w).2.2.2
  simp only [h_loc_19698, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (parabolic_induction_step (G.a' j) hf)

theorem split (h2 : smooth_antirepresentation_and_pullback_laws) (h3 : adjoint_commutator_identity) (c : ℂ) {A : E n →L[ℝ] E n} (hA : is_admissible_operator A) (w W W' : E n) (v : V) :
    c • G.Γ A (G.exists_uniform_adjoint_residual_bound w v) =
      ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) + G.exists_uniform_adjoint_residual_bound W (c • G.Γ A v) - c • G.Γ A (G.exists_uniform_adjoint_residual_bound W' v) := by
  have e1 : ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) = c • G.Γ A (G.exists_uniform_adjoint_residual_bound (w - A W + W') v) := by
    rw [((h3 n V G).1 0 (w - A W + W')).2.2.2, ContinuousLinearMap.sum_apply, map_sum, Finset.smul_sum]
    simp only [ContinuousLinearMap.smul_apply, map_smul, mul_smul]
  have e2 : G.Γ A (G.exists_uniform_adjoint_residual_bound (A W) v) = G.exists_uniform_adjoint_residual_bound W (G.Γ A v) :=
    congrArg (fun T : V →L[ℂ] V => T v) (((h2 n V G).2.2.2.2.2 A hA).2.2.1 W)
  rw [e1, adjoint_residual_bound_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_add, map_sub, e2, map_smul]
  module

variable (hO : cont_diff_on_of_complex_differentiable_on) (h3 : adjoint_commutator_identity) (hD : differential_continuity_condition_3) (hN : differential_continuity_condition_5) {τ : E n → E n} {y : E n} (hτ : analytic_at_point τ y)
include hO h3 hD hN hτ

theorem derivative_operator_pullback {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) :
    G.extend_finsupp_equiv (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.extend_finsupp_equiv f (τ y)) := by
  have sτ := jacobian_common_zero hO hτ
  have n1 := hN n V G f τ y sτ hf
  have power_growth_estimate_of_le_pow := hN n V G _ τ y sτ (parabolic_induction_step G.N hf)
  have ev : (fun z => G.N (G.Γ (fderiv ℝ τ z) (f (τ z)))) =ᶠ[𝓝 y] fun z => G.Γ (fderiv ℝ τ z) (G.N (f (τ z))) :=
    hτ.mono fun z hz => (gamma_commutes_with_normalization G h3 (polynomial_expression_bound_map_of_monomials hz) _).symm
  refine smul_right_injective V (two_ne_zero (α := ℂ)) ?_
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← map_smul, derivative_commutator_identity G hD n1.1, derivative_commutator_identity G hD hf, deriv_adjoint_exponential_congr_1 G ev, n1.2, power_growth_estimate_of_le_pow.2, map_add, map_sub,
    gamma_commutes_with_normalization G h3 (polynomial_expression_bound_map_of_monomials hτ.self_of_nhds)]

theorem addition_formula_derivatives {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) {ψ : E n → ℂ} (hψ : analytic_at_point ψ y) :
    ContDiffAt ℝ ∞ (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
      G.extend_finsupp_equiv (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y = ψ y • G.Γ (fderiv ℝ τ y) (G.extend_finsupp_equiv f (τ y)) := by
  have n1 := (hN n V G f τ y (jacobian_common_zero hO hτ) hf).1
  have h_loc_3817 := jacobian_common_zero hO hψ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e, -⟩ := hD n V G _ y n1
  refine ⟨h_loc_3817.smul n1, ?_⟩
  rw [e ψ h_loc_3817, derivative_operator_pullback G hO h3 hD hN hτ hf]
  simp only [polynomial_expression_reindex hψ.self_of_nhds, zero_smul, Finset.sum_const_zero, add_zero]

theorem pullback_vanishes_and_smooth (h2 : smooth_antirepresentation_and_pullback_laws) {W w W' : E n → E n} {φ : E n → ℂ} {u : E n → V} (hφ : analytic_at_point φ y)
    (hu : ContDiffAt ℝ ∞ u (τ y)) (h0 : G.extend_finsupp_equiv u (τ y) = 0) :
    G.extend_finsupp_equiv (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → analytic_at_point (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.exists_uniform_adjoint_residual_bound (w z) (u (τ z)))) y ∧
        G.extend_finsupp_equiv (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.exists_uniform_adjoint_residual_bound (w z) (u (τ z)))) y =
          G.translated_coordinate_estimate (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.translated_coordinate_estimate (fderiv ℝ W' (τ y)) (u (τ y)))) := by
  have com_109 := addition_formula_derivatives G hO h3 hD hN hτ hu hφ
  have z0 : G.extend_finsupp_equiv (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 := by rw [com_109.2, h0, map_zero, smul_zero]
  refine ⟨z0, fun hW hW' hH => ?_⟩
  have hj : ∀ j, analytic_at_point (fun z => φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) y := fun j =>
    (Eventually.and hφ hH).mono fun z hz => hz.1.mul (differentiableAt_pi.1 hz.2 j)
  have bu : ∀ X : E n → E n, ContDiffAt ℝ ∞ X (τ y) →
      G.extend_finsupp_equiv (fun z => G.exists_uniform_adjoint_residual_bound (X z) (u z)) (τ y) = G.translated_coordinate_estimate (fderiv ℝ X (τ y)) (u (τ y)) := fun X hX => by
    have e := ((hD n V G u (τ y) hu).2.2.2.2.2.2.2.2.2.2.2 X hX).1
    rwa [h0, map_zero, add_zero] at e
  have eval_tensor_polynomial : ∀ j, G.extend_finsupp_equiv (fun x => G.a' j (u x)) (τ y) = 0 := fun j => by
    have e := bu (fun _ => Pi.single j 1) contDiffAt_const
    rw [(hasFDerivAt_const _ _).fderiv, translated_coordinate_zero] at e
    exact e
  have T1 := fun j => addition_formula_derivatives G hO h3 hD hN hτ (parabolic_induction_step (G.a' j) hu) (hj j)
  have h_loc_20181 := smooth_adjoint_residual G h3 hW com_109.1
  have adjoint_translation_formula := ((hD n V G _ y com_109.1).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rw [z0, map_zero, add_zero] at adjoint_translation_formula
  have AdjointGeneratingTriple := addition_formula_derivatives G hO h3 hD hN hτ (smooth_adjoint_residual G h3 hW' hu) hφ
  rw [bu W' hW'] at AdjointGeneratingTriple
  have ev : (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.exists_uniform_adjoint_residual_bound (w z) (u (τ z)))) =ᶠ[𝓝 y] fun z =>
      ∑ j, (φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) • G.Γ (fderiv ℝ τ z) (G.a' j (u (τ z))) +
        G.exists_uniform_adjoint_residual_bound (W z) (φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) - φ z • G.Γ (fderiv ℝ τ z) (G.exists_uniform_adjoint_residual_bound (W' (τ z)) (u (τ z))) :=
    hτ.mono fun z hz => split G h2 h3 _ (polynomial_expression_bound_map_of_monomials hz) _ _ _ _
  refine ⟨(((ContDiffAt.sum fun j _ => (T1 j).1).add h_loc_20181).sub AdjointGeneratingTriple.1).congr_of_eventuallyEq ev, ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_additive_map_on_derivatives G
  have D := (((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((T1 j).1.differentiableAt (by simp)).hasFDerivAt).fun_add
    (h_loc_20181.differentiableAt (by simp)).hasFDerivAt).fun_sub (AdjointGeneratingTriple.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hΦ, ev.fderiv_eq, D, map_sub, map_add, map_sum, ← hΦ, ← hΦ, adjoint_translation_formula, AdjointGeneratingTriple.2,
    Finset.sum_eq_zero fun j _ => by rw [← hΦ, (T1 j).2, eval_tensor_polynomial, map_zero, smul_zero], zero_add]

end ProjectiveVarieties_1.centralizes_rational_vector.coefficientNorm_1
