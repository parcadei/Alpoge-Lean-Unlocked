import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.AnalyticOnConjugate_M72681
import P.NormSubOrthogonalProjectionSqLe_M00215
import P.WeightedEstimateOfDifferentiability_M17886

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace w_arith.Hyperbolic_1

variable {n : ℕ}


private lemma directional_derivative_zero (y v : Space_1 n) : directional_derivative (fun _ : Space_1 n => (0 : ℂ)) y v = 0 := by
  simp [directional_derivative]

private lemma directional_derivative_add_3 {θ θ' : Space_1 n → ℂ} {y : Space_1 n} (h : DifferentiableAt ℝ θ y)
    (h' : DifferentiableAt ℝ θ' y) (v : Space_1 n) :
    directional_derivative (fun z => θ z + θ' z) y v = directional_derivative θ y v + directional_derivative θ' y v := by
  have := fderiv_add h h'
  simp only [directional_derivative, show (fun z => θ z + θ' z) = θ + θ' from rfl, this, ContinuousLinearMap.add_apply]
  ring

private lemma directional_derivative_const_mul (c : ℂ) {θ : Space_1 n → ℂ} {y : Space_1 n} (h : DifferentiableAt ℝ θ y)
    (v : Space_1 n) : directional_derivative (fun z => c * θ z) y v = c * directional_derivative θ y v := by
  simp only [directional_derivative, show (fun z => c * θ z) = c • θ from rfl, fderiv_const_smul h c, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma continuous_directional_derivative_1 {θ : Space_1 n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : Space_1 n) :
    Continuous fun y => directional_derivative θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  exact ((h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))).div_const 2

private lemma directional_derivative_eq_zero_off_support {θ : Space_1 n → ℂ} {y : Space_1 n} (hy : y ∉ tsupport θ) (v : Space_1 n) :
    directional_derivative θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := by
    have h := mt (fun h => tsupport_fderiv_subset (𝕜 := ℝ) h) hy
    exact image_eq_zero_of_notMem_tsupport h
  simp [directional_derivative, this]

private lemma mem_lp_mul_compact_support {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {u w : Space_1 n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ Ω) :
    MemLp (fun y => u y * w y) 2 (volume.restrict Ω) := by
  have hc : Continuous fun y => u y * w y := by
    refine continuous_of_tsupport fun y hy => ?_
    have h_mem_1621 : y ∈ Ω := hws (tsupport_mul_subset_right hy)
    exact ((hu y h_mem_1621).continuousAt (h_mem_2487.mem_nhds h_mem_1621)).mul hw.continuousAt
  exact (hc.memLp_of_hasCompactSupport hwc.mul_left).restrict _

private def function_pair_value (φ ψ : Space_1 n → ℝ) (y : Space_1 n) : ℝ := Real.exp ((φ y - 2 * ψ y) / 2)

private lemma exponential_factor_pos (φ ψ : Space_1 n → ℝ) (y : Space_1 n) : 0 < function_pair_value φ ψ y := Real.exp_pos _

private lemma continuous_on_exponential_weight {Ω : Set (Space_1 n)} {φ ψ : Space_1 n → ℝ} (hφ : ContinuousOn φ Ω)
    (hψ : ContinuousOn ψ Ω) : ContinuousOn (function_pair_value φ ψ) Ω :=
  ((hφ.sub (continuousOn_const.mul hψ)).div_const 2).rexp

private def theta_pairing_integrand (φ ψ : Space_1 n → ℝ) (θ : Fin n → Space_1 n → ℂ) (y : Space_1 n) : ℂ :=
  (function_pair_value φ ψ y : ℂ) * conj (∑ j, directional_derivative (θ j) y (drop_nonpos_of_zero_direction j))

private lemma sum_directional_eq_zero_off_support {θ : Fin n → Space_1 n → ℂ} {y : Space_1 n} (hy : y ∉ ⋃ j, tsupport (θ j)) :
    ∑ j, directional_derivative (θ j) y (drop_nonpos_of_zero_direction j) = 0 :=
  Finset.sum_eq_zero fun j _ => directional_derivative_eq_zero_off_support (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _

private lemma mem_lp_weighted_operator {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {φ ψ : Space_1 n → ℝ}
    (hφ : ContinuousOn φ Ω) (hψ : ContinuousOn ψ Ω) {θ : Fin n → Space_1 n → ℂ} (hθ : ∀ j, analytic_on_domain_1 Ω (θ j)) :
    MemLp (theta_pairing_integrand φ ψ θ) 2 (volume.restrict Ω) := by
  have hK : IsCompact (⋃ j, tsupport (θ j)) := isCompact_iUnion fun j => (hθ j).2.1
  have hKc : IsClosed (⋃ j, tsupport (θ j)) := isClosed_iUnion_of_finite fun j => isClosed_tsupport _
  have h_subset_14 : (⋃ j, tsupport (θ j)) ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  have hw : Continuous fun y => conj (∑ j, directional_derivative (θ j) y (drop_nonpos_of_zero_direction j)) :=
    continuous_conj.comp (continuous_finsetSum _ fun j _ => continuous_directional_derivative_1 (hθ j).1 _)
  have hsupp : tsupport (fun y => conj (∑ j, directional_derivative (θ j) y (drop_nonpos_of_zero_direction j))) ⊆ ⋃ j, tsupport (θ j) :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (by simp [sum_directional_eq_zero_off_support h])) hKc
  exact mem_lp_mul_compact_support h_mem_2487 (continuous_ofReal.comp_continuousOn
    (continuous_on_exponential_weight hφ hψ)) hw (hK.of_isClosed_subset (isClosed_tsupport _) hsupp)
    (hsupp.trans h_subset_14)

private lemma analytic_on_zero {Ω : Set (Space_1 n)} : analytic_on_domain_1 Ω (0 : Space_1 n → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private lemma analytic_on_domain_add {Ω : Set (Space_1 n)} {θ θ' : Space_1 n → ℂ} (h : analytic_on_domain_1 Ω θ) (h' : analytic_on_domain_1 Ω θ') :
    analytic_on_domain_1 Ω fun z => θ z + θ' z :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, (tsupport_add θ θ').trans (union_subset h.2.2 h'.2.2)⟩

private lemma analytic_on_domain_const_mul {Ω : Set (Space_1 n)} (c : ℂ) {θ : Space_1 n → ℂ} (h : analytic_on_domain_1 Ω θ) :
    analytic_on_domain_1 Ω fun z => c * θ z :=
  ⟨contDiff_const.mul h.1, h.2.1.mul_left, (tsupport_mul_subset_right).trans h.2.2⟩

private lemma weighted_operator_add (φ ψ : Space_1 n → ℝ) {θ θ' : Fin n → Space_1 n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (h' : ∀ j, ContDiff ℝ ∞ (θ' j)) (y : Space_1 n) :
    theta_pairing_integrand φ ψ (fun j z => θ j z + θ' j z) y = theta_pairing_integrand φ ψ θ y + theta_pairing_integrand φ ψ θ' y := by
  simp only [theta_pairing_integrand, directional_derivative_add_3 ((h _).differentiable (by simp) y) ((h' _).differentiable (by simp) y),
    Finset.sum_add_distrib, map_add, mul_add]

private lemma weighted_operator_conj_mul (φ ψ : Space_1 n → ℝ) (c : ℂ) {θ : Fin n → Space_1 n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (y : Space_1 n) :
    theta_pairing_integrand φ ψ (fun j z => conj c * θ j z) y = c * theta_pairing_integrand φ ψ θ y := by
  simp only [theta_pairing_integrand, directional_derivative_const_mul _ ((h _).differentiable (by simp) y), ← Finset.mul_sum, map_mul,
    conj_conj]
  ring

private lemma continuous_mul_of_tsupport_subset_1 {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {u w : Space_1 n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hws : tsupport w ⊆ Ω) : Continuous fun y => u y * w y := by
  refine continuous_of_tsupport fun y hy => ?_
  have h_mem_1621 : y ∈ Ω := hws (tsupport_mul_subset_right hy)
  exact ((hu y h_mem_1621).continuousAt (h_mem_2487.mem_nhds h_mem_1621)).mul hw.continuousAt

private lemma integral_norm_sq_eq_lp_norm_sq {Ω : Set (Space_1 n)} (X : Lp ℂ 2 (volume.restrict Ω)) :
    ∫ a in Ω, ‖X a‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner X X)]
  exact integral_congr_ae (ae_of_all _ fun a => (inner_self_eq_norm_sq (𝕜 := ℂ) (X a)).symm)

private lemma tsupport_directional_derivative_subset {θ : Space_1 n → ℂ} (v : Space_1 n) :
    tsupport (fun y => directional_derivative θ y v) ⊆ tsupport θ :=
  closure_minimal (fun y hy => by
    by_contra h
    exact hy (directional_derivative_eq_zero_off_support h v)) (isClosed_tsupport _)

private lemma integrable_mul_directional_derivative {Ω : Set (Space_1 n)} (h_mem_2487 : IsOpen Ω) {u θ : Space_1 n → ℂ}
    (hu : ContinuousOn u Ω) (hθ : analytic_on_domain_1 Ω θ) (v : Space_1 n) : Integrable fun y => u y * directional_derivative θ y v :=
  (continuous_mul_of_tsupport_subset_1 h_mem_2487 hu (continuous_directional_derivative_1 hθ.1 v) ((tsupport_directional_derivative_subset v).trans hθ.2.2)
    ).integrable_of_hasCompactSupport
    (show HasCompactSupport (fun y => directional_derivative θ y v) from
      hθ.2.1.of_isClosed_subset (isClosed_tsupport _) (tsupport_directional_derivative_subset v)).mul_left

theorem differential_continuity_condition_4 : global_hypothesis := by
  intro _ hW h_arg_4484 n Ω g F φ₀ φ ψ h_mem_2487 hD hφ hψ h_loc_1296 hη hg hf
  obtain ⟨η, b, h_lt_556, h_arg_5993, h_loc_6048⟩ := hη
  by_cases hM : paired_integrals_eq_diagonal Ω F (φ - 2 • ψ) = ⊤
  · exact ⟨fun _ => 0, differentiableOn_const _, by rw [hM]; simp⟩
  have hM' : paired_integrals_eq_diagonal Ω F (φ - 2 • ψ) < ⊤ := lt_top_iff_ne_top.2 hM
  have h_measurable_35 : MeasurableSet Ω := h_mem_2487.measurableSet
  have hφc : ContinuousOn φ Ω := hφ.continuousOn
  have h_loc_9247 : ContinuousOn ψ Ω := hψ.continuousOn
  have mem_bot_of_is_algebraic : ContinuousOn g Ω := hD.1.continuousOn
  have hwc : ContinuousOn (function_pair_value φ ψ) Ω := continuous_on_exponential_weight hφc h_loc_9247
  have h_loc_17619 : ∀ y, ((function_pair_value φ ψ y)⁻¹) ^ 2 = Real.exp (-(φ - 2 • ψ) y) := fun y => by
    simp only [function_pair_value, Pi.sub_apply, Pi.smul_apply, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have h_cont_120 : ContinuousOn (fun y => (function_pair_value φ ψ y : ℂ)⁻¹) Ω :=
    (continuous_ofReal.comp_continuousOn hwc).inv₀ fun y _ => Complex.ofReal_ne_zero.2 (exponential_factor_pos φ ψ y).ne'
  have h_loc_12462 : ∀ y, ‖(function_pair_value φ ψ y : ℂ)⁻¹‖ = (function_pair_value φ ψ y)⁻¹ := fun y => by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exponential_factor_pos φ ψ y)]
  have h_measurable_43 : MemLp (fun y => g y * (function_pair_value φ ψ y : ℂ)⁻¹) 2 (volume.restrict Ω) := by
    have hcont : ContinuousOn (fun y => g y * (function_pair_value φ ψ y : ℂ)⁻¹) Ω := mem_bot_of_is_algebraic.mul h_cont_120
    have hmeas : AEStronglyMeasurable (fun y => g y * (function_pair_value φ ψ y : ℂ)⁻¹) (volume.restrict Ω) :=
      hcont.aestronglyMeasurable h_measurable_35
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ⟨hmeas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
    have : ∫⁻ y in Ω, ENNReal.ofReal (‖g y * (function_pair_value φ ψ y : ℂ)⁻¹‖ ^ 2) =
        paired_integrals_eq_diagonal Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) := by
      unfold paired_integrals_eq_diagonal
      refine lintegral_congr fun y => ?_
      rw [norm_mul, mul_pow, h_loc_12462, h_loc_17619]
    rw [this]; exact hg
  set μ := volume.restrict Ω with hμ
  set G : Lp ℂ 2 μ := h_measurable_43.toLp _ with hG
  have h_loc_17015 : ∀ θ : Fin n → Space_1 n → ℂ, (∀ j, analytic_on_domain_1 Ω (θ j)) → MemLp (theta_pairing_integrand φ ψ θ) 2 μ :=
    fun θ hθ => mem_lp_weighted_operator h_mem_2487 hφc h_loc_9247 hθ
  let V : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {x | ∃ θ : Fin n → Space_1 n → ℂ, ∃ hθ : ∀ j, analytic_on_domain_1 Ω (θ j), x = (h_loc_17015 θ hθ).toLp _}
      add_mem' := by
        rintro x x' ⟨θ, hθ, rfl⟩ ⟨θ', h_loc_10794, rfl⟩
        refine ⟨fun j z => θ j z + θ' j z, fun j => analytic_on_domain_add (hθ j) (h_loc_10794 j), ?_⟩
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y =>
          (weighted_operator_add φ ψ (fun j => (hθ j).1) (fun j => (h_loc_10794 j).1) y).symm)
      zero_mem' := by
        refine ⟨fun _ => 0, fun _ => analytic_on_zero, ?_⟩
        rw [← MemLp.toLp_zero]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => by
          simp [theta_pairing_integrand, show (0 : Space_1 n → ℂ) = fun _ => 0 from rfl, directional_derivative_zero])
        exact MemLp.zero
      smul_mem' := by
        rintro c x ⟨θ, hθ, rfl⟩
        refine ⟨fun j z => conj c * θ j z, fun j => analytic_on_domain_const_mul _ (hθ j), ?_⟩
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => (weighted_operator_conj_mul φ ψ c (fun j => (hθ j).1) y).symm) }
  have hgd : ContDiffOn ℝ 1 g Ω := hD.1.of_le (by simp)
  have hlo_102 : ∀ x ∈ V, ‖⟪x, G⟫_ℂ‖ ^ 2 ≤ 2 * (paired_integrals_eq_diagonal Ω F (φ - 2 • ψ)).toReal * ‖x‖ ^ 2 := by
    rintro x ⟨θ, hθ, rfl⟩
    have hinner : ⟪(h_loc_17015 θ hθ).toLp _, G⟫_ℂ = -∑ j, ∫ y, directional_derivative g y (drop_nonpos_of_zero_direction j) * θ j y := by
      rw [MeasureTheory.L2.inner_def]
      calc ∫ y, ⟪((h_loc_17015 θ hθ).toLp _ : Lp ℂ 2 μ) y, G y⟫_ℂ ∂μ
          = ∫ y in Ω, ∑ j, g y * directional_derivative (θ j) y (drop_nonpos_of_zero_direction j) := by
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (h_loc_17015 θ hθ), MemLp.coeFn_toLp h_measurable_43] with y h1 h2
            rw [h1, h2, RCLike.inner_apply', theta_pairing_integrand, map_mul, conj_conj, Complex.conj_ofReal]
            have hc : (function_pair_value φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (exponential_factor_pos φ ψ y).ne'
            rw [show ∀ a b c : ℂ, c * a * (b * c⁻¹) = b * a * c * c⁻¹ from fun a b c => by ring,
              mul_inv_cancel_right₀ hc, Finset.mul_sum]
        _ = ∑ j, ∫ y in Ω, g y * directional_derivative (θ j) y (drop_nonpos_of_zero_direction j) :=
            integral_finsetSum _ fun j _ => (integrable_mul_directional_derivative h_mem_2487 mem_bot_of_is_algebraic (hθ j) _).restrict
        _ = ∑ j, ∫ y, g y * directional_derivative (θ j) y (drop_nonpos_of_zero_direction j) := Finset.sum_congr rfl fun j _ =>
            setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              rw [directional_derivative_eq_zero_off_support (fun h => hy ((hθ j).2.2 h)), mul_zero]
        _ = -∑ j, ∫ y, directional_derivative g y (drop_nonpos_of_zero_direction j) * θ j y := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ =>
              DerivativeEstimates.integral_directional_derivative_parts h_mem_2487 hgd (hθ j) _
    have hnorm : ‖((h_loc_17015 θ hθ).toLp _ : Lp ℂ 2 μ)‖ ^ 2 =
        ∫ y in Ω, ‖∑ j, directional_derivative (θ j) y (drop_nonpos_of_zero_direction j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
      rw [← integral_norm_sq_eq_lp_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (h_loc_17015 θ hθ)] with y h1
      rw [h1, theta_pairing_integrand, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exponential_factor_pos φ ψ y),
        Complex.norm_conj, mul_pow, function_pair_value, ← Real.exp_nat_mul, mul_comm]
      congr 2; push_cast; ring
    rw [hinner, norm_neg, hnorm]
    exact CompactContinuity.weighted_estimate_of_differentiability hW h_mem_2487 hD hφ hψ h_loc_1296 η b h_lt_556 h_arg_5993 h_loc_6048 hf hM' θ hθ
  set hL := Vᗮ.starProjection G with h_loc_425
  have h_mem_883 : hL ∈ Vᗮ := Vᗮ.starProjection_apply_mem G
  have hbound : ‖G - hL‖ ^ 2 ≤ 2 * (paired_integrals_eq_diagonal Ω F (φ - 2 • ψ)).toReal :=
    OrthogonalDecomposition.norm_sub_orthogonal_projection_sq_le V G _ (by positivity) hlo_102
  have h_loc_12464 : ∀ θ, analytic_on_domain_1 Ω θ → ∀ j, ∫ y in Ω, (function_pair_value φ ψ y : ℂ) * hL y * directional_derivative θ y (drop_nonpos_of_zero_direction j) = 0 := by
    intro θ hθ j
    have hθs : ∀ i, analytic_on_domain_1 Ω (if i = j then θ else 0) := fun i => by
      split_ifs
      · exact hθ
      · exact analytic_on_zero
    have hsum : ∀ y, ∑ i, directional_derivative (if i = j then θ else 0) y (drop_nonpos_of_zero_direction i) = directional_derivative θ y (drop_nonpos_of_zero_direction j) := fun y => by
      rw [Finset.sum_eq_single j (fun i _ hij => by
        rw [ite_eq_right_iff.2 (fun h => absurd h hij), show (0 : Space_1 n → ℂ) = fun _ => 0 from rfl, directional_derivative_zero]) (by simp)]
      simp
    have h0 := (Submodule.mem_orthogonal V hL).1 h_mem_883 _ ⟨_, hθs, rfl⟩
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (h_loc_17015 _ hθs)] with y h1
    rw [h1, RCLike.inner_apply', theta_pairing_integrand, hsum, map_mul, conj_conj, Complex.conj_ofReal]
    ring
  have hloc : LocallyIntegrableOn (fun y => (function_pair_value φ ψ y : ℂ) * hL y) Ω :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp hL).locallyIntegrable
      (by norm_num))).continuousOn_mul (continuous_ofReal.comp_continuousOn hwc) h_mem_2487.isLocallyClosed
  obtain ⟨h, hdiff, hae⟩ := h_arg_4484 n Ω _ h_mem_2487 hloc h_loc_12464
  refine ⟨h, hdiff, ?_⟩
  have hfin : paired_integrals_eq_diagonal Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal (‖G - hL‖ ^ 2) := by
    rw [← integral_norm_sq_eq_lp_norm_sq, ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _))
      (ae_of_all _ fun _ => by positivity)]
    unfold paired_integrals_eq_diagonal
    refine lintegral_congr_ae ?_
    filter_upwards [hae, Lp.coeFn_sub G hL, MemLp.coeFn_toLp h_measurable_43] with y h1 h2 h3
    have hc : (function_pair_value φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (exponential_factor_pos φ ψ y).ne'
    have h_loc_23892 : hL y = h y * (function_pair_value φ ψ y : ℂ)⁻¹ := by
      rw [← h1]; field_simp
    have h_loc_24669 : G y = g y * (function_pair_value φ ψ y : ℂ)⁻¹ := h3
    rw [h2]
    simp only [Pi.sub_apply]
    rw [h_loc_24669, h_loc_23892, ← sub_mul, norm_mul, mul_pow, h_loc_12462, h_loc_17619]
    rfl
  rw [hfin]
  calc ENNReal.ofReal (‖G - hL‖ ^ 2) ≤ ENNReal.ofReal (2 * (paired_integrals_eq_diagonal Ω F (φ - 2 • ψ)).toReal) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = 2 * paired_integrals_eq_diagonal Ω F (φ - 2 • ψ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hM]; simp

end w_arith.Hyperbolic_1
