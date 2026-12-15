import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace auxiliary_existence_condition_holds

open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate mem_weight_subgroup_of_block_diagonal exists_real_invertible_intertwiner directional_derivative drop_nonpos_of_zero_direction)
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate ContDiff

theorem directional_derivative_eq_zero_1 {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (v : ℂ) :
    directional_derivative f z v = 0 := by
  unfold Hyperbolic_1.directional_derivative
  rw [hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

theorem directional_derivative_const_2 {m : ℕ} (c : ℂ) (y v : Space_1 m) : directional_derivative (fun _ => c) y v = 0 := by
  simp [Hyperbolic_1.directional_derivative]

theorem directional_derivative_zero_outside_ball {h : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ z : ℂ, ε / 2 ≤ ‖z‖ → 1 + z * h z = 0) {z : ℂ} (hz' : ε / 2 < ‖z‖) :
    directional_derivative h z 1 = 0 := by
  have h_loc_8439 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz'
    linarith
  have exi_115 : h =ᶠ[𝓝 z] fun w => -w⁻¹ := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hz'] with w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw
      linarith
    have := hz w hw.le
    field_simp
    linear_combination this
  have hd : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z := (differentiableAt_inv h_loc_8439).neg
  have := directional_derivative_eq_zero_1 hd 1
  unfold Hyperbolic_1.directional_derivative at this ⊢
  rwa [exi_115.fderiv_eq]

theorem directional_derivative_zero_1 (hF : DirectionalDerivativeIdentities) {m : ℕ} {f : Space_1 m → ℂ} {y : Space_1 m}
    (hf : DifferentiableAt ℂ f y) (j : Fin m) : directional_derivative f y (drop_nonpos_of_zero_direction j) = 0 := by
  have := (hF.integral_of_derivation_valuation_bounds m f y (hf.restrictScalars ℝ)).1 hf
  exact congrFun this j

theorem continuous_linear_map_eq_sum_coordinates {m : ℕ} (F : Space_1 m →L[ℂ] ℂ) (w : Space_1 m) :
    F w = ∑ j, w j * F (drop_nonpos_of_zero_direction j) := by
  conv_lhs => rw [show w = ∑ j, w j • drop_nonpos_of_zero_direction j by
    ext i
    simp [Hyperbolic_1.drop_nonpos_of_zero_direction, Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]

theorem prime_specialization_of_uniformizer : auxiliary_existence_condition_1 := by
  intro K h_arg_7821 h_loc_2340 hLog
  obtain ⟨c0, hc0⟩ := h_loc_2340
  refine ⟨4 * c0 ^ 2, ?_⟩
  intro n Y _ _ C a g ε hC hε hg
  obtain ⟨h, hh, h_loc_20866⟩ := hc0 ε hε
  have hF : DirectionalDerivativeIdentities := K.first
  have h_loc_10252 : ∀ z, AnalyticAt ℂ (exists_monic_annihilator_of_commute a) z := fun z => ((h_arg_7821 n a).1 z).1
  have h_le_8600 : ∀ z, DifferentiableAt ℂ (exists_monic_annihilator_of_commute a) z := fun z => (h_loc_10252 z).differentiableAt
  have h_loc_16046 : ∀ z, DifferentiableAt ℝ (exists_monic_annihilator_of_commute a) z := fun z => (h_le_8600 z).restrictScalars ℝ
  have hlc : Continuous (exists_monic_annihilator_of_commute a) := continuous_iff_continuousAt.2 fun z => (h_le_8600 z).continuousAt
  have h_loc_11375 : ∀ z, ContDiffAt ℝ ∞ (exists_monic_annihilator_of_commute a) z := fun z => ((h_loc_10252 z).contDiffAt).restrict_scalars ℝ
  have h_diff_29 : ∀ z, DifferentiableAt ℝ h z := fun z => hh.differentiable (by simp) z
  have h_loc_23420 : ∀ z, ContDiffAt ℝ ∞ (fun z => h (exists_monic_annihilator_of_commute a z)) z := fun z => hh.contDiffAt.comp z (h_loc_11375 z)
  have h_loc_9541 : ∀ z, DifferentiableAt ℝ (fun z => h (exists_monic_annihilator_of_commute a z)) z := fun z => (h_diff_29 _).comp z (h_loc_16046 z)
  have has_matrix_derivative_at_ratio : ∀ z : ℂ, ε / 2 < ‖z‖ → directional_derivative h z 1 = 0 :=
    fun z hz => directional_derivative_zero_outside_ball hε (fun w hw => (h_loc_20866 w).2.2 hw) hz
  have hchain : ∀ y (j : Fin (n + 1)), directional_derivative (fun z => h (exists_monic_annihilator_of_commute a z)) y (drop_nonpos_of_zero_direction j) =
      directional_derivative h (exists_monic_annihilator_of_commute a y) 1 * conj (fderiv ℂ (exists_monic_annihilator_of_commute a) y (drop_nonpos_of_zero_direction j)) :=
    fun y j => hF.chain (n + 1) h (exists_monic_annihilator_of_commute a) y (drop_nonpos_of_zero_direction j) (h_diff_29 _) (h_le_8600 y)
  have h_mem_2016 := K.germ (n + 1) Y C hC
  have hSo : IsOpen (C.base ∩ {z | ‖exists_monic_annihilator_of_commute a z‖ < ε}) :=
    hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have h_le_6322 := K.germ (n + 1) Y _ (h_mem_2016.restrict _ hSo inter_subset_left)
  have hgA : ∀ x ∈ C.prime_quotient_substitution_relations, ‖exists_monic_annihilator_of_commute a (C.p x)‖ < ε →
      AnalyticAt ℂ (fun z => g (C.sec x z)) (C.p x) :=
    fun x hx hlt => (h_le_6322.integral_of_derivation_valuation_bounds g hg).2.1 x (show C.p x ∈ C.base ∩ {z | ‖exists_monic_annihilator_of_commute a z‖ < ε} from ⟨hx, hlt⟩)
  have h_loc_11894 : ∀ y, ε ≤ ‖exists_monic_annihilator_of_commute a y‖ → ∀ᶠ ξ in 𝓝 y, ε / 2 < ‖exists_monic_annihilator_of_commute a ξ‖ := fun y hy =>
    continuousAt_const.eventually_lt (continuous_norm.comp hlc).continuousAt (by linarith)
  refine ⟨fun x => (1 + exists_monic_annihilator_of_commute a (C.p x) * h (exists_monic_annihilator_of_commute a (C.p x))) * g x,
    fun x j => g x * directional_derivative h (exists_monic_annihilator_of_commute a (C.p x)) 1 * conj (fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p x) (drop_nonpos_of_zero_direction j)),
    ?_, ?_, ?_⟩
  · intro x hx
    have hsn := h_mem_2016.eventually_section_compatible x hx
    by_cases hlt : ‖exists_monic_annihilator_of_commute a (C.p x)‖ < ε
    · refine ⟨fun z => g (C.sec x z) * h (exists_monic_annihilator_of_commute a z), ?_⟩
      filter_upwards [(hgA x hx hlt).eventually_analyticAt, hsn] with ξ h_mem_2277 hξ
      refine ⟨(h_mem_2277.contDiffAt.restrict_scalars ℝ).mul (h_loc_23420 ξ), ?_⟩
      funext j
      have hA : DifferentiableAt ℝ (fun z => g (C.sec x z)) ξ :=
        h_mem_2277.differentiableAt.restrictScalars ℝ
      show directional_derivative _ ξ (drop_nonpos_of_zero_direction j) = g (C.sec x ξ) * directional_derivative h (exists_monic_annihilator_of_commute a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p (C.sec x ξ)) (drop_nonpos_of_zero_direction j))
      rw [(hF.ring (n + 1) (fun z => g (C.sec x z)) (fun z => h (exists_monic_annihilator_of_commute a z)) ξ (drop_nonpos_of_zero_direction j) hA
        (h_loc_9541 ξ)).2.2.2.2.2, hchain, directional_derivative_zero_1 hF h_mem_2277.differentiableAt, hξ.2.1]
      ring
    · refine ⟨fun _ => 0, ?_⟩
      filter_upwards [h_loc_11894 _ (not_lt.1 hlt), hsn] with ξ hξ h_loc_24765
      refine ⟨contDiffAt_const, ?_⟩
      funext j
      show directional_derivative _ ξ (drop_nonpos_of_zero_direction j) = g (C.sec x ξ) * directional_derivative h (exists_monic_annihilator_of_commute a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p (C.sec x ξ)) (drop_nonpos_of_zero_direction j))
      rw [directional_derivative_const_2, h_loc_24765.2.1, has_matrix_derivative_at_ratio _ hξ]
      simp
  · intro u hu x hx
    have hsn := h_mem_2016.eventually_section_compatible x hx
    have homogeneous_component_eq_self_1 : C.sec x (C.p x) = x := h_mem_2016.sec_proj_eq_self x hx
    have h_le_8462 : DifferentiableAt ℝ (fun z => u (C.sec x z)) (C.p x) :=
      (hu.1 x hx).differentiableAt (by simp)
    have h_loc_11927 : ∀ j, directional_derivative (fun z => u (C.sec x z)) (C.p x) (drop_nonpos_of_zero_direction j) =
        g x * directional_derivative h (exists_monic_annihilator_of_commute a (C.p x)) 1 * conj (fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p x) (drop_nonpos_of_zero_direction j)) :=
      fun j => congrFun (hu.2 x hx) j
    have hlu : ∀ j, directional_derivative (fun z => exists_monic_annihilator_of_commute a z * u (C.sec x z)) (C.p x) (drop_nonpos_of_zero_direction j) =
        exists_monic_annihilator_of_commute a (C.p x) * (g x * directional_derivative h (exists_monic_annihilator_of_commute a (C.p x)) 1 *
          conj (fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p x) (drop_nonpos_of_zero_direction j))) := by
      intro j
      rw [(hF.ring (n + 1) (exists_monic_annihilator_of_commute a) (fun z => u (C.sec x z)) (C.p x) (drop_nonpos_of_zero_direction j) (h_loc_16046 _)
        h_le_8462).2.2.2.2.2, h_loc_11927, directional_derivative_zero_1 hF (h_le_8600 _)]
      ring
    show DifferentiableAt ℂ (fun z => (1 + exists_monic_annihilator_of_commute a (C.p (C.sec x z)) * h (exists_monic_annihilator_of_commute a (C.p (C.sec x z)))) *
      g (C.sec x z) - exists_monic_annihilator_of_commute a (C.p (C.sec x z)) * u (C.sec x z)) (C.p x)
    by_cases hlt : ‖exists_monic_annihilator_of_commute a (C.p x)‖ < ε
    · have hA := hgA x hx hlt
      have h_le_1577 : DifferentiableAt ℝ (fun z => g (C.sec x z)) (C.p x) :=
        hA.differentiableAt.restrictScalars ℝ
      have h1 : DifferentiableAt ℝ (fun z => 1 + exists_monic_annihilator_of_commute a z * h (exists_monic_annihilator_of_commute a z)) (C.p x) :=
        ((h_loc_16046 _).mul (h_loc_9541 _)).const_add 1
      have hk : DifferentiableAt ℝ (fun z => (1 + exists_monic_annihilator_of_commute a z * h (exists_monic_annihilator_of_commute a z)) * g (C.sec x z) -
          exists_monic_annihilator_of_commute a z * u (C.sec x z)) (C.p x) := (h1.mul h_le_1577).sub ((h_loc_16046 _).mul h_le_8462)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.integral_of_derivation_valuation_bounds (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show directional_derivative _ (C.p x) (drop_nonpos_of_zero_direction j) = 0
        rw [(hF.ring (n + 1) (fun z => (1 + exists_monic_annihilator_of_commute a z * h (exists_monic_annihilator_of_commute a z)) * g (C.sec x z))
            (fun z => exists_monic_annihilator_of_commute a z * u (C.sec x z)) (C.p x) (drop_nonpos_of_zero_direction j) (h1.mul h_le_1577)
            ((h_loc_16046 _).mul h_le_8462)).2.2.2.1, hlu,
          (hF.ring (n + 1) (fun z => 1 + exists_monic_annihilator_of_commute a z * h (exists_monic_annihilator_of_commute a z)) (fun z => g (C.sec x z)) (C.p x)
            (drop_nonpos_of_zero_direction j) h1 h_le_1577).2.2.2.2.2,
          (hF.ring (n + 1) (fun _ => 1) (fun z => exists_monic_annihilator_of_commute a z * h (exists_monic_annihilator_of_commute a z)) (C.p x) (drop_nonpos_of_zero_direction j)
            (differentiableAt_const _) ((h_loc_16046 _).mul (h_loc_9541 _))).2.1,
          (hF.ring (n + 1) (exists_monic_annihilator_of_commute a) (fun z => h (exists_monic_annihilator_of_commute a z)) (C.p x) (drop_nonpos_of_zero_direction j) (h_loc_16046 _)
            (h_loc_9541 _)).2.2.2.2.2,
          directional_derivative_const_2, directional_derivative_zero_1 hF hA.differentiableAt, directional_derivative_zero_1 hF (h_le_8600 _), hchain, homogeneous_component_eq_self_1]
        ring
      · filter_upwards [hsn] with ξ hξ
        rw [hξ.2.1]
    · have hk : DifferentiableAt ℝ (fun z => 0 - exists_monic_annihilator_of_commute a z * u (C.sec x z)) (C.p x) :=
        (differentiableAt_const _).sub ((h_loc_16046 _).mul h_le_8462)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.integral_of_derivation_valuation_bounds (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show directional_derivative _ (C.p x) (drop_nonpos_of_zero_direction j) = 0
        rw [(hF.ring (n + 1) (fun _ => 0) (fun z => exists_monic_annihilator_of_commute a z * u (C.sec x z)) (C.p x) (drop_nonpos_of_zero_direction j)
          (differentiableAt_const _) ((h_loc_16046 _).mul h_le_8462)).2.2.2.1, hlu, directional_derivative_const_2,
          has_matrix_derivative_at_ratio _ (by linarith [not_lt.1 hlt])]
        ring
      · filter_upwards [hsn, h_loc_11894 _ (not_lt.1 hlt)] with ξ hξ h_loc_14106
        rw [hξ.2.1, (h_loc_20866 _).2.2 h_loc_14106.le]
        ring
  · intro x hx
    have h_loc_24748 := (hLog (n + 1) (C.p x) (ε ^ 2) (by positivity)).2 (exists_monic_annihilator_of_commute a) (h_loc_10252 _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(1 + exists_monic_annihilator_of_commute a (C.p x) * h (exists_monic_annihilator_of_commute a (C.p x))) * g x‖ ≤ ‖g x‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h_loc_20866 _).1
    · intro h0
      show (1 + exists_monic_annihilator_of_commute a (C.p x) * h (exists_monic_annihilator_of_commute a (C.p x))) * g x = g x
      rw [h0]
      ring
    · intro hle
      have h1 := (h_loc_20866 _).2.2 (by linarith : ε / 2 ≤ ‖exists_monic_annihilator_of_commute a (C.p x)‖)
      refine ⟨show (1 + exists_monic_annihilator_of_commute a (C.p x) * h (exists_monic_annihilator_of_commute a (C.p x))) * g x = 0 by rw [h1, zero_mul], ?_⟩
      funext j
      show g x * directional_derivative h (exists_monic_annihilator_of_commute a (C.p x)) 1 * conj (fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p x) (drop_nonpos_of_zero_direction j)) = 0
      rw [has_matrix_derivative_at_ratio _ (by linarith)]
      simp
    · intro w
      show ‖exi_114 (fun j => g x * directional_derivative h (exists_monic_annihilator_of_commute a (C.p x)) 1 *
        conj (fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p x) (drop_nonpos_of_zero_direction j))) w‖ ^ 2 ≤ _
      have h_loc_7251 : exi_114 (fun j => g x * directional_derivative h (exists_monic_annihilator_of_commute a (C.p x)) 1 *
          conj (fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p x) (drop_nonpos_of_zero_direction j))) w =
          g x * directional_derivative h (exists_monic_annihilator_of_commute a (C.p x)) 1 * conj (fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p x) w) := by
        rw [continuous_linear_map_eq_sum_coordinates (fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p x)) w]
        simp only [exi_114, map_sum, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h_loc_7251, h_loc_24748.2 w, norm_mul, norm_mul, Complex.norm_conj]
      have hε2 : 0 < ε ^ 2 := by positivity
      by_cases hlt : ‖exists_monic_annihilator_of_commute a (C.p x)‖ < ε
      · have hd := (h_loc_20866 (exists_monic_annihilator_of_commute a (C.p x))).2.1
        have h_lt_325 : 0 ≤ ‖exists_monic_annihilator_of_commute a (C.p x)‖ := norm_nonneg _
        have hq : 0 < ε ^ 2 + ‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2 := by positivity
        have hL2 : ‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ h_lt_325 hlt.le 2
        have rat_norm_inv_two_le_one : (ε ^ 2 + ‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2) ^ 2 ≤ 4 * (ε ^ 2) ^ 2 :=
          calc _ ≤ (2 * ε ^ 2) ^ 2 := pow_le_pow_left₀ hq.le (by linarith) 2
            _ = 4 * (ε ^ 2) ^ 2 := by ring
        have h_diff_20 : ‖directional_derivative h (exists_monic_annihilator_of_commute a (C.p x)) 1‖ ^ 2 ≤ (c0 / ε ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd 2
        have hc : (c0 / ε ^ 2) ^ 2 ≤ 4 * c0 ^ 2 / (ε ^ 2 + ‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left rat_norm_inv_two_le_one (sq_nonneg c0)]
        have heq : 4 * c0 ^ 2 / ε ^ 2 * ‖g x‖ ^ 2 * (ε ^ 2 * ‖fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p x) w‖ ^ 2 /
            (ε ^ 2 + ‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2) ^ 2) = ‖g x‖ ^ 2 *
            (4 * c0 ^ 2 / (ε ^ 2 + ‖exists_monic_annihilator_of_commute a (C.p x)‖ ^ 2) ^ 2) *
            ‖fderiv ℂ (exists_monic_annihilator_of_commute a) (C.p x) w‖ ^ 2 := by
          field_simp
        rw [heq, mul_pow, mul_pow]
        gcongr
        exact h_diff_20.trans hc
      · rw [has_matrix_derivative_at_ratio _ (by linarith [not_lt.1 hlt]), norm_zero, mul_zero, zero_mul,
          zero_pow two_ne_zero]
        positivity

end auxiliary_existence_condition_holds

theorem auxiliary_existence_condition_holds : auxiliary_existence_condition_1 := by
  exact w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis.auxiliary_existence_condition_holds.prime_specialization_of_uniformizer

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
