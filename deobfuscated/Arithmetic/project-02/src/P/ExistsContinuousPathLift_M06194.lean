import P.ModelLiftingPrinciples_M40020
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open MeasureTheory Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order

private theorem exists_continuous_path_lift {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {π : Z → X} {Ω : Set X} (hπ : IsCoveringMapOn π Ω) {x : ℝ → X} {l : ℝ} (hl : 0 < l)
    (hx : ContinuousOn x (Icc 0 l)) (h_mem_1366 : ∀ θ ∈ Icc 0 l, x θ ∈ Ω) (z₀ : Z) (hz₀ : π z₀ = x 0) :
    ∃ γ : ℝ → Z, Continuous γ ∧ ∀ θ ∈ Icc 0 l, π (γ θ) = x θ := by
  have hmem : ∀ t : unitInterval, l * (t : ℝ) ∈ Icc 0 l := fun t =>
    ⟨mul_nonneg hl.le t.2.1, mul_le_of_le_one_right hl.le t.2.2⟩
  let γ₁ : C(unitInterval, Ω) :=
    ⟨fun t => ⟨x (l * t), h_mem_1366 _ (hmem t)⟩,
      ((hx.comp_continuous (continuous_const.mul continuous_subtype_val) hmem).subtype_mk _)⟩
  have hz : π z₀ ∈ Ω := hz₀ ▸ h_mem_1366 0 ⟨le_rfl, hl.le⟩
  obtain ⟨Γ, hΓ, -⟩ := hπ.isCoveringMap_restrictPreimage.exists_path_lifts γ₁ ⟨z₀, hz⟩
    (Subtype.ext (by simp [γ₁, hz₀]))
  refine ⟨fun θ => (Γ (projIcc 0 1 zero_le_one (θ / l))).1, continuous_subtype_val.comp
    (Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const l))), ?_⟩
  intro θ hθ
  have h2 : θ / l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hθ.1 hl.le, (div_le_one hl).2 hθ.2⟩
  have h1 := congrArg Subtype.val (congrFun hΓ (projIcc 0 1 zero_le_one (θ / l)))
  simp only [Function.comp_apply, Set.restrictPreimage, γ₁, ContinuousMap.coe_mk,
    projIcc_of_mem _ h2, MapsTo.val_restrict_apply] at h1
  show π (Γ (projIcc 0 1 zero_le_one (θ / l))).1 = x θ
  rw [projIcc_of_mem _ h2, h1, mul_div_cancel₀ θ hl.ne']

theorem path_lifting_condition : core_valuation_reduction := by
  intro _ h_loc_17243 htrace X Z G T _ _ _ _ _ C π c w μ a u x η l m hC hπ hconn hl hx hη hxC hxl hm
  obtain ⟨ha, hμ, -⟩ := htrace X Z G T C π c w μ a u hC hπ hconn
  obtain ⟨-, -, -, h_arg_2999, h_arg_2611⟩ := h_loc_17243 X Z G C π hC hπ
  have h0 : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, hl.le⟩
  have hlm : l ∈ Icc 0 l := ⟨hl.le, le_rfl⟩
  obtain ⟨z₀, hz₀⟩ := hπ.surj (x 0) (hxC 0 h0).1
  obtain ⟨γ, hγ, hγx⟩ :=
    exists_continuous_path_lift hπ.covering hl hx (fun θ hθ => (hxC θ hθ).1) z₀ hz₀
  have h_ne_zero_669 : π (γ 0) ∈ C.Ω := (hγx 0 h0).symm ▸ (hxC 0 h0).1
  obtain ⟨g, hg, -⟩ := hπ.trans (γ 0) (γ l) h_ne_zero_669 (by rw [hγx l hlm, hγx 0 h0, hxl])
  obtain ⟨b, hb⟩ := hm γ hγ.continuousOn hγx g hg.symm
  set h : ℝ → ℝ := fun θ => u (γ θ) b with hh
  have product_index_transfer : h l - h 0 = -m := by
    have h_ne_zero_105 : π (g • γ 0) ∈ C.Ω := (hπ.inv g (γ 0)).symm ▸ h_ne_zero_669
    have e1 := hconn.shift (g • γ 0) b (g • b) m h_ne_zero_105 hb
    have e2 := hconn.inv g (γ 0) b h_ne_zero_669
    simp only [hh, ← hg]
    linarith
  have hloc : ∀ measure_parameter ∈ Icc 0 l, ∃ φ : ℂ → ℝ, (∀ᶠ θ in 𝓝[Icc 0 l] measure_parameter, h θ = φ (η θ)) ∧
      DifferentiableAt ℝ φ (η measure_parameter) ∧ ‖a (x measure_parameter) + fderiv ℝ φ (η measure_parameter)‖ ^ 2 ≤ μ (x measure_parameter) := by
    intro measure_parameter hθ₀
    have hz : π (γ measure_parameter) ∈ C.Ω := (hγx measure_parameter hθ₀).symm ▸ (hxC measure_parameter hθ₀).1
    have hp : ∀ θ ∈ Icc 0 l, C.p (π (γ θ)) 0 = η θ := fun θ hθ => by
      rw [hγx θ hθ]; exact (hxC θ hθ).2
    obtain ⟨O, τ, hτ, hO, h_loc_11307⟩ := h_arg_2999 (γ measure_parameter) hz
    rw [hp measure_parameter hθ₀] at hO h_loc_11307
    have exi_115 := ((h_arg_2611 O τ hτ).2.1 (η measure_parameter) hO).1
    rw [h_loc_11307] at exi_115
    have ht : Tendsto γ (𝓝[Icc 0 l] measure_parameter) (𝓝[π ⁻¹' C.Ω] (γ measure_parameter)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun θ hθ => show π (γ θ) ∈ C.Ω from
          (hγx θ hθ).symm ▸ (hxC θ hθ).1⟩
    obtain ⟨-, -, hu1, hbound⟩ := hconn.leaf O τ hτ
    refine ⟨fun t => u (τ t) b, ?_, ((hu1 b).differentiableOn one_ne_zero (η measure_parameter) hO).differentiableAt
      (hτ.1.mem_nhds hO), ?_⟩
    · filter_upwards [ht.eventually exi_115, self_mem_nhdsWithin] with θ e hθ
      rw [hp θ hθ] at e
      simp only [hh, e]
    · have := (hbound (η measure_parameter) hO).2.2 b
      rwa [h_loc_11307, hγx measure_parameter hθ₀] at this
  have h_le_3447 : Differentiable ℝ η := hη.differentiable one_ne_zero
  have complex_coordinates : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have h_loc_14752 : uIcc 0 l = Icc 0 l := uIcc_of_le hl.le
  have hcont : ContinuousOn h (Icc 0 l) := fun measure_parameter hθ₀ => by
    obtain ⟨φ, exi_115, hφ, -⟩ := hloc measure_parameter hθ₀
    exact (hφ.continuousAt.comp h_le_3447.continuous.continuousAt).continuousWithinAt.congr_of_eventuallyEq
      exi_115 (exi_115.self_of_nhdsWithin hθ₀)
  have hderiv : ∀ measure_parameter ∈ Ioo 0 l, HasDerivAt h (deriv h measure_parameter) measure_parameter ∧
      |a (x measure_parameter) (deriv η measure_parameter) + deriv h measure_parameter| ≤ √(μ (x measure_parameter)) * ‖deriv η measure_parameter‖ := by
    intro measure_parameter hθ₀
    obtain ⟨φ, exi_115, hφ, hb⟩ := hloc measure_parameter (Ioo_subset_Icc_self hθ₀)
    have h_loc_15145 : h =ᶠ[𝓝 measure_parameter] φ ∘ η := by
      rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hθ₀.1 hθ₀.2)] at exi_115
    have hd : HasDerivAt h (fderiv ℝ φ (η measure_parameter) (deriv η measure_parameter)) measure_parameter :=
      (hφ.hasFDerivAt.comp_hasDerivAt measure_parameter (h_le_3447 measure_parameter).hasDerivAt).congr_of_eventuallyEq h_loc_15145
    rw [hd.deriv]
    refine ⟨hd, ?_⟩
    have hn : ‖a (x measure_parameter) + fderiv ℝ φ (η measure_parameter)‖ ≤ √(μ (x measure_parameter)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hb
    calc |a (x measure_parameter) (deriv η measure_parameter) + fderiv ℝ φ (η measure_parameter) (deriv η measure_parameter)|
        = ‖(a (x measure_parameter) + fderiv ℝ φ (η measure_parameter)) (deriv η measure_parameter)‖ := by
          rw [Real.norm_eq_abs, add_apply]
      _ ≤ ‖a (x measure_parameter) + fderiv ℝ φ (η measure_parameter)‖ * ‖deriv η measure_parameter‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ √(μ (x measure_parameter)) * ‖deriv η measure_parameter‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  have hmaps : MapsTo x (Icc 0 l) C.Ω := fun θ hθ => (hxC θ hθ).1
  have h_loc_13737 : ContinuousOn (fun θ => a (x θ) (deriv η θ)) (Icc 0 l) :=
    (ha.comp hx hmaps).clm_apply complex_coordinates.continuousOn
  have hBc : ContinuousOn (fun θ => √(μ (x θ)) * ‖deriv η θ‖) (Icc 0 l) :=
    (hμ.comp hx hmaps).sqrt.mul (continuous_norm.comp complex_coordinates).continuousOn
  have hA : IntervalIntegrable (fun θ => a (x θ) (deriv η θ)) volume 0 l :=
    (h_loc_14752 ▸ h_loc_13737).intervalIntegrable
  have hB : IntervalIntegrable (fun θ => √(μ (x θ)) * ‖deriv η θ‖) volume 0 l :=
    (h_loc_14752 ▸ hBc).intervalIntegrable
  obtain ⟨tensor_action_measure_and_linearity, h_mem_252⟩ := isCompact_Icc.exists_bound_of_continuousOn h_loc_13737
  obtain ⟨admissible_weight, adm_100⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hD : IntervalIntegrable (deriv h) volume 0 l := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2
      (IntegrableOn.of_bound measure_Ioo_lt_top (stronglyMeasurable_deriv h).aestronglyMeasurable
        (admissible_weight + tensor_action_measure_and_linearity) (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => ?_))
    have e1 := (hderiv θ hθ).2
    have e2 := h_mem_252 θ (Ioo_subset_Icc_self hθ)
    have spe_100 := adm_100 θ (Ioo_subset_Icc_self hθ)
    rw [Real.norm_eq_abs] at e2 spe_100 ⊢
    have finite_prime_condition_of_max_valuation_diff := le_abs_self (√(μ (x θ)) * ‖deriv η θ‖)
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have h_finite_92 : ∫ θ in (0 : ℝ)..l, deriv h θ = h l - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le hcont
      (fun θ hθ => (hderiv θ hθ).1) hD
  have hsum : (∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m =
      ∫ θ in (0 : ℝ)..l, (a (x θ) (deriv η θ) + deriv h θ) := by
    rw [intervalIntegral.integral_add hA hD, h_finite_92, product_index_transfer, sub_eq_add_neg]
  rw [hsum]
  refine (intervalIntegral.abs_integral_le_integral_abs hl.le).trans ?_
  exact intervalIntegral.integral_mono_on_of_le_Ioo hl.le (hA.add hD).abs hB
    fun θ hθ => (hderiv θ hθ).2

end w_arith.PolynomialLinearAlgebra_1.Order
