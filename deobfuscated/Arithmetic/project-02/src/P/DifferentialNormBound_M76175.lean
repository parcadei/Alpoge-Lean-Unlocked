import P.ModelLiftingPrinciples_M40020

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T]

private def coordinate_cost (c : T → T → ℝ) (t₀ b : T) (i j : G) : ℝ := triangle_defect c b (i • t₀) (j • t₀)

private lemma abs_defect_le_one {c : T → T → ℝ} (hc : AlternatingDefectBound c) (t₀ b : T) (i j : G) :
    |coordinate_cost c t₀ b i j| ≤ 1 :=
  (hc.bound _ _ _).trans (by norm_num)

private lemma alternating_defect_swap {c : T → T → ℝ} (hc : AlternatingDefectBound c) (t₀ b : T) (i j : G) :
    coordinate_cost c t₀ b i j = -coordinate_cost c t₀ b j i := by
  simp only [coordinate_cost, triangle_defect]
  rw [hc.anti b (i • t₀), hc.anti (i • t₀) (j • t₀), hc.anti (j • t₀) b]
  ring

private lemma alternating_defect_bound {c : T → T → ℝ} (hc : AlternatingDefectBound c) (t₀ b : T) :
    cost_condition (coordinate_cost (G := G) c t₀ b) := by
  intro k x v wed_100
  have twisted_real_part_cosine_bound : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, wed_100, Complex.zero_re]
  have has_fderiv_at_im_of_has_deriv_at : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, wed_100, Complex.zero_im]
  have e1 : ∑ i, ∑ j, c b (x i • t₀) * (v i).re * (v j).im = 0 := by
    simp [← Finset.mul_sum, has_fderiv_at_im_of_has_deriv_at]
  have e2 : ∑ i, ∑ j, c (x j • t₀) b * (v i).re * (v j).im = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, ← Finset.mul_sum, twisted_real_part_cosine_bound]
  have key : ∑ i, ∑ j, coordinate_cost c t₀ b (x i) (x j) * (v i).re * (v j).im =
      ∑ i, ∑ j, c (x i • t₀) (x j • t₀) * (v i).re * (v j).im := by
    simp only [coordinate_cost, triangle_defect, add_mul, Finset.sum_add_distrib, e1, e2, zero_add, add_zero]
  rw [key]
  exact hc.exists_injective_partition_area_formula k (fun i => x i • t₀) v wed_100

private lemma alternating_defect_change_basepoint {c : T → T → ℝ} (hc : AlternatingDefectBound c) (t₀ b b' : T) (i j : G) :
    coordinate_cost c t₀ b i j + (c (j • t₀) b' - c (j • t₀) b) - (c (i • t₀) b' - c (i • t₀) b) =
      coordinate_cost c t₀ b' i j := by
  simp only [coordinate_cost, triangle_defect]
  rw [hc.anti b (i • t₀), hc.anti b' (i • t₀)]
  ring

private lemma alternating_defect_left_translate {c : T → T → ℝ} (aeval_smul_of_homogeneous_2 : ∀ (g : G) s t, c (g • s) (g • t) = c s t)
    (t₀ b : T) (g i j : G) : coordinate_cost c t₀ b (g * i) (g * j) = coordinate_cost c t₀ (g⁻¹ • b) i j := by
  have h1 := aeval_smul_of_homogeneous_2 g (g⁻¹ • b) (i • t₀)
  have h2 := aeval_smul_of_homogeneous_2 g (j • t₀) (g⁻¹ • b)
  rw [smul_inv_smul] at h1 h2
  simp only [coordinate_cost, triangle_defect, mul_smul, h1, h2, aeval_smul_of_homogeneous_2]

private lemma local_operator_congr {f f' : ℂ → ℝ} {t : ℂ} (h : f =ᶠ[𝓝 t] f') : etale_solution_det f t = etale_solution_det f' t := by
  simp only [etale_solution_det, h.fderiv.fderiv_eq]

private lemma form_component_congr_germ {a a' : ℂ → ℂ →L[ℝ] ℝ} {t : ℂ} (h : a =ᶠ[𝓝 t] a') :
    form_component a t = form_component a' t := by
  simp only [form_component, h.fderiv_eq]

section Data
variable {C : BoundaryClosedFlags X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}

private lemma exists_local_orbit_section (hL : covering_branches_off_finite_set) (hD : BoundaryBundleData G C π c s L) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : IndependentDerivationEstimates (C.pull π) O τ) :
    SmoothHomogeneousFamily O (fun (g : G) t => s (g⁻¹ • τ t)) ∧ (∀ t ∈ O, ∃ g : G, s (g⁻¹ • τ t) ≠ 0) ∧
      ∀ t ∈ O, lie_word_functional_of_graph_condition π s (π (τ t)) = family_norm_at (fun (g : G) t => s (g⁻¹ • τ t)) t := by
  obtain ⟨-, -, -, -, h⟩ := hL X Z G C π hD.eventually_transfer_to_alg_closed_fields hD.principal
  obtain ⟨-, -, -, extended_function_family⟩ := h O τ hτ
  obtain ⟨hF, hsum⟩ := extended_function_family s L hD.balanced_direction_estimate hD.cont
  refine ⟨hF, fun t ht => ?_, hsum⟩
  obtain ⟨h_mem_2487, hp⟩ := hτ.2.2 t ht
  obtain ⟨z, hz, hs⟩ := hD.alive (field_range_le_of_ratios_generate t) (π (τ t)) ⟨h_mem_2487, hp⟩
  obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z h_mem_2487 hz
  exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩

omit [TopologicalSpace X] in
private lemma projection_of_local_lift {O : Set ℂ} {τ : ℂ → Z} (hτ : IndependentDerivationEstimates (C.pull π) O τ) {t : ℂ} (ht : t ∈ O) :
    C.p (π (τ t)) 0 = t :=
  congrFun (hτ.2.2 t ht).2 0

variable {t₀ : T} {u : Z → T → ℝ}

private lemma potential_add_constant (hL : covering_branches_off_finite_set) (hC : analytic_differentiability_condition_8) (hD : BoundaryBundleData G C π c s L)
    (hU : InvariantBoundaryPotential G C π c s t₀ u) (z : Z) (b b' : T) (m : ℝ) (hz : π z ∈ C.Ω)
    (hm : ∀ t, c t b' = c t b + m) : u z b' = u z b + m := by
  obtain ⟨-, -, -, hex, -⟩ := hL X Z G C π hD.eventually_transfer_to_alg_closed_fields hD.principal
  obtain ⟨O, τ, hτ, hO, h_loc_11307⟩ := hex z hz
  generalize C.p (π z) 0 = t at hO h_loc_11307
  subst h_loc_11307
  obtain ⟨hF, eva_108, h_le_3987⟩ := exists_local_orbit_section hL hD hτ
  have h1 := ((hC G O _ hF eva_108).2.1 t hO).tsum_eq
  have hp : ∀ g : G, ‖s (g⁻¹ • τ t)‖ ^ 2 / lie_word_functional_of_graph_condition π s (π (τ t)) =
      analytic_component_size (fun (g : G) t => s (g⁻¹ • τ t)) t g := by
    intro g
    rw [h_le_3987 t hO]
    rfl
  have hsub := hU.sub (τ t) b b' hz
  simp only [hm, add_sub_cancel_left, hp, tsum_mul_left, h1, mul_one] at hsub
  linarith

private def parameter_differential (c : T → T → ℝ) (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) (τ : ℂ → Z) (b : T)
    (t : ℂ) : ℂ →L[ℝ] ℝ :=
  continuous_symplectic_family_aux (coordinate_cost (G := G) c t₀ b) (analytic_component_size fun (g : G) t => s (g⁻¹ • τ t)) t -
    fderiv ℝ (fun w => u (τ w) b) t

private lemma derivative_norm_pullback_bound (hL : covering_branches_off_finite_set) (hC : analytic_differentiability_condition_8) (hD : BoundaryBundleData G C π c s L)
    (hU : InvariantBoundaryPotential G C π c s t₀ u) {O : Set ℂ} {τ : ℂ → Z} (hτ : IndependentDerivationEstimates (C.pull π) O τ) {t : ℂ}
    (ht : t ∈ O) (b b' : T) : parameter_differential (G := G) c s t₀ u τ b' t = parameter_differential (G := G) c s t₀ u τ b t := by
  obtain ⟨hF, eva_108, h_le_3987⟩ := exists_local_orbit_section hL hD hτ
  set κ : G → ℝ := fun g => c (g • t₀) b' - c (g • t₀) b
  have hκ : ∀ g, |κ g| ≤ 1 / 2 + |c b' b| := by
    intro g
    have h1 := hD.norm_data.bound (g • t₀) b' b
    have h2 : κ g = triangle_defect c (g • t₀) b' b - c b' b := by
      simp only [κ, triangle_defect]
      rw [hD.norm_data.anti b (g • t₀)]
      ring
    rw [h2]
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨-, -, -, hconn⟩ := hC G O _ hF eva_108
  have hg := ((hconn _ (abs_defect_le_one hD.norm_data t₀ b)).2 t ht).2.1 κ _ hκ
  have h_loc_11950 : (fun i j => coordinate_cost c t₀ b i j + κ j - κ i) = coordinate_cost c t₀ b' := by
    funext i j
    exact alternating_defect_change_basepoint hD.norm_data t₀ b b' i j
  rw [h_loc_11950] at hg
  have h_loc_21451 : mul_volume_ball_le_lintegral_of_circle_average κ (analytic_component_size fun (g : G) t => s (g⁻¹ • τ t)) =ᶠ[𝓝 t] fun w => u (τ w) b' - u (τ w) b := by
    filter_upwards [hτ.1.mem_nhds ht] with w hw
    rw [hU.sub (τ w) b b' (hτ.2.2 w hw).1, h_le_3987 w hw]
    rfl
  have hdu : ∀ b, DifferentiableAt ℝ (fun w => u (τ w) b) t := fun b =>
    ((hU.smooth O τ b hτ).differentiableOn (by norm_num)).differentiableAt (hτ.1.mem_nhds ht)
  simp only [parameter_differential]
  rw [hg, h_loc_21451.fderiv_eq, fderiv_fun_sub (hdu b') (hdu b)]
  abel

private lemma local_lift_translate_identity (hD : BoundaryBundleData G C π c s L) (hU : InvariantBoundaryPotential G C π c s t₀ u) {O : Set ℂ}
    {τ τ' : ℂ → Z} (hτ : IndependentDerivationEstimates (C.pull π) O τ) {g : G} {t : ℂ} (ht : t ∈ O)
    (h : ∀ᶠ w in 𝓝 t, τ' w = g • τ w) (b : T) :
    parameter_differential (G := G) c s t₀ u τ' b t = parameter_differential (G := G) c s t₀ u τ (g⁻¹ • b) t := by
  have hf : ∀ w, τ' w = g • τ w → ∀ k : G, s (k⁻¹ • τ' w) = s ((g⁻¹ * k)⁻¹ • τ w) := by
    intro w hw k
    rw [hw, mul_inv_rev, inv_inv, mul_smul]
  have hp : ∀ w, τ' w = g • τ w → ∀ k : G, analytic_component_size (fun (k : G) t => s (k⁻¹ • τ' t)) w k =
      analytic_component_size (fun (k : G) t => s (k⁻¹ • τ t)) w (g⁻¹ * k) := by
    intro w hw k
    simp only [analytic_component_size, family_norm_at, hf w hw]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k => ‖s (k⁻¹ • τ w)‖ ^ 2)
  have hconn : continuous_symplectic_family_aux (coordinate_cost c t₀ b) (analytic_component_size fun (k : G) t => s (k⁻¹ • τ' t)) t =
      continuous_symplectic_family_aux (coordinate_cost c t₀ (g⁻¹ • b)) (analytic_component_size fun (k : G) t => s (k⁻¹ • τ t)) t := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [h] with w hw
    simp only [hp t h.self_of_nhds, hp w hw]
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun j => ?_
    simp [alternating_defect_left_translate hD.map_int_smul]
  have hu : (fun w => u (τ' w) b) =ᶠ[𝓝 t] fun w => u (τ w) (g⁻¹ • b) := by
    filter_upwards [h, hτ.1.mem_nhds ht] with w hw h_loc_8144
    have := hU.inv g (τ w) (g⁻¹ • b) (hτ.2.2 w h_loc_8144).1
    rwa [smul_inv_smul, ← hw] at this
  simp only [parameter_differential, hconn, hu.fderiv_eq]

end Data

theorem differential_norm_bound_1 : reduction_condition_7 := by
  intro hL hC X Z G T _ _ _ _ _ C π c s L t₀ u hD hU
  classical
  let w : X → ℝ := fun x => Real.log (lie_word_functional_of_graph_condition π s x)
  let FiberDegreeCompatibility : X → (ℂ → Z) → Prop := fun x τ =>
    ∃ O, IndependentDerivationEstimates (C.pull π) O τ ∧ C.p x 0 ∈ O ∧ π (τ (C.p x 0)) = x
  let μ : X → ℝ := fun x =>
    if h : ∃ τ, FiberDegreeCompatibility x τ then etale_solution_det (fun t => w (π (h.choose t))) (C.p x 0) else 0
  let a : X → ℂ →L[ℝ] ℝ := fun x =>
    if h : ∃ τ, FiberDegreeCompatibility x τ then parameter_differential (G := G) c s t₀ u h.choose t₀ (C.p x 0) else 0
  have key : ∀ O τ, IndependentDerivationEstimates (C.pull π) O τ → ∀ t ∈ O,
      μ (π (τ t)) = etale_solution_det (fun t => w (π (τ t))) t ∧ a (π (τ t)) = parameter_differential (G := G) c s t₀ u τ t₀ t := by
    intro O τ hτ t ht
    have hx := projection_of_local_lift hτ ht
    have h : ∃ τ', FiberDegreeCompatibility (π (τ t)) τ' := ⟨τ, O, hτ, by rw [hx]; exact ht, by rw [hx]⟩
    obtain ⟨O', hτ', ht', hπ⟩ := h.choose_spec
    rw [hx] at ht' hπ
    obtain ⟨-, -, -, -, h_loc_2985⟩ := hL X Z G C π hD.eventually_transfer_to_alg_closed_fields hD.principal
    obtain ⟨g, hg⟩ := ((h_loc_2985 O' _ hτ').2.2.1 O τ t hτ ht' ht hπ.symm)
    refine ⟨?_, ?_⟩
    · simp only [μ, h, ↓reduceDIte, hx]
      refine local_operator_congr ?_
      filter_upwards [hg] with v wed_100
      rw [wed_100, hD.principal.inv]
    · simp only [a, h, ↓reduceDIte, hx]
      rw [local_lift_translate_identity hD hU hτ' ht' hg, derivative_norm_pullback_bound hL hC hD hU hτ' ht' t₀ (g⁻¹ • t₀)]
  refine ⟨μ, a, hU.inv, fun z b b' m hz hm => potential_add_constant hL hC hD hU z b b' m hz hm,
    fun O τ hτ => ?_⟩
  obtain ⟨hF, eva_108, h_le_3987⟩ := exists_local_orbit_section hL hD hτ
  obtain ⟨exh_100, -, -, hconn⟩ := hC G O _ hF eva_108
  set p := analytic_component_size fun (g : G) t => s (g⁻¹ • τ t)
  have hw : EqOn (fun t => w (π (τ t))) (fun t => Real.log (family_norm_at (fun (g : G) t => s (g⁻¹ • τ t)) t)) O :=
    fun t ht => by simp only [w, h_le_3987 t ht]
  have hu : ∀ b, ContDiffOn ℝ 2 (fun t => u (τ t) b) O := fun b => hU.smooth O τ b hτ
  have hc0 := hconn _ (abs_defect_le_one hD.norm_data t₀ t₀)
  have complex_function_pairing : ContDiffOn ℝ 1 (parameter_differential (G := G) c s t₀ u τ t₀) O :=
    hc0.1.sub ((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num))
  refine ⟨exh_100.congr hw, complex_function_pairing.congr fun t ht => (key O τ hτ t ht).2,
    fun b => (hu b).of_le (by norm_num), fun t ht => ⟨(key O τ hτ t ht).1, ?_, fun b => ?_⟩⟩
  · have h_loc_23120 : etale_solution_det (fun t => w (π (τ t))) t = etale_solution_det (fun t => Real.log (family_norm_at (fun (g : G) t => s (g⁻¹ • τ t)) t)) t :=
      local_operator_congr (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))
    have ha : form_component (fun t => a (π (τ t))) t = form_component (parameter_differential (G := G) c s t₀ u τ t₀) t :=
      form_component_congr_germ (Filter.eventuallyEq_of_mem (hτ.1.mem_nhds ht) fun v wed_100 => (key O τ hτ v wed_100).2)
    have hA : DifferentiableAt ℝ (continuous_symplectic_family_aux (coordinate_cost (G := G) c t₀ t₀) p) t :=
      (hc0.1.differentiableOn one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hB : DifferentiableAt ℝ (fderiv ℝ fun w => u (τ w) t₀) t :=
      (((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hsymm := ((hu t₀).contDiffAt (hτ.1.mem_nhds ht)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
    have h_loc_17973 : form_component (parameter_differential (G := G) c s t₀ u τ t₀) t = form_component (continuous_symplectic_family_aux (coordinate_cost (G := G) c t₀ t₀) p) t := by
      have : parameter_differential (G := G) c s t₀ u τ t₀ = fun v => continuous_symplectic_family_aux (coordinate_cost (G := G) c t₀ t₀) p v -
          fderiv ℝ (fun w => u (τ w) t₀) v := rfl
      rw [this, form_component, fderiv_fun_sub hA hB]
      simp only [sub_apply, form_component, hsymm 1 Complex.I]
      ring
    rw [(key O τ hτ t ht).1, ha, h_loc_17973, h_loc_23120]
    exact ((hc0.2 t ht).2.2 (alternating_defect_swap hD.norm_data t₀ t₀) (alternating_defect_bound hD.norm_data t₀ t₀))
  · rw [(key O τ hτ t ht).1, (key O τ hτ t ht).2, ← derivative_norm_pullback_bound hL hC hD hU hτ ht t₀ b,
      local_operator_congr (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))]
    have := ((hconn _ (abs_defect_le_one hD.norm_data t₀ b)).2 t ht).1
    simpa [parameter_differential] using this

end w_arith.PolynomialLinearAlgebra_1.Order
