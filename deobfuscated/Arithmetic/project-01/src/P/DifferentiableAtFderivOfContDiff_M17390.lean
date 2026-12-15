import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.SmoothNorm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem eventually_differentiable_of_cont_diff_at {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
  (hf.eventually (by simp)).mono fun _ hx => hx.differentiableAt (by norm_num)

private theorem differentiable_at_fderiv_of_cont_diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {y : E} (hf : ContDiffAt ℝ 2 f y) : DifferentiableAt ℝ (fderiv ℝ f) y :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem directional_form_congr {f g : E → ℝ} {y : E} (h : f =ᶠ[𝓝 y] g) (v : E) : mem_weight_subgroup_of_block_diagonal f y v = mem_weight_subgroup_of_block_diagonal g y v := by
  unfold mem_weight_subgroup_of_block_diagonal
  rw [h.fderiv.fderiv_eq]

theorem weight_subgroup_sub {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    mem_weight_subgroup_of_block_diagonal (fun x => f x - g x) y v = mem_weight_subgroup_of_block_diagonal f y v - mem_weight_subgroup_of_block_diagonal g y v := by
  have h : fderiv ℝ (fun x => f x - g x) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ g :=
    (eventually_differentiable_of_cont_diff_at hf).mp ((eventually_differentiable_of_cont_diff_at hg).mono fun x hgx hfx =>
      fderiv_sub hfx hgx)
  unfold mem_weight_subgroup_of_block_diagonal
  rw [h.fderiv_eq, fderiv_sub (differentiable_at_fderiv_of_cont_diff hf) (differentiable_at_fderiv_of_cont_diff hg)]
  simp only [_root_.sub_apply]
  ring

theorem second_derivative_nonneg_at_local_min {w : E → ℝ} {y : E} (hw : ContDiffAt ℝ 2 w y)
    (stable_subspace_of_commuting_span : IsLocalMin w y) (e : E) : 0 ≤ fderiv ℝ (fderiv ℝ w) y e e := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨A, hA⟩ : ∃ A, fderiv ℝ (fderiv ℝ w) y e e = A := ⟨_, rfl⟩
  rw [hA] at hneg
  have h_loc_17868 : Tendsto (fun s : ℝ => y + s • e) (𝓝 0) (𝓝 y) := by
    have : Continuous fun s : ℝ => y + s • e := continuous_const.add (continuous_id.smul continuous_const)
    simpa using this.tendsto 0
  have h_loc_11886 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y + s • e) e s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const e).const_add y
  have hderiv : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => w (y + s • e) - A / 4 * s ^ 2)
      (fderiv ℝ w (y + s • e) e - A / 4 * (2 * s)) s := by
    filter_upwards [h_loc_17868.eventually (eventually_differentiable_of_cont_diff_at hw)] with s hs
    have h1 : HasDerivAt (fun s : ℝ => w (y + s • e)) (fderiv ℝ w (y + s • e) e) s :=
      hs.hasFDerivAt.comp_hasDerivAt s (h_loc_11886 s)
    have h2 : HasDerivAt (fun s : ℝ => A / 4 * s ^ 2) (A / 4 * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (A / 4)
    exact h1.sub h2
  have hD1 : deriv (fun s : ℝ => w (y + s • e) - A / 4 * s ^ 2) 0 = 0 := by
    rw [hderiv.self_of_nhds.deriv]
    simp [stable_subspace_of_commuting_span.fderiv_eq_zero]
  have hF : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) y) (y + (0 : ℝ) • e) := by
    simpa using (differentiable_at_fderiv_of_cont_diff hw).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ w (y + s • e) e) A 0 := by
    have h3a : HasDerivAt (fun s : ℝ => fderiv ℝ w (y + s • e)) (fderiv ℝ (fderiv ℝ w) y e) 0 :=
      hF.comp_hasDerivAt (0 : ℝ) (h_loc_11886 0)
    have h_le_2024 := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3a
    rw [← hA]
    exact h_le_2024
  have h4 : HasDerivAt (fun s : ℝ => A / 4 * (2 * s)) (A / 2) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul (A / 4)
    convert this using 1 <;> first | rfl | ring
  have analytic_norm_bound_eq : deriv (deriv fun s : ℝ => w (y + s • e) - A / 4 * s ^ 2) 0 = A - A / 2 := by
    have heq : deriv (fun s : ℝ => w (y + s • e) - A / 4 * s ^ 2) =ᶠ[𝓝 0]
        fun s => fderiv ℝ w (y + s • e) e - A / 4 * (2 * s) :=
      hderiv.mono fun s hs => hs.deriv
    rw [heq.deriv_eq]
    exact (h3.sub h4).deriv
  have hmax : IsLocalMax (fun s : ℝ => w (y + s • e) - A / 4 * s ^ 2) 0 :=
    isLocalMax_of_deriv_deriv_neg (by rw [analytic_norm_bound_eq]; linarith) hD1 hderiv.self_of_nhds.continuousAt
  have h_loc_21585 : ∀ᶠ s in 𝓝 (0 : ℝ), w y ≤ w (y + s • e) := h_loc_17868.eventually stable_subspace_of_commuting_span
  obtain ⟨s, ⟨hs1, det_eq_weight_two_minor⟩, hs0⟩ :=
    (((hmax.and h_loc_21585).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  have h_ne_zero_1215 : s ≠ 0 := hs0
  have hpos : 0 < s ^ 2 := by positivity
  simp only [zero_smul, add_zero] at hs1
  nlinarith

theorem second_derivative_comparison {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (hle : ∀ᶠ x in 𝓝 y, g x ≤ f x) (heq : g y = f y) (v : E) :
    mem_weight_subgroup_of_block_diagonal g y v ≤ mem_weight_subgroup_of_block_diagonal f y v := by
  have hw : ContDiffAt ℝ 2 (fun x => f x - g x) y := hf.sub hg
  have stable_subspace_of_commuting_span : IsLocalMin (fun x => f x - g x) y :=
    hle.mono fun x hx => by simp only [heq, sub_self]; linarith
  have h := weight_subgroup_sub hf hg v
  have h1 := second_derivative_nonneg_at_local_min hw stable_subspace_of_commuting_span v
  have h2 := second_derivative_nonneg_at_local_min hw stable_subspace_of_commuting_span (I • v)
  have h3 : 0 ≤ mem_weight_subgroup_of_block_diagonal (fun x => f x - g x) y v := by unfold mem_weight_subgroup_of_block_diagonal; positivity
  linarith

theorem abs_second_derivative_comp_le {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : G →L[ℝ] ℝ)
    {f : E → G} {y : E} (hf : ContDiffAt ℝ 2 f y) (v : E) :
    |mem_weight_subgroup_of_block_diagonal (fun x => L (f x)) y v| ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 := by
  set Φ := ContinuousLinearMap.compL ℝ E G ℝ L
  have hd : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun _ hx => hx.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun x => L (f x)) =ᶠ[𝓝 y] fun x => Φ (fderiv ℝ f x) :=
    hd.mono fun x hx => (L.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun x => Φ (fderiv ℝ f x)) y = Φ.comp (fderiv ℝ (fderiv ℝ f) y) :=
    (Φ.hasFDerivAt.comp y (differentiable_at_fderiv_of_cont_diff hf).hasFDerivAt).fderiv
  have key : ∀ u : E, fderiv ℝ (fderiv ℝ fun x => L (f x)) y u u = L (fderiv ℝ (fderiv ℝ f) y u u) := by
    intro u
    rw [h.fderiv_eq, h2]
    rfl
  have hb : ∀ u : E, |L (fderiv ℝ (fderiv ℝ f) y u u)| ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖u‖ ^ 2 := by
    intro u
    calc |L (fderiv ℝ (fderiv ℝ f) y u u)| ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) y u u‖ := by
          rw [← Real.norm_eq_abs]; exact L.le_opNorm _
      _ ≤ ‖L‖ * (‖fderiv ℝ (fderiv ℝ f) y‖ * ‖u‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm₂ _ _ _) (norm_nonneg _)
      _ = ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖u‖ ^ 2 := by ring
  have hI : ‖(I • v : E)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have wed_100 := hb v
  have h_loc_17819 := hb (I • v)
  rw [hI] at h_loc_17819
  unfold mem_weight_subgroup_of_block_diagonal
  rw [key, key, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hK : 0 ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 := by positivity
  have := abs_add_le (L (fderiv ℝ (fderiv ℝ f) y v v)) (L (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)))
  rw [div_le_iff₀ (by norm_num)]
  linarith

end w_arith.Hyperbolic_1.SmoothNorm
