import Mathlib
import P.RootPairingTrichotomy_M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

section h_arg_4424

variable {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
  {S : Set (conjugate_point_condition g d e)} {Γ : Subgroup (GermExpressionBound g)} {g' : ℕ}

private def projection_values (X : EquivariantAnalyticProjection S Γ g') (φ : invariant_forms_submodule g' → ℝ) (w : d → ℂ) : Set ℝ :=
  {x | ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = x}

private def projected_form_value (X : EquivariantAnalyticProjection S Γ g') (φ : invariant_forms_submodule g' → ℝ) (w : d → ℂ) : ℝ :=
  sSup (projection_values X φ w)

omit [Fintype d] [Fintype e] in
private theorem projected_action_invariant (X : EquivariantAnalyticProjection S Γ g') {φ : invariant_forms_submodule g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ weight_submonoid g', φ (act_on_analytic_coordinates (X.π γ) v) = φ v)
    {γ : GermExpressionBound g} (hγ : γ ∈ Γ) {p : conjugate_point_condition g d e} (hp : p ∈ S) :
    φ (X.pr (act_on_analytic_coordinates γ p.2.1)) = φ (X.pr p.2.1) := by
  have h1 : X.pr (act_on_analytic_coordinates γ p.2.1) = act_on_analytic_coordinates (X.π ⟨γ, hγ⟩) (X.pr p.2.1) := X.modular_action_equivariance ⟨γ, hγ⟩ p hp
  rw [h1]
  exact hφ _ _ (X.ana_103 p hp).2

private theorem exists_local_analytic_family (hS : InvariantPrincipalOpenData h S Γ) (X : EquivariantAnalyticProjection S Γ g') {φ : invariant_forms_submodule g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ weight_submonoid g', φ (act_on_analytic_coordinates (X.π γ) v) = φ v)
    {wei_121 : d → ℂ} (hw0 : MvPolynomial.eval wei_121 h ≠ 0) :
    ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → EquivariantFiltrationFamily g e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball wei_121 r) ∧ ∀ w ∈ ball wei_121 r, (w, σ w) ∈ S) ∧
      ∀ w ∈ ball wei_121 r, projection_values X φ w = (fun σ => φ (X.pr (σ w).1)) '' 𝓑 := by
  obtain ⟨r, hr, 𝓑, hfin, hB, hcov⟩ := hS.loc wei_121 hw0
  refine ⟨r, hr, 𝓑, hfin, hB, fun w hw => ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, hq'⟩ := hcov (w, q) hq hw
    refine ⟨σ, hσ, ?_⟩
    have hq'' : q = exists_rational_matrix_polynomials γ (σ w) := hq'
    rw [hq'']
    exact (projected_action_invariant X hφ hγ (p := (w, σ w)) ((hB σ hσ).2 w hw)).symm
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ w, (hB σ hσ).2 w hw, rfl⟩

private theorem invariant_function_of_nonvanishing (differential_extension_condition_holds : differential_extension_condition_2) (hS : InvariantPrincipalOpenData h S Γ) (eva_108 : S.Nonempty) (X : EquivariantAnalyticProjection S Γ g')
    {φ : invariant_forms_submodule g' → ℝ} (hφ : ∀ γ : Γ, ∀ v ∈ weight_submonoid g', φ (act_on_analytic_coordinates (X.π γ) v) = φ v)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) :
    projected_form_value X φ w ∈ projection_values X φ w ∧ ∀ x ∈ projection_values X φ w, x ≤ projected_form_value X φ w := by
  obtain ⟨r, hr, 𝓑, hfin, -, com_102⟩ := exists_local_analytic_family hS X hφ hw
  have h_finite_29 : (projection_values X φ w).Finite := by
    rw [com_102 w (mem_ball_self hr)]
    exact hfin.image _
  obtain ⟨q, hq⟩ := differential_extension_condition_holds g d e h S Γ hS eva_108 w hw
  have h_loc_11209 : (projection_values X φ w).Nonempty := ⟨_, q, hq, rfl⟩
  exact ⟨h_loc_11209.csSup_mem h_finite_29, fun x hx => le_csSup h_finite_29.bddAbove hx⟩

omit [Fintype d] in
private theorem finite_zeros_on_affine_line_1 {w : d → ℂ} (w' : d → ℂ) (hw : MvPolynomial.eval w h ≠ 0) :
    ∃ Z : Finset ℂ, ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0 := by
  classical
  have key : ∀ (t : ℂ) (p : MvPolynomial d ℂ),
      (MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i))
        p).eval t = MvPolynomial.eval (w + t • (w' - w)) p := by
    intro t p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp_all
    | mul_X p i hp => simp_all
  obtain ⟨P, h_loc_20177⟩ : ∃ P : Polynomial ℂ, P =
      MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i)) h :=
    ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    intro hP
    have h0 : P.eval 0 = MvPolynomial.eval w h := by
      rw [h_loc_20177, key, zero_smul, add_zero]
    rw [hP, Polynomial.eval_zero] at h0
    exact hw h0.symm
  refine ⟨P.roots.toFinset, fun t => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, h_loc_20177, key]

private theorem differentiable_derivation_coordinates (differential_extension_condition_holds : differential_extension_condition_2) (hS : InvariantPrincipalOpenData h S Γ) (eva_108 : S.Nonempty) (X : EquivariantAnalyticProjection S Γ g')
    {φ : invariant_forms_submodule g' → ℝ} (h_loc_22876 : AnalyticPlurisubharmonicFunction φ) (hφ : ∀ γ : Γ, ∀ v ∈ weight_submonoid g', φ (act_on_analytic_coordinates (X.π γ) v) = φ v)
    (w w' : d → ℂ) {t0 : ℂ} (exc_101 : MvPolynomial.eval (w + t0 • (w' - w)) h ≠ 0) :
    ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
      (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ etale_solution_det f t ∧
        f t ≤ projected_form_value X φ (w + t • (w' - w))) ∧
      ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = projected_form_value X φ (w + t • (w' - w)) := by
  set v := w' - w with wed_100
  obtain ⟨r', hr', 𝓑, hfin, hB, hV⟩ := exists_local_analytic_family hS X hφ exc_101
  have hpos : (0 : ℝ) < ‖v‖ + 1 := by positivity
  have hball : ∀ t ∈ ball t0 (r' / (‖v‖ + 1)), w + t • v ∈ ball (w + t0 • v) r' := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht ⊢
    rw [lt_div_iff₀ hpos] at ht
    have : w + t • v - (w + t0 • v) = (t - t0) • v := by rw [sub_smul]; abel
    rw [this, norm_smul]
    nlinarith [norm_nonneg (t - t0), norm_nonneg v]
  refine ⟨r' / (‖v‖ + 1), div_pos hr' hpos,
    (fun σ t => φ (X.pr (σ (w + t • v)).1)) '' 𝓑, hfin.image _, ?_, ?_⟩
  · rintro f ⟨σ, hσ, rfl⟩ t ht
    have h_mem_2308 : (w + t • v, σ (w + t • v)) ∈ S := (hB σ hσ).2 _ (hball t ht)
    have hpr := X.ana_103 _ h_mem_2308
    have h_loc_17868 : AnalyticAt ℂ (fun s : ℂ => w + s • v) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have h_loc_16077 : AnalyticAt ℂ σ (w + t • v) := (hB σ hσ).1 _ (hball t ht)
    have hτ : AnalyticAt ℂ (fun s : ℂ => X.pr (σ (w + s • v)).1) t :=
      AnalyticAt.comp (g := X.pr) (f := fun s : ℂ => (σ (w + s • v)).1) hpr.1
        (AnalyticAt.comp (g := Prod.fst) (f := fun s : ℂ => σ (w + s • v)) analyticAt_fst
          (AnalyticAt.comp (g := σ) (f := fun s : ℂ => w + s • v) h_loc_16077 h_loc_17868))
    refine ⟨?_, h_loc_22876.sub _ t hτ hpr.2, ?_⟩
    · exact AnalyticAt.comp (g := φ) (f := fun s : ℂ => X.pr (σ (w + s • v)).1) (h_loc_22876.ana_103 _ hpr.2)
        (hτ.restrictScalars (𝕜 := ℝ))
    · have hw : MvPolynomial.eval (w + t • v) h ≠ 0 := (hS.mem _ h_mem_2308).1
      exact (invariant_function_of_nonvanishing differential_extension_condition_holds hS eva_108 X hφ hw).2 _ ⟨_, h_mem_2308, rfl⟩
  · intro t ht
    have h0 := (invariant_function_of_nonvanishing differential_extension_condition_holds hS eva_108 X hφ exc_101).1
    rw [hV _ (mem_ball_self hr')] at h0
    obtain ⟨h_loc_2974, h_le_6533, -⟩ := h0
    have hw : MvPolynomial.eval (w + t • v) h ≠ 0 :=
      (hS.mem _ ((hB h_loc_2974 h_le_6533).2 _ (hball t ht))).1
    have hm := (invariant_function_of_nonvanishing differential_extension_condition_holds hS eva_108 X hφ hw).1
    rw [hV _ (hball t ht)] at hm
    obtain ⟨σ, hσ, h_loc_19962⟩ := hm
    exact ⟨_, ⟨σ, hσ, rfl⟩, h_loc_19962⟩

private theorem equivariant_punctured_disc_estimate (analytic_family_condition_11 : log_growth_on_upper_strip) (hS : InvariantPrincipalOpenData h S Γ) (X : EquivariantAnalyticProjection S Γ g') {φ : invariant_forms_submodule g' → ℝ}
    (h_loc_22876 : AnalyticPlurisubharmonicFunction φ) (hφ : ∀ γ : Γ, ∀ v ∈ weight_submonoid g', φ (act_on_analytic_coordinates (X.π γ) v) = φ v) (F : ℂ → d → ℂ)
    (hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ Real.exp (-(2 * Real.pi)) →
      ∀ x ∈ projection_values X φ (F z), x ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := by
  classical
  set f : ℂ → d → ℂ := fun u => F (cexp (2 * Real.pi * I * u)) with h_arg_5757
  have hnorm : ∀ u : ℂ, ‖cexp (2 * Real.pi * I * u)‖ = Real.exp (-(2 * Real.pi * u.im)) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have combine_arithmetic_bounds : ∀ u ∈ matrix_point_compatibility, 0 < ‖cexp (2 * Real.pi * I * u)‖ ∧ ‖cexp (2 * Real.pi * I * u)‖ < 1 := by
    intro u hu
    have hu' : 0 < u.im := hu
    rw [hnorm]
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    have := Real.pi_pos
    nlinarith
  have hopen : IsOpen matrix_point_compatibility := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ f matrix_point_compatibility := by
    intro u hu
    obtain ⟨h0, h1⟩ := combine_arithmetic_bounds u hu
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : DifferentiableAt ℂ (fun u : ℂ => cexp (2 * Real.pi * I * u)) u :=
      ((differentiableAt_id.const_mul (2 * Real.pi * I)).cexp)
    exact ((hF _ h0 h1).1.comp u parabolic_lie_automorphism_exp_of_nilpotent_ad).differentiableWithinAt
  have h_analytic_41 : AnalyticOnNhd ℂ f matrix_point_compatibility := hdiff.analyticOnNhd hopen
  have hfne : ∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (f u) h ≠ 0 := fun u hu =>
    (hF _ (combine_arithmetic_bounds u hu).1 (combine_arithmetic_bounds u hu).2).2
  obtain ⟨C, hC⟩ := analytic_family_condition_11 g d e h S Γ hS g' X φ h_loc_22876 hφ f h_analytic_41 hfne
  refine ⟨|C|, abs_nonneg C, fun z h_loc_8439 coordinate_height_bound_one x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hx
  have hpi := Real.pi_pos
  have hz : z ≠ 0 := norm_pos_iff.mp h_loc_8439
  have exh_100 : Real.log ‖z‖ ≤ -(2 * Real.pi) := (Real.log_le_iff_le_exp h_loc_8439).mpr coordinate_height_bound_one
  set u : ℂ := ⟨Complex.arg z / (2 * Real.pi), -Real.log ‖z‖ / (2 * Real.pi)⟩ with hu
  have h_loc_5603 : cexp (2 * Real.pi * I * u) = z := by
    have : 2 * Real.pi * I * u = Complex.log z := by
      apply Complex.ext
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_re]
        field_simp
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_im]
        field_simp
    rw [this, Complex.exp_log hz]
  have hfu : f u = F z := by simp only [h_arg_5757, h_loc_5603]
  have twisted_real_part_cosine_bound : |u.re| ≤ 1 := by
    have ha := Complex.abs_arg_le_pi z
    simp only [hu]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_one (by positivity)]
    linarith
  have has_fderiv_at_im_of_has_deriv_at : 1 ≤ u.im := by
    simp only [hu]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb := hC u twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at q (by rw [hfu]; exact hq)
  have hl : 0 ≤ Real.log u.im := Real.log_nonneg has_fderiv_at_im_of_has_deriv_at
  have hui : u.im = -Real.log ‖z‖ / (2 * Real.pi) := rfl
  rw [hui] at hb hl
  calc φ (X.pr q.1) ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := hb
    _ ≤ |C| + |C| * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) :=
      add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) hl)

private theorem eventually_log_shift_le_linear (C k : ℝ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ L in atTop, M ≤ L ∧ C + C * Real.log ((L + k) / (2 * Real.pi)) ≤ ε * L := by
  have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc : 0 < ε / (2 * (|C| + 1)) := by positivity
  have exh_100 := Real.isLittleO_log_id_atTop.bound hc
  filter_upwards [exh_100, eventually_ge_atTop M, eventually_ge_atTop (2 * |C| / ε),
    eventually_ge_atTop (|k| / (2 * Real.pi - 1)), eventually_ge_atTop (2 * Real.pi + |k|)]
    with L hL hM hC val_151 valuation_condition_of_analytic_hypotheses
  refine ⟨hM, ?_⟩
  have hk := le_abs_self k
  have hk' := neg_abs_le k
  have h_loc_11313 : 0 < L := by linarith [abs_nonneg k]
  have hy1 : 1 ≤ (L + k) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h_loc_5511 : |k| ≤ L * (2 * Real.pi - 1) := (div_le_iff₀ (by linarith)).mp val_151
  have hyL : (L + k) / (2 * Real.pi) ≤ L := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hlo_200 : 0 ≤ Real.log ((L + k) / (2 * Real.pi)) := Real.log_nonneg hy1
  have h_loc_18130 : Real.log ((L + k) / (2 * Real.pi)) ≤ Real.log L := Real.log_le_log (by linarith) hyL
  have hL' : Real.log L ≤ ε / (2 * (|C| + 1)) * L := by
    have := le_abs_self (Real.log L)
    simp only [Real.norm_eq_abs, id, abs_of_pos h_loc_11313] at hL
    linarith
  have hC' : 2 * |C| ≤ ε * L := by
    have := (div_le_iff₀ hε).mp hC; linarith
  have h_loc_19293 : |C| * (ε / (2 * (|C| + 1)) * L) ≤ ε * L / 2 := by
    have h1 : |C| / (|C| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : |C| * (ε / (2 * (|C| + 1)) * L) = |C| / (|C| + 1) * (ε * L / 2) := by
      field_simp
    rw [h2]; exact mul_le_of_le_one_left (by positivity) h1
  calc C + C * Real.log ((L + k) / (2 * Real.pi))
      ≤ |C| + |C| * Real.log ((L + k) / (2 * Real.pi)) :=
        add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) hlo_200)
    _ ≤ |C| + |C| * (ε / (2 * (|C| + 1)) * L) := by
        gcongr; exact h_loc_18130.trans hL'
    _ ≤ ε * L := by linarith

private theorem invariant_function_line_restriction (differential_extension_condition_holds : differential_extension_condition_2) (analytic_family_condition_11 : log_growth_on_upper_strip) (hS : InvariantPrincipalOpenData h S Γ) (eva_108 : S.Nonempty)
    (X : EquivariantAnalyticProjection S Γ g') {φ : invariant_forms_submodule g' → ℝ} (h_loc_22876 : AnalyticPlurisubharmonicFunction φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ weight_submonoid g', φ (act_on_analytic_coordinates (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (int_109 : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {a : ℂ} {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] a, projected_form_value X φ (w + t • (w' - w)) ≤ ε * -Real.log ‖t - a‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (Z.erase a).finite_toSet.isClosed.isOpen_compl a (by simp)
  have hoff : ∀ t : ℂ, t ≠ a → dist t a < r →
      MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t global_bound_of_local_estimates hdist h0
    have := hball (mem_ball.mpr hdist)
    exact this (by simpa [Finset.mem_erase, global_bound_of_local_estimates] using (int_109 t).2 h0)
  set F : ℂ → d → ℂ := fun z => w + (a + (r : ℂ) * z) • (w' - w) with h_loc_13165
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z h_loc_8439 coordinate_height_bound_one
    refine ⟨by fun_prop, hoff _ ?_ ?_⟩
    · intro he
      have : (r : ℂ) * z = 0 := by linear_combination he
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hr.ne' (by exact_mod_cast h1)
      · exact h_loc_8439.ne' (by simp [h1])
    · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
      nlinarith
  obtain ⟨C, -, hC⟩ := equivariant_punctured_disc_estimate analytic_family_condition_11 hS X h_loc_22876 hφ F hF
  have hlim : Tendsto (fun t : ℂ => -Real.log ‖t - a‖) (𝓝[≠] a) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a))
  filter_upwards [hlim.eventually (eventually_log_shift_le_linear C (Real.log r) hε (2 * Real.pi - Real.log r)),
    self_mem_nhdsWithin] with t ⟨hM, hbound⟩ global_bound_of_local_estimates
  have h_ne_zero_172 : t - a ≠ 0 := sub_ne_zero.mpr global_bound_of_local_estimates
  have hn : 0 < ‖t - a‖ := norm_pos_iff.mpr h_ne_zero_172
  set z : ℂ := (t - a) / (r : ℂ) with h_arg_1171
  have h_loc_1135 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h_loc_4150 : F z = w + t • (w' - w) := by
    simp only [h_loc_13165, h_arg_1171]; congr 2; field_simp; ring
  have hme_111 : ‖z‖ = ‖t - a‖ / r := by
    rw [h_arg_1171, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have h_loc_8439 : 0 < ‖z‖ := by rw [hme_111]; positivity
  have h_loc_12021 : -Real.log ‖z‖ = -Real.log ‖t - a‖ + Real.log r := by
    rw [hme_111, Real.log_div hn.ne' hr.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp h_loc_8439]; linarith
  have coordinate_height_bound_one : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have h_loc_7145 := (hF z h_loc_8439 coordinate_height_bound_one).2
  rw [h_loc_4150] at h_loc_7145
  have hmem := (invariant_function_of_nonvanishing differential_extension_condition_holds hS eva_108 X hφ h_loc_7145).1
  rw [← h_loc_4150] at hmem
  have := hC z h_loc_8439 hzs _ hmem
  rw [h_loc_4150, h_loc_12021] at this
  linarith

private theorem invariant_function_line_comparison (differential_extension_condition_holds : differential_extension_condition_2) (analytic_family_condition_11 : log_growth_on_upper_strip) (hS : InvariantPrincipalOpenData h S Γ) (eva_108 : S.Nonempty)
    (X : EquivariantAnalyticProjection S Γ g') {φ : invariant_forms_submodule g' → ℝ} (h_loc_22876 : AnalyticPlurisubharmonicFunction φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ weight_submonoid g', φ (act_on_analytic_coordinates (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (int_109 : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Bornology.cobounded ℂ, projected_form_value X φ (w + t • (w' - w)) ≤ ε * Real.log ‖t‖ := by
  obtain ⟨R, hR, h_loc_19010⟩ := (Z.finite_toSet.isBounded).exists_pos_norm_lt
  have hoff : ∀ t : ℂ, R < ‖t‖ → MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t ht h0
    exact absurd (h_loc_19010 t ((int_109 t).2 h0)) (not_lt.mpr ht.le)
  set F : ℂ → d → ℂ := fun z => w + ((R : ℂ) / z) • (w' - w) with h_loc_13165
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z h_loc_8439 coordinate_height_bound_one
    have hz : z ≠ 0 := norm_pos_iff.mp h_loc_8439
    refine ⟨?_, hoff _ ?_⟩
    · exact (((differentiableAt_const _).div differentiableAt_id hz).smul_const _).const_add _
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, lt_div_iff₀ h_loc_8439]
      nlinarith
  obtain ⟨C, -, hC⟩ := equivariant_punctured_disc_estimate analytic_family_condition_11 hS X h_loc_22876 hφ F hF
  have hlim : Tendsto (fun t : ℂ => Real.log ‖t‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop
  filter_upwards [hlim.eventually (eventually_log_shift_le_linear C (-Real.log R) hε (2 * Real.pi + Real.log R)),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with t ⟨hM, hbound⟩ mem_base_of_mem_dvr_localizations
  have hn : 0 < ‖t‖ := by linarith
  have exc_101 : t ≠ 0 := norm_pos_iff.mp hn
  set z : ℂ := (R : ℂ) / t with h_arg_1171
  have h_mem_2328 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have h_loc_4150 : F z = w + t • (w' - w) := by
    simp only [h_loc_13165, h_arg_1171]; congr 2; field_simp
  have hme_111 : ‖z‖ = R / ‖t‖ := by
    rw [h_arg_1171, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have h_loc_8439 : 0 < ‖z‖ := by rw [hme_111]; positivity
  have h_loc_12021 : -Real.log ‖z‖ = Real.log ‖t‖ + -Real.log R := by
    rw [hme_111, Real.log_div hR.ne' hn.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp h_loc_8439]; linarith
  have coordinate_height_bound_one : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have h_loc_7145 := (hF z h_loc_8439 coordinate_height_bound_one).2
  rw [h_loc_4150] at h_loc_7145
  have hmem := (invariant_function_of_nonvanishing differential_extension_condition_holds hS eva_108 X hφ h_loc_7145).1
  rw [← h_loc_4150] at hmem
  have := hC z h_loc_8439 hzs _ hmem
  rw [h_loc_4150, h_loc_12021] at this
  linarith

private theorem invariant_function_descent (differential_extension_condition_holds : differential_extension_condition_2) (mul_106 : projective_image_homogenization_principle) (analytic_family_condition_11 : log_growth_on_upper_strip) (hS : InvariantPrincipalOpenData h S Γ)
    (eva_108 : S.Nonempty) (X : EquivariantAnalyticProjection S Γ g') {φ : invariant_forms_submodule g' → ℝ} (h_loc_22876 : AnalyticPlurisubharmonicFunction φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ weight_submonoid g', φ (act_on_analytic_coordinates (X.π γ) v) = φ v) {w w' : d → ℂ}
    (hw : MvPolynomial.eval w h ≠ 0) (hw' : MvPolynomial.eval w' h ≠ 0) :
    projected_form_value X φ w = projected_form_value X φ w' := by
  obtain ⟨Z, int_109⟩ := finite_zeros_on_affine_line_1 w' hw
  have key := mul_106 Z (fun t => projected_form_value X φ (w + t • (w' - w)))
    (fun t0 exc_101 => differentiable_derivation_coordinates differential_extension_condition_holds hS eva_108 X h_loc_22876 hφ w w' (mt (int_109 t0).2 exc_101))
    (fun _ _ _ hε => invariant_function_line_restriction differential_extension_condition_holds analytic_family_condition_11 hS eva_108 X h_loc_22876 hφ w w' Z int_109 hε)
    (fun ε hε => invariant_function_line_comparison differential_extension_condition_holds analytic_family_condition_11 hS eva_108 X h_loc_22876 hφ w w' Z int_109 hε)
    0 (fun h0 => hw (by simpa using (int_109 0).1 h0)) 1 (fun h1 => hw' (by simpa using (int_109 1).1 h1))
  simpa using key

end h_arg_4424

theorem analytic_derivative_continuity : analytic_neighborhood_of_height_bound := by
  intro differential_extension_condition_holds mul_106 analytic_family_condition_11 g d e _ _ h S Γ hS eva_108 g' X φ h_loc_22876 hφ
  by_cases hex : ∃ wei_121, MvPolynomial.eval wei_121 h ≠ 0
  · obtain ⟨wei_121, hw0⟩ := hex
    refine ⟨projected_form_value X φ wei_121, fun w hw => ?_⟩
    obtain ⟨⟨q, hq, hqv⟩, -⟩ := invariant_function_of_nonvanishing differential_extension_condition_holds hS eva_108 X hφ hw
    exact ⟨q, hq, hqv.trans (invariant_function_descent differential_extension_condition_holds mul_106 analytic_family_condition_11 hS eva_108 X h_loc_22876 hφ hw hw0)⟩
  · exact ⟨0, fun w hw => absurd ⟨w, hw⟩ hex⟩

end SiegelGeometry.holds_for_admissible_forms
