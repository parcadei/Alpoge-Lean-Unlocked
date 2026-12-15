module
public import P.LaurentMultipleXTaylorRealization_M73945
public import P.AnalyticFixedPointRelation_M07475
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace Corollaries_1

open PowerSeries Complex Filter Topology
open scoped MatrixGroups ModularForm

private noncomputable def weight_twelve_form_2 (z : ℂ) : ℂ :=
  ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 - ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2

private lemma analytic_at_of_im_pos {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma modular_mobius_transform {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
    (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    f (UpperHalfPlane.ofComplex (mobius_transform a b c d z)) =
      (c * z + d) ^ k * f (UpperHalfPlane.ofComplex z) := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of, h]⟩
  let w : UpperHalfPlane := ⟨z, hz⟩
  have hγ : ((γ • w : UpperHalfPlane) : ℂ) = mobius_transform a b c d z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, w, mobius_transform]
  have h1 : UpperHalfPlane.ofComplex (mobius_transform a b c d z) = γ • w := by
    rw [← hγ]; exact UpperHalfPlane.ofComplex_apply _
  have h2 : UpperHalfPlane.ofComplex z = w := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [h1, h2, ModularGroup.sl_moeb,
    SlashInvariantForm.slash_action_eqn' f (⟨γ, rfl⟩ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ) w, ← zpow_natCast]
  congr 2

private lemma weight_twelve_form_ne_zero (z : ℂ) : weight_twelve_form_2 z ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [weight_twelve_form_2] at h
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma analytic_weight_twelve_form {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ weight_twelve_form_2 z :=
  ((analytic_at_of_im_pos ModularForm.E₄ hz).pow 3).sub
    ((analytic_at_of_im_pos ModularForm.E₆ hz).pow 2)

private lemma weight_twelve_mobius {a b c d : ℤ} (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    weight_twelve_form_2 (mobius_transform a b c d z) = (c * z + d) ^ 12 * weight_twelve_form_2 z := by
  simp only [weight_twelve_form_2]
  rw [modular_mobius_transform (k := 4) ModularForm.E₄ h hz,
    modular_mobius_transform (k := 6) ModularForm.E₆ h hz]
  ring

private lemma exists_analytic_root {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

private lemma locally_constant_of_pow_eq_one {q : ℂ → ℂ} {z₀ : ℂ} (hq : ContinuousAt q z₀) {n : ℕ}
    (hn : n ≠ 0) (h1 : ∀ᶠ z in 𝓝 z₀, q z ^ n = 1) : ∀ᶠ z in 𝓝 z₀, q z = q z₀ := by
  have hfin : ({x : ℂ | x ^ n = 1} \ {q z₀}).Finite := by
    refine Set.Finite.subset (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet ?_
    intro x hx
    simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using hx.1
  have hopen : IsOpen ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := hfin.isClosed.isOpen_compl
  have hmem : q z₀ ∈ ({x : ℂ | x ^ n = 1} \ {q z₀})ᶜ := by simp
  filter_upwards [hq.preimage_mem_nhds (hopen.mem_nhds hmem), h1] with z hz coordinate_height_bound_one
  by_contra eva_108
  exact hz ⟨coordinate_height_bound_one, eva_108⟩

private lemma mobius_analytic_at {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (mobius_transform a b c d) τ := by
  unfold mobius_transform
  fun_prop (disch := exact h)

private lemma eisenstein_six_deriv_ne_zero {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₆ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₆ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₆ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.pow_apply, smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have h4 : ModularForm.E₄ (⟨z, hz⟩ : UpperHalfPlane) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination 2 * hD)
  apply weight_twelve_form_ne_zero z
  rw [weight_twelve_form_2, hz', h4, h]
  ring

private lemma eisenstein_four_deriv_ne_zero {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₄ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₄ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₄ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have abv_100 : ModularForm.E₆ (⟨z, hz⟩ : UpperHalfPlane) = 0 := by linear_combination 3 * hD
  apply weight_twelve_form_ne_zero z
  rw [weight_twelve_form_2, hz', abv_100, h]
  ring

private lemma modular_form_stabilizer_constraint {k e : ℕ} (f : ModularForm 𝒮ℒ k) (he : e ≠ 0)
    (pullback_vector_eq : k * e = 12) {τ₀ : ℂ} {d₀ : ℤ} (h_loc_6163 : 0 < τ₀.im)
    (hR : mobius_transform 0 (-1) 1 d₀ τ₀ = τ₀) (eq_zero_of_rat_mul_integral : f (UpperHalfPlane.ofComplex τ₀) = 0)
    (hf1 : deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      (∀ᶠ τ in 𝓝 τ₀, g (mobius_transform 0 (-1) 1 d₀ τ) = (τ₀ + d₀) ^ k * g τ) ∧
      ∀ τ, g τ ^ e = 1728 * f (UpperHalfPlane.ofComplex τ) ^ e / weight_twelve_form_2 τ := by
  have hF : AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ :=
    analytic_at_of_im_pos f h_loc_6163
  have hH := analytic_weight_twelve_form h_loc_6163
  obtain ⟨s, hs, hsn⟩ := exists_analytic_root (h := fun z ↦ 1728 / weight_twelve_form_2 z)
    (analyticAt_const.div hH (weight_twelve_form_ne_zero τ₀))
    (div_ne_zero (by norm_num) (weight_twelve_form_ne_zero τ₀)) he
  have hs0 : ∀ z, s z ≠ 0 := fun z h0 ↦ by
    have := hsn z
    rw [h0, zero_pow he] at this
    exact div_ne_zero (by norm_num) (weight_twelve_form_ne_zero z) this.symm
  have hden : τ₀ + d₀ ≠ 0 := by
    intro h0
    have : mobius_transform 0 (-1) 1 d₀ τ₀ = 0 := by simp [mobius_transform, h0]
    rw [hR] at this
    rw [this] at h_loc_6163
    simp at h_loc_6163
  have h_analytic_28 : AnalyticAt ℂ (mobius_transform 0 (-1) 1 d₀) τ₀ := mobius_analytic_at (by simpa using hden)
  refine ⟨fun z ↦ f (UpperHalfPlane.ofComplex z) * s z, hF.mul hs, by simp [eq_zero_of_rat_mul_integral], ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun z ↦ f (UpperHalfPlane.ofComplex z) * s z)
        (deriv (fun w ↦ f (UpperHalfPlane.ofComplex w)) τ₀ * s τ₀ +
          f (UpperHalfPlane.ofComplex τ₀) * deriv s τ₀) τ₀ :=
      hF.differentiableAt.hasDerivAt.mul hs.differentiableAt.hasDerivAt
    rw [hd.deriv, eq_zero_of_rat_mul_integral, zero_mul, add_zero]
    exact mul_ne_zero hf1 (hs0 τ₀)
  · have h_le_7125 : ContinuousAt (mobius_transform 0 (-1) 1 d₀) τ₀ := h_analytic_28.continuousAt
    have has_fderiv_at_im_of_has_deriv_at : ∀ᶠ τ in 𝓝 τ₀, 0 < τ.im := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds h_loc_6163
    have hcont : ContinuousAt (fun τ : ℂ ↦ τ + (d₀ : ℂ)) τ₀ := by fun_prop
    have eva_108 : ∀ᶠ τ in 𝓝 τ₀, τ + (d₀ : ℂ) ≠ 0 := hcont.eventually_ne hden
    let q : ℂ → ℂ := fun τ ↦ s (mobius_transform 0 (-1) 1 d₀ τ) * (τ + (d₀ : ℂ)) ^ k / s τ
    have hqc : ContinuousAt q τ₀ :=
      ((hs.continuousAt.comp_of_eq h_le_7125 hR).mul (hcont.pow k)).div hs.continuousAt (hs0 τ₀)
    have tangent_size_one_of_height_axioms : ∀ᶠ τ in 𝓝 τ₀, q τ ^ e = 1 := by
      filter_upwards [has_fderiv_at_im_of_has_deriv_at, eva_108] with τ hτ h_diff_5
      simp only [q]
      rw [div_pow, mul_pow, hsn, hsn, ← pow_mul, pullback_vector_eq, weight_twelve_mobius (by norm_num) hτ]
      have h1 := weight_twelve_form_ne_zero τ
      push_cast
      field_simp
    have tan_101 : q τ₀ = (τ₀ + d₀) ^ k := by
      simp only [q, hR]
      rw [mul_div_cancel_left₀ _ (hs0 τ₀)]
    filter_upwards [locally_constant_of_pow_eq_one hqc he tangent_size_one_of_height_axioms, has_fderiv_at_im_of_has_deriv_at] with τ hq hτ
    rw [tan_101] at hq
    simp only [q] at hq
    rw [div_eq_iff (hs0 τ)] at hq
    rw [modular_mobius_transform f (by norm_num) hτ]
    push_cast
    linear_combination f (UpperHalfPlane.ofComplex τ) * hq
  · intro τ
    simp only
    rw [mul_pow, hsn]
    ring

private noncomputable def analytic_basepoint : ℂ := cexp (2 * Real.pi * I / 3)

private lemma primitive_cube_root : IsPrimitiveRoot analytic_basepoint 3 := by
  simpa [analytic_basepoint] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

private lemma cube_root_quadratic : analytic_basepoint ^ 2 + analytic_basepoint + 1 = 0 := by
  have := primitive_cube_root.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at this
  linear_combination this

private lemma cube_root_im_pos : 0 < analytic_basepoint.im := by
  have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [analytic_basepoint, this, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private lemma exists_analytic_fixed_point_parameter {τ₀ : ℂ}
    (h : τ₀ = I ∨ τ₀ = cexp (2 * Real.pi * I / 3)) :
    ∃ (g : ℂ → ℂ) (ζ : ℂ) (e : ℕ) (d₀ : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧ mobius_transform 0 (-1) 1 d₀ τ₀ = τ₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, g (mobius_transform 0 (-1) 1 d₀ τ) = ζ * g τ) ∧
      ∀ᶠ τ in 𝓝 τ₀, complex_analytic_factor τ = complex_analytic_factor τ₀ + g τ ^ e := by
  rcases h with rfl | h
  · have hIm : (0 : ℝ) < I.im := by simp
    have hR : mobius_transform 0 (-1) 1 0 I   = I := by simp [mobius_transform, Complex.div_I]
    have abv_100 : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := modular_mobius_transform              (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have h_loc_10120 : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [h_loc_10120] at h
      linear_combination h / 2
    obtain ⟨g, hg, hg0, hg1, h_loc_23712, h_ne_zero_181⟩ := modular_form_stabilizer_constraint (k := 6) (e := 2)
      ModularForm.E₆ (by norm_num) (by norm_num) hIm hR abv_100 (eisenstein_six_deriv_ne_zero hIm abv_100)
    have blo_104 : ∀ τ, complex_analytic_factor τ = 1728 + g τ ^ 2 := by
      intro τ
      rw [h_ne_zero_181 τ, complex_analytic_factor]
      have h0 := weight_twelve_form_ne_zero τ
      simp only [weight_twelve_form_2] at h0 ⊢
      field_simp
      ring
    refine ⟨g, -1, 2, 0, by norm_num, IsPrimitiveRoot.neg_one 0 (by norm_num), hg, hg0, hg1, hR,
      ?_, ?_⟩
    · filter_upwards [h_loc_23712] with τ h
      rw [h]
      congr 1
      push_cast
      rw [show (I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
      norm_num
    · filter_upwards with τ
      rw [blo_104 τ, blo_104 I, hg0]
      ring
  · set ρ : ℂ := analytic_basepoint with h_arg_4263
    have h_loc_14146 : τ₀ = ρ := h
    subst h_loc_14146
    have hρ : ρ ^ 2 + ρ + 1 = 0 := cube_root_quadratic
    have h_le_5372 : ρ ^ 3 = 1 := primitive_cube_root.pow_eq_one
    have hIm : 0 < ρ.im := cube_root_im_pos
    have h_le_5827 : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : mobius_transform 0 (-1) 1 1 ρ = ρ := by
      rw [mobius_transform, div_eq_iff (by push_cast; simpa using h_le_5827)]
      push_cast
      linear_combination -hρ
    have hζ : (ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
      push_cast
      rw [show ρ + 1 = -ρ ^ 2 by linear_combination hρ]
      linear_combination (ρ ^ 5 + ρ ^ 2) * h_le_5372
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 :=
      primitive_cube_root.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := modular_mobius_transform (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by rw [← hζ]; push_cast; ring
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    obtain ⟨g, hg, hg0, hg1, h_loc_23712, h_ne_zero_181⟩ := modular_form_stabilizer_constraint (k := 4) (e := 3)
      ModularForm.E₄ (by norm_num) (by norm_num) hIm hR h4 (eisenstein_four_deriv_ne_zero hIm h4)
    have blo_104 : ∀ τ, complex_analytic_factor τ = g τ ^ 3 := by
      intro τ
      rw [h_ne_zero_181 τ, complex_analytic_factor]
      simp only [weight_twelve_form_2]
    refine ⟨g, ρ ^ 2, 3, 1, by norm_num, hprim, hg, hg0, hg1, hR, ?_, ?_⟩
    · filter_upwards [h_loc_23712] with τ h
      rw [h, hζ]
    · filter_upwards with τ
      rw [blo_104 τ, blo_104 ρ, hg0]
      ring

private lemma common_denominator_nonzero {a b c d : ℤ} (dif_105 : 0 < a * d - b * c) {τ : ℂ} (hτ : 0 < τ.im) :
    (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have has_fderiv_at_im_of_has_deriv_at : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp has_fderiv_at_im_of_has_deriv_at).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by simpa using h
  subst hd
  simp at dif_105

private lemma mobius_transform_comp_1 {a b c d a' b' c' d' : ℤ} {τ : ℂ} (h1 : (c' : ℂ) * τ + d' ≠ 0) :
    mobius_transform a b c d (mobius_transform a' b' c' d' τ) =
      mobius_transform (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') τ := by
  simp only [mobius_transform]
  push_cast
  have e1 : (a : ℂ) * ((a' * τ + b') / (c' * τ + d')) + b =
      ((a * a' + b * c') * τ + (a * b' + b * d')) / (c' * τ + d') := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  have e2 : (c : ℂ) * ((a' * τ + b') / (c' * τ + d')) + d =
      ((c * a' + d * c') * τ + (c * b' + d * d')) / (c' * τ + d') := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  rw [e1, e2, div_div_div_cancel_right₀ h1]

private lemma fixed_point_quadratic_equation {a b c d : ℤ} {τ : ℂ} (h : (c : ℂ) * τ + d ≠ 0)
    (hfix : mobius_transform a b c d τ = τ) : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0 := by
  rw [mobius_transform, div_eq_iff h] at hfix
  linear_combination -hfix

private lemma integer_relation_nonreal_trivial {x y : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0) (h : (x : ℂ) * τ - y = 0) :
    x = 0 ∧ y = 0 := by
  have has_fderiv_at_im_of_has_deriv_at : (x : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hx : x = 0 := by exact_mod_cast (mul_eq_zero.mp has_fderiv_at_im_of_has_deriv_at).resolve_right hτ
  subst hx
  refine ⟨rfl, ?_⟩
  have : ((y : ℤ) : ℂ) = 0 := by simpa using h
  exact_mod_cast this

private lemma quadratic_relations_proportional {a b c d a' b' c' d' : ℤ} {τ : ℂ} (hτ : τ.im ≠ 0)
    (h : (c : ℂ) * τ ^ 2 + (d - a) * τ - b = 0)
    (h' : (c' : ℂ) * τ ^ 2 + (d' - a') * τ - b' = 0) :
    b * c' = b' * c ∧ c' * (d - a) = c * (d' - a') ∧ b' * (d - a) = b * (d' - a') := by
  obtain ⟨hx, hy⟩ := integer_relation_nonreal_trivial (x := c' * (d - a) - c * (d' - a')) (y := c' * b - c * b')
    hτ (by push_cast; linear_combination c' * h - c * h')
  have hx' : ((c' * (d - a) - c * (d' - a') : ℤ) : ℂ) = 0 := by exact_mod_cast hx
  push_cast at hx'
  have hz : ((b' * (d - a) - b * (d' - a') : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (d' - a') * h - (d - a) * h' + τ ^ 2 * hx'
  have hz' : b' * (d - a) - b * (d' - a') = 0 := by exact_mod_cast hz
  refine ⟨by linear_combination hy, by linear_combination hx, by linear_combination hz'⟩

private lemma mobius_commute_near_fixed_point {a b c d d₀ : ℤ} {τ₀ : ℂ} (h_loc_6163 : 0 < τ₀.im)
    (dif_105 : 0 < a * d - b * c) (hfix : mobius_transform a b c d τ₀ = τ₀)
    (hR : mobius_transform 0 (-1) 1 d₀ τ₀ = τ₀) :
    ∀ᶠ τ in 𝓝 τ₀, mobius_transform 0 (-1) 1 d₀ (mobius_transform a b c d τ) =
      mobius_transform a b c d (mobius_transform 0 (-1) 1 d₀ τ) := by
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have e1 := fixed_point_quadratic_equation (common_denominator_nonzero dif_105 h_loc_6163) hfix
  have e2 := fixed_point_quadratic_equation (common_denominator_nonzero hR1 h_loc_6163) hR
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := quadratic_relations_proportional h_loc_6163.ne' e1 e2
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds h_loc_6163] with τ hτ
  have hτ' : 0 < τ.im := hτ
  rw [mobius_transform_comp_1 (common_denominator_nonzero dif_105 hτ'), mobius_transform_comp_1 (common_denominator_nonzero hR1 hτ')]
  congr 1 <;> first | linear_combination shifted_commutator_sandwich_eq_zero | linear_combination -shifted_commutator_sandwich_eq_zero | linear_combination ad_mul_vec_eq_inclusion_mul_ad_mul_projection |
    linear_combination -mul_106

theorem complex_analytic_criterion : elliptic_uniformization_condition_1 := by
  intro j₀ τ₀ a b c d _ h_loc_6163 exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_15451 dif_105 hfix
  obtain ⟨g, ζ, e, d₀, he, hζ, hg, hg0, hg1, hR, h_loc_23712, h_le_8357⟩ := exists_analytic_fixed_point_parameter exists_ad_nilpotent_eigenvector_of_row_pairings
  have hR1 : (0 : ℤ) < 0 * d₀ - (-1) * 1 := by norm_num
  have h_loc_24733 : AnalyticAt ℂ (mobius_transform a b c d) τ₀ := mobius_analytic_at (common_denominator_nonzero dif_105 h_loc_6163)
  have h_analytic_28 : AnalyticAt ℂ (mobius_transform 0 (-1) 1 d₀) τ₀ :=
    mobius_analytic_at (common_denominator_nonzero hR1 h_loc_6163)
  obtain ⟨ψ, hψ, h_ne_zero_999, -, hrel⟩ := analytic_fixed_point_relation he hζ hg hg0 hg1 h_analytic_28 hR h_loc_24733 hfix
    h_loc_23712 (mobius_commute_near_fixed_point h_loc_6163 dif_105 hfix hR)
  have h_loc_6215 : Tendsto (mobius_transform a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    have h1 := h_loc_24733.continuousAt.tendsto
    rwa [hfix] at h1
  refine ⟨ψ, hψ, h_ne_zero_999, ?_, ?_⟩
  · filter_upwards [hrel, h_le_8357, h_loc_6215.eventually h_le_8357] with τ h1 h2 h3
    rw [h3, h2, h_loc_15451, add_sub_cancel_left, h1]
  · filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne (c := 0) hg1,
      nhdsWithin_le_nhds h_le_8357] with τ h1 h2
    rw [h2, h_loc_15451]
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by linear_combination h))

end Corollaries_1
