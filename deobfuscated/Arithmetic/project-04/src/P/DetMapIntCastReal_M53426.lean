module
public import P.GeneratedFunctionAlgebraMulSl_M71426
public import P.ModularKernelSwap_M73341
public import P.ExpNegPiDivPrimeLtOne_M03684
public import P.GeneratedFunctionAlgebraMulSl_M66296
import P.ExistsModularActionOfDiscriminantEq_M22939

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold Modular

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : residue_ring_mod_nat p}

private lemma det_map_int_cast_real (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  simpa using h

private lemma generated_function_algebra_mul_sl (g : SL(2, ℤ)) (hψ : ψ.det = t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
  rw [det_mul, det_map_int_cast_real, one_mul, hψ]

private lemma generated_algebra_of_transform (hψ : ψ.det = t) : ψ.adjugate.det = t := by
  rw [det_adjugate, hψ]
  simp

omit [Fact p.Prime] in
private lemma norm_q_param (τ : ℍ) : ‖qParam p τ‖ = Real.exp (-2 * π * τ.im / p) := by
  rw [norm_qParam, coe_im]

private lemma residue_kernel_ne_zero (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ : ℕ) {τ₁ τ₂ : ℍ}
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    residue_kernel_1 c ψ m₀ τ₁ τ₂ ≠ 0 := by
  unfold residue_kernel_1
  refine Finset.prod_ne_zero_iff.mpr fun a ha => Finset.prod_ne_zero_iff.mpr fun d hd =>
    Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (sub_ne_zero.mpr fun heq => ?_)
  have hn := congrArg norm heq
  rw [norm_mul, norm_pow, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
    norm_q_param, norm_q_param, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_eq_exp] at hn
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply h a d ha₁ ha₂ hd₁ hd₂
  field_simp at hn
  nlinarith [Real.pi_pos]

private lemma residue_modular_function_ne_zero (k : Fin 2) (ψ : residue_ring_mod_nat p) (τ : ℍ) : residue_modular_function k ψ τ ≠ 0 := by
  unfold residue_modular_function
  split_ifs <;> exact ModularForm.discriminant_ne_zero _

private lemma modular_kernel_ne_zero (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ N₀ : ℕ) {τ₁ τ₂ : ℍ}
    (hj : modular_discriminant τ₁ ≠ modular_discriminant τ₂)
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ ≠ 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : residue_kernel c ψ m₀ τ₁ τ₂ ≠ 0 := by
    unfold residue_kernel
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (qParam_ne_zero _))
      (zpow_ne_zero _ (qParam_ne_zero _))) (residue_kernel_ne_zero c ψ m₀ h)) (Complex.exp_ne_zero _)
  unfold two_variable_modular_kernel
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hS))
    (pow_ne_zero _ (div_ne_zero (mul_ne_zero (residue_modular_function_ne_zero _ _ _) (residue_modular_function_ne_zero _ _ _))
      (mul_ne_zero (ModularForm.discriminant_ne_zero _) (ModularForm.discriminant_ne_zero _)))))
    (zpow_ne_zero _ (sub_ne_zero.mpr hj))

private lemma mem_fundamental_interior_of_im_gt_one {τ : ℍ} (twisted_real_part_cosine_bound : |τ.re| < 1 / 2) (has_fderiv_at_im_of_has_deriv_at : 1 < τ.im) : τ ∈ 𝒟ᵒ := by
  refine ⟨?_, twisted_real_part_cosine_bound⟩
  rw [Complex.normSq_apply]
  have h0 : (τ : ℂ).im = τ.im := rfl
  rw [h0]
  nlinarith [mul_self_nonneg (τ : ℂ).re]

private lemma discriminant_ne_of_im_lt {w τ : ℍ} (hw : w ∈ 𝒟) (hτ : τ ∈ 𝒟ᵒ) (has_fderiv_at_im_of_has_deriv_at : w.im < τ.im) :
    modular_discriminant w ≠ modular_discriminant τ := by
  intro h
  obtain ⟨g, hg⟩ := exists_modular_action_of_discriminant_eq h.symm
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hτ (hg ▸ hw) with rfl | rfl
  · rw [one_smul] at hg
    rw [hg] at has_fderiv_at_im_of_has_deriv_at
    exact lt_irrefl _ has_fderiv_at_im_of_has_deriv_at
  · rw [ModularGroup.SL_neg_smul, one_smul] at hg
    rw [hg] at has_fderiv_at_im_of_has_deriv_at
    exact lt_irrefl _ has_fderiv_at_im_of_has_deriv_at

private lemma re_im_bounds_of_dist {z : ℂ} {M : ℝ} (h : dist z ((M + 1 : ℝ) * Complex.I) < 1 / 4) :
    |z.re| < 1 / 2 ∧ M < z.im := by
  rw [dist_eq_norm] at h
  have h1 := (Complex.abs_re_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
  rw [abs_lt] at h1 h2
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · linarith

private lemma eq_of_eq_on_high_strip {f g : ℍ → ℂ}
    (hf : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z | 0 < z.im})
    (hg : DifferentiableOn ℂ (fun z => g (ofComplex z)) {z | 0 < z.im}) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ τ : ℍ, |τ.re| < 1 / 2 → M < τ.im → f τ = g τ) (τ : ℍ) : f τ = g τ := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz₀ : ((M + 1 : ℝ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
    simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith
  have exi_115 : (fun z => f (ofComplex z)) =ᶠ[nhds ((M + 1 : ℝ) * Complex.I)]
      (fun z => g (ofComplex z)) := by
    filter_upwards [Metric.ball_mem_nhds ((M + 1 : ℝ) * Complex.I) (by norm_num : (0 : ℝ) < 1 / 4)]
      with z hz
    obtain ⟨twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at⟩ := re_im_bounds_of_dist hz
    have h_loc_8439 : 0 < z.im := by linarith
    rw [ofComplex_apply_of_im_pos h_loc_8439]
    exact h _ twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  have heq := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU)
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ exi_115
  have h' := heq (show (τ : ℂ) ∈ {z : ℂ | 0 < z.im} from τ.im_pos)
  simpa only [ofComplex_apply] using h'

private def residue_matrix (p : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (p : ℤ), 1], by simp [det_fin_two]⟩

private lemma residue_matrix_mod_eq_one : (residue_matrix p).1.map ((↑) : ℤ → ZMod p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [residue_matrix]

private lemma residue_matrix_im_lt (τ : ℍ) (h : 1 < τ.im) :
    (residue_matrix p • τ).im < τ.im := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp only [residue_matrix, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, Int.cast_natCast, Int.cast_one, Complex.normSq_apply, Complex.add_re,
    Complex.mul_re, Complex.natCast_re, coe_re, Complex.natCast_im, coe_im, zero_mul, sub_zero,
    Complex.one_re, Complex.add_im, Complex.mul_im, add_zero, Complex.one_im]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h2 : τ.im * τ.im ≤ p * τ.im * (p * τ.im) := by
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hp1 hp1 zero_le_one (by linarith))
      (mul_pos τ.im_pos τ.im_pos).le]
  have hD : 1 < (p * τ.re + 1) * (p * τ.re + 1) + p * τ.im * (p * τ.im) := by
    nlinarith [mul_self_nonneg ((p : ℝ) * τ.re + 1)]
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma modular_expansion_residue_identity (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (ht : t ≠ 0) (hψ : ψ.det = t) (g : SL(2, ℤ)) {A r n : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → prime_complex_subring p} {m : residue_ring_mod_nat p → Fin r → Fin r → prime_complex_subring p}
    {R : residue_ring_mod_nat p → ℍ → ℍ → ℂ} (hn : 0 < n) (hb : ∀ i, fourier_expansion_condition p A (b i) fun k => β i k)
    (hR : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂)
    (h_le_4758 : ∀ ψ : residue_ring_mod_nat p, ψ.det = t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im →
      modular_discriminant τ₁ ≠ modular_discriminant τ₂ → R ψ τ₁ τ₂ = two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂) :
    paired_residue_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = paired_residue_value c ψ m₀ N₀ := by
  have form_nonneg_of_mem : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_loc_22674 : ∀ φ τ₁ τ₂, φ.det = t →
      R φ τ₁ τ₂ = (n : ℂ)⁻¹ * ∑ i, ∑ i', (m φ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    intro φ τ₁ τ₂ hφ
    rw [← hR φ τ₁ τ₂ hφ, inv_mul_cancel_left₀ form_nonneg_of_mem]
  have h_loc_15673 : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
    fun i => mdifferentiable_iff.mp (hb i).1
  have hL : ∀ φ, φ.det = t → ∀ τ₂,
      DifferentiableOn ℂ (fun z => R φ (ofComplex z) τ₂) {z | 0 < z.im} := by
    intro φ hφ τ₂
    simp_rw [h_loc_22674 _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => ((h_loc_15673 i).const_mul _).mul_const _) _
  have h_loc_7742 : ∀ φ, φ.det = t → ∀ τ₁,
      DifferentiableOn ℂ (fun z => R φ τ₁ (ofComplex z)) {z | 0 < z.im} := by
    intro φ hφ τ₁
    simp_rw [h_loc_22674 _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => (h_loc_15673 i').const_mul _) _
  have hinv : ∀ φ, φ.det = t → ∀ τ₁ τ₂, R φ (residue_matrix p • τ₁) τ₂ = R φ τ₁ τ₂ := by
    intro φ hφ τ₁
    obtain ⟨C, hC⟩ := h_le_4758 φ hφ
    obtain ⟨Y, hY⟩ := H.paired_residue_transform_smul ht (generated_algebra_of_transform hφ) (residue_matrix p) τ₁
    obtain ⟨h', hw⟩ := ModularGroup.exists_smul_mem_fd τ₁
    refine eq_of_eq_on_high_strip (h_loc_7742 φ hφ _) (h_loc_7742 φ hφ τ₁)
      (M := max (max Y 1) (max (|C| / τ₁.im) (max (|C| / (residue_matrix p • τ₁).im)
        (h' • τ₁).im))) (le_max_of_le_left (le_max_of_le_right zero_le_one)) ?_
    intro τ₂ twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
    simp only [max_lt_iff] at has_fderiv_at_im_of_has_deriv_at
    obtain ⟨⟨hY', h1⟩, integral_finset, finite_group_eq, hw'⟩ := has_fderiv_at_im_of_has_deriv_at
    have hj : modular_discriminant τ₁ ≠ modular_discriminant τ₂ := by
      rw [← modular_discriminant_smul h' τ₁]
      exact discriminant_ne_of_im_lt hw (mem_fundamental_interior_of_im_gt_one twisted_real_part_cosine_bound h1) hw'
    have h_ne_222 : modular_discriminant (residue_matrix p • τ₁) ≠ modular_discriminant τ₂ := by
      rw [modular_discriminant_smul]
      exact hj
    have h_loc_21808 : C < τ₁.im * τ₂.im := by
      have := (div_lt_iff₀ τ₁.im_pos).mp integral_finset
      nlinarith [le_abs_self C]
    have h_lt_1346 : C < (residue_matrix p • τ₁).im * τ₂.im := by
      have := (div_lt_iff₀ (residue_matrix p • τ₁).im_pos).mp finite_group_eq
      nlinarith [le_abs_self C]
    have e := hY τ₂ hY'
    rw [residue_matrix_mod_eq_one, one_mul, sub_self, zpow_zero, one_mul] at e
    rw [hC _ _ h_lt_1346 h_ne_222, hC _ _ h_loc_21808 hj, H.modular_kernel_swap hF hφ _ τ₂, H.modular_kernel_swap hF hφ τ₁ τ₂, e]
  rw [← sub_eq_zero]
  by_contra hk
  set K := paired_residue_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - paired_residue_value c ψ m₀ N₀ with hK
  have h_loc_5931 := generated_function_algebra_mul_sl g hψ
  let τ₂ : ℍ := UpperHalfPlane.mk (2 * Complex.I) (by simp)
  have h_loc_5712 : τ₂.im = 2 := by
    change (2 * Complex.I).im = 2
    simp
  have hτ₂ : τ₂ ∈ 𝒟ᵒ := by
    refine mem_fundamental_interior_of_im_gt_one ?_ (by rw [h_loc_5712]; norm_num)
    change |(2 * Complex.I).re| < 1 / 2
    norm_num
  obtain ⟨C₁, hC₁⟩ := h_le_4758 ψ hψ
  obtain ⟨C₂, hC₂⟩ := h_le_4758 _ h_loc_5931
  obtain ⟨Y, hY⟩ := H.paired_residue_transform_smul ht hψ g τ₂
  have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  set M : ℝ := max (max Y (2 * (m₀ + 1) + 2)) (max (|C₁| / 2) (|C₂| / (g • τ₂).im)) with hM
  have first_period_eq : 0 ≤ M := le_max_of_le_left (le_max_of_le_right (by linarith))
  have hlo_168 : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im → modular_discriminant τ₁ ≠ modular_discriminant τ₂ ∧
      C₁ < τ₁.im * τ₂.im ∧ C₂ < τ₁.im * (g • τ₂).im ∧ Y < τ₁.im ∧ 2 * (m₀ + 1) + 2 < τ₁.im := by
    intro τ₁ twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
    simp only [hM, max_lt_iff] at has_fderiv_at_im_of_has_deriv_at
    obtain ⟨⟨hY', h_loc_15676⟩, hc1, nor_101⟩ := has_fderiv_at_im_of_has_deriv_at
    refine ⟨Ne.symm (discriminant_ne_of_im_lt (ModularGroup.fdo_subset_fd hτ₂)
      (mem_fundamental_interior_of_im_gt_one twisted_real_part_cosine_bound (by linarith)) (by rw [h_loc_5712]; linarith)), ?_, ?_, hY', h_loc_15676⟩
    · rw [h_loc_5712]
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hc1
      nlinarith [le_abs_self C₁]
    · have := (div_lt_iff₀ (g • τ₂).im_pos).mp nor_101
      nlinarith [le_abs_self C₂]
  have hreg : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im →
      R (g.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g • τ₂) = qParam p τ₁ ^ K * R ψ τ₁ τ₂ := by
    intro τ₁ twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
    obtain ⟨hj, hc1, nor_101, hY', -⟩ := hlo_168 τ₁ twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
    have h_le_8357 : modular_discriminant τ₁ ≠ modular_discriminant (g • τ₂) := by
      rw [modular_discriminant_smul]
      exact hj
    rw [hC₂ _ _ nor_101 h_le_8357, hC₁ _ _ hc1 hj, hY τ₁ hY']
  have hq : DifferentiableOn ℂ (fun z => qParam p (ofComplex z : ℂ) ^ K * R ψ (ofComplex z) τ₂)
      {z | 0 < z.im} := by
    refine DifferentiableOn.mul ?_ (hL ψ hψ τ₂)
    refine DifferentiableOn.congr (f := fun z => qParam p z ^ K) ?_ ?_
    · intro z _
      exact ((differentiable_qParam z).zpow (Or.inl (qParam_ne_zero z))).differentiableWithinAt
    · intro z hz
      simp only [ofComplex_apply_of_im_pos hz]
  have szp_100 := eq_of_eq_on_high_strip (hL _ h_loc_5931 (g • τ₂)) hq first_period_eq hreg
  let τ₀ : ℍ := UpperHalfPlane.mk ((M + 3 : ℝ) * Complex.I) (by simp; linarith)
  have h_loc_18464 : τ₀.im = M + 3 := by
    change (((M + 3 : ℝ) : ℂ) * Complex.I).im = M + 3
    simp
  have h_lt_436 : |τ₀.re| < 1 / 2 := by
    change |(((M + 3 : ℝ) : ℂ) * Complex.I).re| < 1 / 2
    simp
  obtain ⟨degree_budget, hc₀, -, -, h_arg_14171⟩ := hlo_168 τ₀ h_lt_436 (by rw [h_loc_18464]; linarith)
  have e₁ := szp_100 (residue_matrix p • τ₀)
  rw [hinv _ h_loc_5931, hinv _ hψ, hreg τ₀ h_lt_436 (by rw [h_loc_18464]; linarith)] at e₁
  have eva_108 : R ψ τ₀ τ₂ ≠ 0 := by
    rw [hC₁ _ _ hc₀ degree_budget]
    refine modular_kernel_ne_zero c ψ m₀ N₀ degree_budget fun a d ha₁ _ _ hd₂ heq => ?_
    rw [h_loc_5712] at heq
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha₁
    have hd : (d : ℝ) ≤ m₀ := by exact_mod_cast hd₂
    nlinarith [τ₀.im_pos]
  have h_loc_5649 := congrArg norm (mul_right_cancel₀ eva_108 e₁)
  rw [norm_zpow, norm_zpow, norm_q_param, norm_q_param,
    zpow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le hk, Real.exp_eq_exp] at h_loc_5649
  have hlt := residue_matrix_im_lt (p := p) τ₀ (by rw [h_loc_18464]; linarith)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  field_simp at h_loc_5649
  nlinarith [mul_lt_mul_of_pos_left hlt Real.pi_pos]

theorem modular_expansion_condition_1.paired_residue_value_invariant (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hp : 1000 ≤ p) (ht : t ≠ 0) (hψ : ψ.det = t) (g : SL(2, ℤ)) :
    paired_residue_value c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = paired_residue_value c ψ m₀ N₀ := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ x : residue_ring_mod_nat p × Fin 2, (residue_pair_coefficient x.2 c x.1 m₀ N₀).toNat ≤ A :=
    ⟨Finset.univ.sup fun x : residue_ring_mod_nat p × Fin 2 => (residue_pair_coefficient x.2 c x.1 m₀ N₀).toNat,
      fun x => Finset.le_sup (f := fun x : residue_ring_mod_nat p × Fin 2 => (residue_pair_coefficient x.2 c x.1 m₀ N₀).toNat)
        (Finset.mem_univ x)⟩
  have hA' : ∀ φ : residue_ring_mod_nat p, φ.det = t → ∀ k, residue_pair_coefficient k c φ m₀ N₀ ≤ A := fun φ _ k =>
    (Int.self_le_toNat _).trans (Nat.cast_le.mpr (hA (φ, k)))
  obtain ⟨r, b, β, n, m, R, hn, hb, hR, h_le_4758⟩ := H.exists_fourier_family hF hp ht hA'
  exact modular_expansion_residue_identity hF H ht hψ g hn hb hR h_le_4758

theorem modular_expansion_condition_1.modular_kernel_smul_right (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hp : 1000 ≤ p) (ht : t ≠ 0) (hψ : ψ.det = t) (g : SL(2, ℤ)) (τ₂ : ℍ) :
    ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      two_variable_modular_kernel c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) = two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.paired_residue_transform_smul ht hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  rw [hY τ₁ hτ₁, H.paired_residue_value_invariant hF hp ht hψ g, sub_self, zpow_zero, one_mul]

theorem modular_expansion_condition_1.modular_kernel_smul_left (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hp : 1000 ≤ p) (ht : t ≠ 0) (hψ : ψ.det = t) (g : SL(2, ℤ)) (τ₁ : ℍ) :
    ∃ Y : ℝ, ∀ τ₂ : ℍ, Y < τ₂.im →
      two_variable_modular_kernel c ψ m₀ N₀ (g • τ₁) τ₂ = two_variable_modular_kernel c (ψ * g.1.map ((↑) : ℤ → ZMod p)) m₀ N₀ τ₁ τ₂ := by
  have h_loc_25103 : (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [det_mul, det_map_int_cast_real, mul_one, hψ]
  have hadj : g.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)).adjugate =
      ψ.adjugate := by
    rw [adjugate_mul_distrib, ← mul_assoc, mul_adjugate, det_map_int_cast_real, one_smul, one_mul]
  obtain ⟨Y, hY⟩ := H.modular_kernel_smul_right hF hp ht (generated_algebra_of_transform h_loc_25103) g τ₁
  refine ⟨Y, fun τ₂ hτ₂ => ?_⟩
  have h := hY τ₂ hτ₂
  rw [hadj] at h
  rw [H.modular_kernel_swap hF hψ, h, ← H.modular_kernel_swap hF h_loc_25103]

end Corollaries_1
