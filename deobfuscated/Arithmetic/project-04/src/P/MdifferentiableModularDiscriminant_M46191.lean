module
public import P.ExpNegPiDivPrimeLtOne_M03684
public import P.ExistsBivariateQSum_M48946
public import P.PlaneInterpolationBound_M58280

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : residue_ring_mod_nat p}

private theorem mdifferentiable_modular_discriminant : MDiff modular_discriminant :=
  (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero

private theorem exists_modular_discriminant_ne (a : ℂ) : ∃ τ : ℍ, modular_discriminant τ ≠ a := by
  obtain ⟨δ, hδ, hj⟩ := discriminant_ne_of_q_param_ne
  set x : ℝ := min δ (1 / 2) with hx
  have hx0 : 0 < x := lt_min hδ (by norm_num)
  have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨τ₁, h₁⟩ := exists_q_parameter one_pos hx0 hx1
  obtain ⟨τ₂, h₂⟩ := exists_q_parameter one_pos (half_pos hx0) (by linarith)
  have eva_108 : modular_discriminant τ₁ ≠ modular_discriminant τ₂ := by
    refine hj τ₁ τ₂ ?_ ?_ ?_
    · rw [h₁, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact min_le_left _ _
    · rw [h₂, Complex.norm_real, Real.norm_of_nonneg (half_pos hx0).le]
      linarith [min_le_left δ (1 / 2)]
    · rw [h₁, h₂]
      intro h
      have := Complex.ofReal_injective h
      linarith
  by_cases h : modular_discriminant τ₁ = a
  · exact ⟨τ₂, fun h' => eva_108 (h.trans h'.symm)⟩
  · exact ⟨τ₁, h⟩

private theorem mdiff_discriminant_affine {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MDiff fun τ : ℍ => ModularForm.discriminant (ofComplex ((a : ℂ) * τ + b)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hΔ := UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  have hmaps : Set.MapsTo (fun z : ℂ => (a : ℂ) * z + b) {z | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at hz ⊢
    positivity
  refine (hΔ.comp (by fun_prop : Differentiable ℂ fun z : ℂ => (a : ℂ) * z + b).differentiableOn
    hmaps).congr fun z hz => ?_
  rw [Function.comp_apply, ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
  rfl

private theorem mdiff_residue_modular_function_1 (k : Fin 2) (ψ : residue_ring_mod_nat p) : MDiff (residue_modular_function k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_cases h : ψ 1 0 = 0
  · have e : residue_modular_function k ψ = fun τ : ℍ =>
        ModularForm.discriminant (ofComplex (((p : ℝ) : ℂ) * τ + ((0 : ℝ) : ℂ))) := by
      funext τ
      simp [residue_modular_function, h]
    rw [e]
    exact mdiff_discriminant_affine hp 0
  · set n : ℕ := (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val with hn
    have e : residue_modular_function k ψ = fun τ : ℍ =>
        ModularForm.discriminant (ofComplex (((1 / p : ℝ) : ℂ) * τ + ((n / p : ℝ) : ℂ))) := by
      funext τ
      simp only [residue_modular_function, h, ite_false, hn]
      congr 2
      push_cast
      ring
    rw [e]
    exact mdiff_discriminant_affine (by positivity) _

private noncomputable def truncated_residue_kernel (c : prime_residue_space_2 p) (ψ : residue_ring_mod_nat p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * residue_kernel c ψ m₀ τ₁ τ₂ ^ 24 *
    (residue_modular_function 0 ψ τ₁ * residue_modular_function 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀

private theorem discriminant_q_factorization (τ₁ τ₂ : ℍ) : two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ =
    truncated_residue_kernel c ψ m₀ N₀ τ₁ τ₂ / (modular_discriminant τ₁ - modular_discriminant τ₂) ^ residue_integer_value c ψ m₀ := rfl

private theorem differentiable_on_kernel_left {U : Set ℂ} (hU : U ⊆ {z | 0 < z.im}) (w : ℍ)
    (hS : DifferentiableOn ℂ (fun z => residue_kernel c ψ m₀ (ofComplex z) w) U) :
    DifferentiableOn ℂ (fun z => truncated_residue_kernel c ψ m₀ N₀ (ofComplex z) w) U := by
  have hL := (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_residue_modular_function_1 (p := p) 0 ψ)).mono hU
  have hΔ := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').mono hU
  exact ((differentiableOn_const _).mul (hS.pow 24)).mul
    (((hL.mul (differentiableOn_const _)).div (hΔ.mul (differentiableOn_const _))
      fun z _ => mul_ne_zero (ModularForm.discriminant_ne_zero _)
        (ModularForm.discriminant_ne_zero _)).pow N₀)

private theorem differentiable_on_kernel_right {U : Set ℂ} (hU : U ⊆ {z | 0 < z.im}) (w : ℍ)
    (hS : DifferentiableOn ℂ (fun z => residue_kernel c ψ m₀ w (ofComplex z)) U) :
    DifferentiableOn ℂ (fun z => truncated_residue_kernel c ψ m₀ N₀ w (ofComplex z)) U := by
  have hL := (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_residue_modular_function_1 (p := p) 1 ψ)).mono hU
  have hΔ := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').mono hU
  exact ((differentiableOn_const _).mul (hS.pow 24)).mul
    ((((differentiableOn_const _).mul hL).div ((differentiableOn_const _).mul hΔ)
      fun z _ => mul_ne_zero (ModularForm.discriminant_ne_zero _)
        (ModularForm.discriminant_ne_zero _)).pow N₀)

private theorem analytic_identity_of_nonzero_denominator {B Y : ℝ} (hB : 0 ≤ B) {r n d : ℂ → ℂ} {e : ℤ}
    (hr : DifferentiableOn ℂ r {z | B < z.im}) (hn : DifferentiableOn ℂ n {z | B < z.im})
    (hd : DifferentiableOn ℂ d {z | 0 < z.im}) (has_matrix_derivative_at_ratio : ∃ z : ℂ, 0 < z.im ∧ d z ≠ 0)
    (h : ∀ z : ℂ, B < z.im → Y < z.im → d z ≠ 0 → r z = n z / d z ^ e)
    {z : ℂ} (hz : B < z.im) (h_diff_64 : d z ≠ 0) : r z = n z / d z ^ e := by
  set U : Set ℂ := {z | B < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h_loc_11555 : U ⊆ {z : ℂ | 0 < z.im} := fun z hz => lt_of_le_of_lt hB hz
  have key : ∀ z : ℂ, d z ≠ 0 →
      (r z = n z / d z ^ e ↔ r z * d z ^ e.toNat - n z * d z ^ (-e).toNat = 0) := by
    intro z hz
    have hA : d z ^ e.toNat ≠ 0 := pow_ne_zero _ hz
    have hB' : d z ^ (-e).toNat ≠ 0 := pow_ne_zero _ hz
    have he : d z ^ e = d z ^ e.toNat / d z ^ (-e).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz, Int.toNat_sub_toNat_neg]
    rw [he, eq_div_iff (div_ne_zero hA hB'), ← mul_div_assoc, div_eq_iff hB', sub_eq_zero]
  have hiso : ∀ z₀ ∈ U, ∀ᶠ z in 𝓝[≠] z₀, d z ≠ 0 := by
    intro z₀ hz₀
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have h0 := (hd.analyticOnNhd hH).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected (h_loc_11555 hz₀) (hcon.mono fun z hz => not_not.mp hz)
    obtain ⟨z₁, hz₁, eva_108⟩ := has_matrix_derivative_at_ratio
    exact eva_108 (h0 hz₁)
  set G : ℂ → ℂ := fun z => r z * d z ^ e.toNat - n z * d z ^ (-e).toNat with hG
  have hdU : DifferentiableOn ℂ d U := hd.mono h_loc_11555
  have h_loc_19712 : DifferentiableOn ℂ G U := (hr.mul (hdU.pow _)).sub (hn.mul (hdU.pow _))
  set z₀ : ℂ := ((max B Y + 1 : ℝ) : ℂ) * Complex.I with h_arg_7359
  have h_loc_24182 : z₀.im = max B Y + 1 := by simp [h_arg_7359]
  have hz₀ : z₀ ∈ U := by
    change B < z₀.im
    rw [h_loc_24182]
    linarith [le_max_left B Y]
  have exi_115 : ∀ᶠ w in 𝓝[≠] z₀, G w = 0 := by
    have hV : {w : ℂ | max B Y < w.im} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (by change max B Y < z₀.im; rw [h_loc_24182]; linarith)
    filter_upwards [hiso z₀ hz₀, mem_nhdsWithin_of_mem_nhds hV] with w hw hwV
    exact (key w hw).mp (h w (lt_of_le_of_lt (le_max_left _ _) hwV)
      (lt_of_le_of_lt (le_max_right _ _) hwV) hw)
  have h0 := (h_loc_19712.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt B).isPreconnected hz₀ exi_115.frequently
  exact (key z h_diff_64).mpr (h0 hz)

private theorem of_complex_im {z : ℂ} (hz : 0 < z.im) : (ofComplex z).im = z.im := by
  rw [ofComplex_apply_of_im_pos hz]
  rfl

theorem modular_expansion_condition_1.modular_kernel_eq_near_cusp (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.det = t)
    {R : ℍ → ℍ → ℂ} (h₁ : ∀ τ₂, MDiff fun τ₁ => R τ₁ τ₂) (h₂ : ∀ τ₁, MDiff (R τ₁))
    (hY : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → modular_discriminant τ₁ ≠ modular_discriminant τ₂ →
      R τ₁ τ₂ = two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂) :
    ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modular_discriminant τ₁ ≠ modular_discriminant τ₂ →
      R τ₁ τ₂ = two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := hY
  obtain ⟨C₁, hC₁⟩ := H.differentiable_on_residue_kernel_left hψ
  obtain ⟨C₂, hC₂⟩ := H.differentiable_on_residue_kernel_right hψ
  set C : ℝ := max (max C₁ C₂) 0 with hC
  have analytic_geometry : 0 ≤ C := le_max_right _ _
  have h_le_6892 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h_le_4832 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hj := UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_modular_discriminant
  have step : ∀ τ₁ τ₂ : ℍ, Y < τ₂.im → C < τ₁.im * τ₂.im → modular_discriminant τ₁ ≠ modular_discriminant τ₂ →
      R τ₁ τ₂ = two_variable_modular_kernel c ψ m₀ N₀ τ₁ τ₂ := by
    intro τ₁ τ₂ h_loc_1239 hτ eva_108
    have hy := τ₂.im_pos
    have hB : 0 ≤ C / τ₂.im := div_nonneg analytic_geometry hy.le
    have hreg : ∀ z : ℂ, C / τ₂.im < z.im ↔ C < z.im * τ₂.im := fun z => div_lt_iff₀ hy
    have h_loc_11555 : {z : ℂ | C / τ₂.im < z.im} ⊆ {z : ℂ | 0 < z.im} :=
      fun z hz => lt_of_le_of_lt hB hz
    have hS : DifferentiableOn ℂ (fun z => residue_kernel c ψ m₀ (ofComplex z) τ₂)
        {z | C / τ₂.im < z.im} :=
      (hC₁ τ₂).mono fun z hz => lt_of_le_of_lt h_le_6892 ((hreg z).mp hz)
    have hr := (UpperHalfPlane.mdifferentiable_iff.mp (h₁ τ₂)).mono h_loc_11555
    have hd : DifferentiableOn ℂ (fun z => modular_discriminant (ofComplex z) - modular_discriminant τ₂) {z | 0 < z.im} :=
      hj.sub (differentiableOn_const _)
    obtain ⟨τ₀, h_loc_6163⟩ := exists_modular_discriminant_ne (modular_discriminant τ₂)
    have key := analytic_identity_of_nonzero_denominator (Y := Y) (e := residue_integer_value c ψ m₀) hB hr
      (differentiable_on_kernel_left (N₀ := N₀) h_loc_11555 τ₂ hS) hd
      ⟨τ₀, τ₀.im_pos, by simpa [ofComplex_apply] using sub_ne_zero.mpr h_loc_6163⟩
      (fun z h_loc_14058 h_lt_201 h_diff_64 => by
        have h_loc_8439 : 0 < z.im := lt_of_le_of_lt hB h_loc_14058
        have := hY (ofComplex z) τ₂ (by rwa [of_complex_im h_loc_8439]) h_loc_1239 (sub_ne_zero.mp h_diff_64)
        simpa only [Function.comp_apply, discriminant_q_factorization] using this)
      (z := τ₁) ((hreg _).mpr hτ) (by simpa [ofComplex_apply] using sub_ne_zero.mpr eva_108)
    simpa only [Function.comp_apply, ofComplex_apply, discriminant_q_factorization] using key
  refine ⟨C, fun τ₁ τ₂ hτ eva_108 => ?_⟩
  have hy := τ₁.im_pos
  have hB : 0 ≤ C / τ₁.im := div_nonneg analytic_geometry hy.le
  have hreg : ∀ z : ℂ, C / τ₁.im < z.im ↔ C < τ₁.im * z.im := fun z => div_lt_iff₀' hy
  have h_loc_11555 : {z : ℂ | C / τ₁.im < z.im} ⊆ {z : ℂ | 0 < z.im} :=
    fun z hz => lt_of_le_of_lt hB hz
  have hS : DifferentiableOn ℂ (fun z => residue_kernel c ψ m₀ τ₁ (ofComplex z))
      {z | C / τ₁.im < z.im} :=
    (hC₂ τ₁).mono fun z hz => lt_of_le_of_lt h_le_4832 ((hreg z).mp hz)
  have hr := (UpperHalfPlane.mdifferentiable_iff.mp (h₂ τ₁)).mono h_loc_11555
  have hd : DifferentiableOn ℂ (fun z => modular_discriminant τ₁ - modular_discriminant (ofComplex z)) {z | 0 < z.im} :=
    (differentiableOn_const _).sub hj
  obtain ⟨τ₀, h_loc_6163⟩ := exists_modular_discriminant_ne (modular_discriminant τ₁)
  have key := analytic_identity_of_nonzero_denominator (Y := Y) (e := residue_integer_value c ψ m₀) hB hr
    (differentiable_on_kernel_right (N₀ := N₀) h_loc_11555 τ₁ hS) hd
    ⟨τ₀, τ₀.im_pos, by simpa [ofComplex_apply] using sub_ne_zero.mpr (Ne.symm h_loc_6163)⟩
    (fun z h_loc_14058 h_lt_201 h_diff_64 => by
      have h_loc_8439 : 0 < z.im := lt_of_le_of_lt hB h_loc_14058
      have := step τ₁ (ofComplex z) (by rwa [of_complex_im h_loc_8439])
        (by rw [of_complex_im h_loc_8439]; exact (hreg z).mp h_loc_14058) (sub_ne_zero.mp h_diff_64)
      simpa only [Function.comp_apply, discriminant_q_factorization] using this)
    (z := τ₂) ((hreg _).mpr hτ) (by simpa [ofComplex_apply] using sub_ne_zero.mpr eva_108)
  simpa only [Function.comp_apply, ofComplex_apply, discriminant_q_factorization] using key

end Corollaries_1
