module

public import P.CoeSmulHeckeAction_M45615
public import Mathlib.NumberTheory.ModularForms.SlashActions

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

private lemma hecke_representative_spec {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ hecke_representatives m) :
    x.1 * x.2.2 = m ∧ m ≠ 0 ∧ x.2.1 < x.2.2 := by
  obtain ⟨ad, eventually_det_norm_controls_sum, hx⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨h₁, h₂⟩ := Nat.mem_divisorsAntidiagonal.1 eventually_det_norm_controls_sum
  exact ⟨h₁, h₂, Finset.mem_range.1 hb⟩

private lemma hecke_index_bounds {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ hecke_representatives m) :
    (x.1 : ℤ) * x.2.2 = m ∧ 0 < (x.1 : ℤ) ∧ 0 < (x.2.2 : ℤ) ∧ 0 ≤ (x.2.1 : ℤ) ∧
      (x.2.1 : ℤ) < x.2.2 := by
  obtain ⟨hm, hm0, hb⟩ := hecke_representative_spec hx
  have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ hm0 (by rw [← hm, h, zero_mul])
  have hd : 0 < x.2.2 := by omega
  refine ⟨by exact_mod_cast hm, by exact_mod_cast ha, by exact_mod_cast hd, by positivity,
    by exact_mod_cast hb⟩

private lemma coe_hecke_action_1 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ hecke_representatives m) (τ : ℍ) :
    (hecke_action x τ : ℂ) = ((x.1 : ℂ) * τ + x.2.1) / x.2.2 := by
  obtain ⟨-, ha, hd, -, -⟩ := hecke_index_bounds hx
  have ha' : (0 : ℝ) < x.1 := by exact_mod_cast ha
  have hd' : (0 : ℝ) < x.2.2 := by exact_mod_cast hd
  have has_fderiv_at_im_of_has_deriv_at : 0 < (((x.1 : ℂ) * τ + x.2.1) / x.2.2).im := by
    have : (((x.1 : ℂ) * τ + x.2.1) / x.2.2).im = x.1 * τ.im / x.2.2 := by
      simp [Complex.div_natCast_im]
    rw [this]
    have := τ.im_pos
    positivity
  rw [hecke_action, ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]

private lemma slash_denominator_ne_zero (ε : SL(2, ℤ)) (z : ℍ) :
    ((ε 1 0 : ℤ) : ℂ) * z + (ε 1 1 : ℤ) ≠ 0 := by
  intro h0
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h0
  have twisted_real_part_cosine_bound := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re,
    sub_zero, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re] at has_fderiv_at_im_of_has_deriv_at twisted_real_part_cosine_bound
  have hr : ε 1 0 = 0 := by
    rcases mul_eq_zero.1 has_fderiv_at_im_of_has_deriv_at with h | h
    · exact_mod_cast h
    · exact absurd h z.im_ne_zero
  have hs : ε 1 1 = 0 := by
    rw [hr, Int.cast_zero, zero_mul, zero_add] at twisted_real_part_cosine_bound
    exact_mod_cast twisted_real_part_cosine_bound
  have dif_105 := ε.det_coe
  rw [Matrix.det_fin_two, hr, hs] at dif_105
  simp at dif_105

private lemma quadratic_coeffs_eq_zero {c₂ c₁ c₀ : ℤ}
    (h₁ : (c₂ : ℂ) * Complex.I ^ 2 + c₁ * Complex.I + c₀ = 0)
    (h₂ : (c₂ : ℂ) * (2 * Complex.I) ^ 2 + c₁ * (2 * Complex.I) + c₀ = 0) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have e₁ := congrArg Complex.re h₁
  have f₁ := congrArg Complex.im h₁
  have e₂ := congrArg Complex.re h₂
  have hc₁ : c₁ = 0 := by simpa [mul_pow] using f₁
  simp [mul_pow] at e₁ e₂
  norm_num at e₂
  have hc₂ : (c₂ : ℝ) = 0 := by linarith
  have hc₀ : (c₀ : ℝ) = 0 := by linarith
  exact ⟨by exact_mod_cast hc₂, hc₁, by exact_mod_cast hc₀⟩

private lemma hecke_action_cross_mul {m : ℕ} {x y : ℕ × ℕ × ℕ} (hx : x ∈ hecke_representatives m)
    (hy : y ∈ hecke_representatives m) (ε : SL(2, ℤ)) (τ : ℍ)
    (h : hecke_action x τ = ε • hecke_action y τ) :
    ((x.1 : ℂ) * τ + x.2.1) * ((ε 1 0 : ℂ) * ((y.1 : ℂ) * τ + y.2.1) + (ε 1 1 : ℂ) * y.2.2) =
      x.2.2 * ((ε 0 0 : ℂ) * ((y.1 : ℂ) * τ + y.2.1) + (ε 0 1 : ℂ) * y.2.2) := by
  have hτ := congrArg (fun z : ℍ ↦ (z : ℂ)) h
  have hden := slash_denominator_ne_zero ε (hecke_action y τ)
  simp only [coe_specialLinearGroup_apply, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast] at hτ
  obtain ⟨-, -, hd, -, -⟩ := hecke_index_bounds hx
  obtain ⟨-, -, hd', -, -⟩ := hecke_index_bounds hy
  have h_loc_9808 : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h_loc_21099 : (y.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  rw [coe_hecke_action_1 hx, div_eq_div_iff h_loc_9808 hden, coe_hecke_action_1 hy] at hτ
  field_simp at hτ
  linear_combination hτ

private lemma hecke_representative_unique_1 {m : ℕ} {x y : ℕ × ℕ × ℕ} (hx : x ∈ hecke_representatives m)
    (hy : y ∈ hecke_representatives m) (ε : SL(2, ℤ))
    (h : ∀ τ : ℍ, hecke_action x τ = ε • hecke_action y τ) : x = y := by
  obtain ⟨hm, ha, hd, hb, noe_100⟩ := hecke_index_bounds hx
  obtain ⟨hm', ha', hd', hb', hbd'⟩ := hecke_index_bounds hy
  have key : ∀ τ : ℍ, (((x.1 : ℤ) * ε 1 0 * y.1 : ℤ) : ℂ) * (τ : ℂ) ^ 2 +
      (((x.1 : ℤ) * (ε 1 0 * y.2.1 + ε 1 1 * y.2.2) + x.2.1 * ε 1 0 * y.1 -
        x.2.2 * ε 0 0 * y.1 : ℤ) : ℂ) * τ +
      (((x.2.1 : ℤ) * (ε 1 0 * y.2.1 + ε 1 1 * y.2.2) -
        x.2.2 * (ε 0 0 * y.2.1 + ε 0 1 * y.2.2) : ℤ) : ℂ) = 0 := fun τ ↦ by
    have hc := hecke_action_cross_mul hx hy ε τ (h τ)
    push_cast
    linear_combination hc
  have k₂ := key (UpperHalfPlane.mk (2 * Complex.I) (by simp))
  rw [UpperHalfPlane.coe_mk] at k₂
  obtain ⟨c₂, c₁, c₀⟩ := quadratic_coeffs_eq_zero (key UpperHalfPlane.I) k₂
  have hr : ε 1 0 = 0 := by
    rcases mul_eq_zero.1 c₂ with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · omega
      · exact h''
    · omega
  have dif_105 := ε.det_coe
  rw [Matrix.det_fin_two, hr, mul_zero, sub_zero] at dif_105
  rw [hr] at c₁ c₀
  have hAD : (x.1 : ℤ) * y.2.2 = x.2.2 * y.1 ∧
      (x.2.1 : ℤ) * y.2.2 - x.2.2 * y.2.1 = ε 1 1 * (x.2.2 * ε 0 1 * y.2.2) := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' dif_105 with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;>
      rw [hp, hs] at c₁ c₀ <;> rw [hs]
    · exact ⟨by linear_combination c₁, by linear_combination c₀⟩
    · exact ⟨by linear_combination -c₁, by linear_combination -c₀⟩
  have hA : (x.1 : ℤ) = y.1 := by
    have h0 : (y.2.2 : ℤ) * ((x.1 - y.1) * (x.1 + y.1)) = 0 := by
      linear_combination (x.1 : ℤ) * hAD.1 + (y.1 : ℤ) * hm - (y.1 : ℤ) * hm'
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · rcases mul_eq_zero.1 h' with h'' | h''
      · linarith
      · omega
  have hD : (x.2.2 : ℤ) = y.2.2 := by
    have h0 : (x.1 : ℤ) * (x.2.2 - y.2.2) = 0 := by
      linear_combination hm - hm' - (y.2.2 : ℤ) * hA
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · linarith
  have hB : (x.2.1 : ℤ) = y.2.1 := by
    have hk : (x.2.1 : ℤ) - y.2.1 = ε 1 1 * ε 0 1 * x.2.2 := by
      refine mul_left_cancel₀ hd.ne' ?_
      linear_combination hAD.2 + ((x.2.1 : ℤ) - ε 1 1 * ε 0 1 * x.2.2) * hD
    have hk₁ : ε 1 1 * ε 0 1 < 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hk₂ : -1 < ε 1 1 * ε 0 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hk₀ : ε 1 1 * ε 0 1 = 0 := by omega
    rw [hk₀, zero_mul] at hk
    linarith
  ext
  · exact_mod_cast hA
  · exact_mod_cast hB
  · exact_mod_cast hD

private lemma exists_hecke_action_translate {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ hecke_representatives m)
    (γ : SL(2, ℤ)) : ∃ y ∈ hecke_representatives m, ∃ δ : SL(2, ℤ), ∀ τ : ℍ,
      hecke_action x (γ • τ) = δ • hecke_action y τ := by
  obtain ⟨hm, ha, hd, -, -⟩ := hecke_index_bounds hx
  set A : Matrix (Fin 2) (Fin 2) ℤ := !![(x.1 : ℤ), x.2.1; 0, x.2.2] * γ with h_arg_14139
  have h_ne_zero_323 : A.det = m := by
    rw [h_arg_14139, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, Matrix.det_fin_two_of,
      mul_one, mul_zero, sub_zero, hm]
  obtain ⟨δ, y, hy, hδ⟩ := coe_smul_hecke_action A (by rw [h_ne_zero_323, ← hm]; positivity)
  rw [h_ne_zero_323, Int.toNat_natCast] at hy
  refine ⟨y, hy, δ, fun τ ↦ UpperHalfPlane.ext ?_⟩
  have hden := slash_denominator_ne_zero γ τ
  have h_loc_9808 : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hδ τ, coe_hecke_action_1 hx, coe_specialLinearGroup_apply]
  simp only [h_arg_14139, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at hden ⊢
  push_cast
  have h_loc_15074 : ((0 : ℂ) * γ 0 0 + x.2.2 * γ 1 0) * τ + (0 * γ 0 1 + x.2.2 * γ 1 1) =
      x.2.2 * (γ 1 0 * τ + γ 1 1) := by ring
  rw [eq_div_iff (by rw [h_loc_15074]; exact mul_ne_zero h_loc_9808 hden), h_loc_15074, ← mul_assoc,
    div_mul_cancel₀ _ h_loc_9808, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
  ring

theorem hecke_action_equivariant_up_to_perm (m : ℕ) (γ : SL(2, ℤ)) :
    ∃ e : hecke_representatives m ≃ hecke_representatives m, ∀ x : hecke_representatives m, ∃ δ : SL(2, ℤ), ∀ τ : ℍ,
      hecke_action x (γ • τ) = δ • hecke_action (e x) τ := by
  have hC : ∀ x : hecke_representatives m, ∃ y : hecke_representatives m, ∃ δ : SL(2, ℤ), ∀ τ : ℍ,
      hecke_action x (γ • τ) = δ • hecke_action y τ := fun x ↦ by
    obtain ⟨y, hy, δ, hδ⟩ := exists_hecke_action_translate x.2 γ
    exact ⟨⟨y, hy⟩, δ, hδ⟩
  choose f δ hf using hC
  have hinj : Function.Injective f := by
    intro x₁ x₂ h₁₂
    refine Subtype.ext (hecke_representative_unique_1 x₁.2 x₂.2 (δ x₁ * (δ x₂)⁻¹) fun σ ↦ ?_)
    have h₁ := hf x₁ (γ⁻¹ • σ)
    have h₂ := hf x₂ (γ⁻¹ • σ)
    rw [smul_inv_smul] at h₁ h₂
    rw [h₁, h₁₂, mul_smul, h₂, inv_smul_smul]
  exact ⟨Equiv.ofBijective f hinj.bijective_of_finite, fun x ↦ ⟨δ x, hf x⟩⟩

end PolynomialMinor
