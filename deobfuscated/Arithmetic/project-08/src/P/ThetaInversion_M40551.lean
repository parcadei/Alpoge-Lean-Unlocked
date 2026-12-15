module
public import P.ThetaCoordinatesNeZero_M09210

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Complex Real

namespace theta_inversion_formula

private lemma cpow_mul_of_positive {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((x : ℂ) * z) ^ w = (x : ℂ) ^ w * z ^ w := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hx' hz), log_ofReal_mul hx hz, ofReal_log hx.le, add_mul,
    Complex.exp_add, ← cpow_def_of_ne_zero hx', ← cpow_def_of_ne_zero hz]

private lemma sqrt_modular_factor_rescale (M : ℕ) [NeZero M] {τ : ℂ} (hτ : τ ≠ 0) :
    (-I * τ) ^ (1 / 2 : ℂ) = (Real.sqrt M : ℂ) * (-I * (τ / M)) ^ (1 / 2 : ℂ) := by
  have h_lt_1269 : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hz : -I * (τ / M) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (div_ne_zero hτ hM)
  have hsplit : -I * τ = ((M : ℝ) : ℂ) * (-I * (τ / M)) := by
    push_cast
    field_simp
  rw [hsplit, cpow_mul_of_positive h_lt_1269 hz, Real.sqrt_eq_rpow, ofReal_cpow h_lt_1269.le]
  push_cast
  rfl

private lemma finite_fourier_sum_eq_jacobi_theta (M : ℕ) [NeZero M] (r : ZMod M) {τ : ℂ} (hτ : 0 < τ.im) :
    ∑ t : ZMod M, ZMod.stdAddChar (r * t) * residue_class_series M t τ =
      jacobiTheta₂ ((r.val : ℂ) / M) (τ / M) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h_loc_15601 : 0 < (τ / M).im := by
    rw [div_natCast_im]
    exact div_pos hτ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))
  have hs : Summable (fun m : ℤ => cexp (π * I * τ * m ^ 2 / M)) := by
    refine ((summable_jacobiTheta₂_term_iff 0 (τ / M)).mpr h_loc_15601).congr fun m => ?_
    rw [jacobiTheta₂_term]
    congr 1
    ring
  have aev_102 : ∀ t : ZMod M, Summable (fun m : ℤ =>
      if (m : ZMod M) = t then cexp (π * I * τ * m ^ 2 / M) else 0) := fun t =>
    hs.norm.of_norm_bounded fun m => by split_ifs <;> simp
  unfold residue_class_series
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun t _ => (aev_102 t).mul_left _, jacobiTheta₂]
  refine tsum_congr fun m => ?_
  simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hcast : r * (m : ZMod M) = (((r.val : ℤ) * m : ℤ) : ZMod M) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma theta_component_inversion (M : ℕ) [NeZero M] (r : ZMod M) {τ : ℂ} (hτ : τ ≠ 0) :
    residue_class_series M r (-1 / τ) = cexp (-π * I * (r.val : ℂ) ^ 2 / (M * τ)) *
      jacobiTheta₂ (-(r.val : ℂ) / τ) (-M / τ) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h_loc_5860 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne M)
  set g : ℤ → ℤ := fun j => (r.val : ℤ) + M * j with hg
  have hinj : Function.Injective g := fun a b hab => by
    simp only [hg, add_right_inj] at hab
    exact mul_left_cancel₀ h_loc_5860 hab
  have hsupp : Function.support (fun m : ℤ =>
      if (m : ZMod M) = r then cexp (π * I * (-1 / τ) * m ^ 2 / M) else 0) ⊆ Set.range g := by
    intro m hm
    have h_loc_16964 : (m : ZMod M) = r := by
      by_contra h
      exact hm (by simp [h])
    have hdvd : (M : ℤ) ∣ m - r.val := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simpa [ZMod.natCast_val] using h_loc_16964.symm
    obtain ⟨j, hj⟩ := hdvd
    exact ⟨j, by simp only [hg]; linarith⟩
  unfold residue_class_series
  rw [← hinj.tsum_eq hsupp, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have h_ne_zero_181 : ((g j : ℤ) : ZMod M) = r := by simp [hg]
  simp only [h_ne_zero_181, ite_true]
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  simp only [hg]
  push_cast
  field_simp
  ring

end theta_inversion_formula

open theta_inversion_formula in
theorem theta_inversion : theta_inversion_formula := by
  intro M _ r τ hτ
  have h_le_4907 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h_loc_24654 : (Real.sqrt M : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))))
  have ten_101 : (-I * (τ / M)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (div_ne_zero h_le_4907 hM) h.1
  rw [finite_fourier_sum_eq_jacobi_theta M r hτ, theta_component_inversion M r h_le_4907,
    jacobiTheta₂_functional_equation ((r.val : ℂ) / M) (τ / M), sqrt_modular_factor_rescale M h_le_4907,
    show ((r.val : ℂ) / M) / (τ / M) = (r.val : ℂ) / τ by field_simp,
    show (-1 : ℂ) / (τ / M) = -M / τ by field_simp,
    show -(π : ℂ) * I * ((r.val : ℂ) / M) ^ 2 / (τ / M) = -π * I * (r.val : ℂ) ^ 2 / (M * τ) by
      field_simp,
    neg_div, jacobiTheta₂_neg_left]
  generalize (-I * (τ / M)) ^ (1 / 2 : ℂ) = s at ten_101 ⊢
  field_simp

end w_arith.Variants_1.is_surjective_mod_prime
