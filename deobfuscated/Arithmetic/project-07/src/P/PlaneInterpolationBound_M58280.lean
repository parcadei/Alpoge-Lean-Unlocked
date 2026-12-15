module
public import P.ExistsBivariateQSum_M48946

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Function.Periodic

variable {p : ℕ} [Fact p.Prime]

theorem coeff_zero_of_vanishes_on_interval {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ x : ℝ, 0 < x → x < r → HasSum (fun n => a n * (x : ℂ) ^ n) 0) (n : ℕ) : a n = 0 := by
  classical
  by_contra eva_108
  have hex : ∃ n, a n ≠ 0 := ⟨n, eva_108⟩
  set m := Nat.find hex
  have ham : a m ≠ 0 := Nat.find_spec hex
  have hlt : ∀ k < m, a k = 0 := fun k hk => by
    by_contra h'
    exact Nat.find_min hex hk h'
  have hshift : ∀ x : ℝ, 0 < x → x < r → HasSum (fun k => a (k + m) * (x : ℂ) ^ k) 0 := by
    intro x hx hxr
    have h1 := (hasSum_nat_add_iff' m).mpr (h x hx hxr)
    have hz : ∑ i ∈ Finset.range m, a i * (x : ℂ) ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hlt i (Finset.mem_range.mp hi), zero_mul]
    rw [hz, sub_zero] at h1
    have hxm : (x : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hx.ne')
    have h2 := h1.mul_right ((x : ℂ) ^ m)⁻¹
    simp only [zero_mul] at h2
    convert h2 using 1
    funext k
    rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hxm, mul_one]
  set x₀ : ℝ := r / 2
  have hx₀ : 0 < x₀ := by positivity
  have h_lt_481 : x₀ < r := by simp only [x₀]; linarith
  have h_loc_11045 : Summable fun k => ‖a (k + 1 + m)‖ * x₀ ^ (k + 1) := by
    have h3 := summable_norm_iff.mpr (hshift x₀ hx₀ h_lt_481).summable
    have h4 := (summable_nat_add_iff 1).mpr h3
    refine h4.congr fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx₀.le]
  set C := ∑' k, ‖a (k + 1 + m)‖ * x₀ ^ (k + 1)
  have hC : 0 ≤ C := tsum_nonneg fun k => by positivity
  have hbound : ∀ x : ℝ, 0 < x → x ≤ x₀ → ‖a m‖ ≤ x / x₀ * C := by
    intro x hx hxx₀
    have h5 := (hasSum_nat_add_iff' 1).mpr (hshift x hx (hxx₀.trans_lt h_lt_481))
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_zero, mul_one, zero_sub] at h5
    have abv_100 := h5.norm_le_of_bounded (h_loc_11045.hasSum.mul_left (x / x₀)) fun k => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]
      have hq : 0 ≤ x / x₀ := by positivity
      have tangent_size_one_of_height_axioms : x / x₀ ≤ 1 := (div_le_one hx₀).mpr hxx₀
      have h7 : x ^ (k + 1) = (x / x₀) ^ (k + 1) * x₀ ^ (k + 1) := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hx₀.ne')]
      rw [h7, show k + 1 + m = k + m + 1 by ring]
      have h_loc_9582 : (x / x₀) ^ (k + 1) ≤ x / x₀ := pow_le_of_le_one hq tangent_size_one_of_height_axioms (by omega)
      have h_loc_102 : 0 ≤ ‖a (k + m + 1)‖ * x₀ ^ (k + 1) := by positivity
      nlinarith
    rwa [norm_neg] at abv_100
  set δ : ℝ := min 1 (‖a m‖ / (2 * (C + 1)))
  have hnorm : 0 < ‖a m‖ := norm_pos_iff.mpr ham
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hlo_156 := hbound (δ * x₀) (by positivity) (by nlinarith)
  rw [mul_div_assoc, div_self hx₀.ne', mul_one] at hlo_156
  have h_loc_5274 : δ * C ≤ ‖a m‖ / (2 * (C + 1)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC
  have h12 : ‖a m‖ / (2 * (C + 1)) * C < ‖a m‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private noncomputable def binary_exponent_equiv : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ :=
  Finsupp.equivFunOnFinite.trans ((finTwoArrowEquiv ℕ).trans (Equiv.prodComm ℕ ℕ))

private lemma pair_equiv_symm_apply (j i : ℕ) :
    (binary_exponent_equiv.symm (j, i)) 0 = i ∧ (binary_exponent_equiv.symm (j, i)) 1 = j := by
  simp [binary_exponent_equiv]

theorem coeff_eq_zero_of_bivariate_series_zero {d : (Fin 2 →₀ ℕ) → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ x y : ℝ, 0 < y → y < x → x < r →
      HasSum (fun e : Fin 2 →₀ ℕ => d e * (x : ℂ) ^ e 0 * (y : ℂ) ^ e 1) 0)
    (e : Fin 2 →₀ ℕ) : d e = 0 := by
  set D : ℕ × ℕ → ℂ := fun matrix_factor_eq_of_mul_eq => d (binary_exponent_equiv.symm matrix_factor_eq_of_mul_eq)
  have hF : ∀ x y : ℝ, 0 < y → y < x → x < r →
      HasSum (fun matrix_factor_eq_of_mul_eq : ℕ × ℕ => D matrix_factor_eq_of_mul_eq * (x : ℂ) ^ matrix_factor_eq_of_mul_eq.2 * (y : ℂ) ^ matrix_factor_eq_of_mul_eq.1) 0 := by
    intro x y hy hyx hxr
    have h0 := h x y hy hyx hxr
    rw [← binary_exponent_equiv.symm.hasSum_iff] at h0
    convert h0 using 1
    funext matrix_factor_eq_of_mul_eq
    obtain ⟨j, i⟩ := matrix_factor_eq_of_mul_eq
    simp [D, Function.comp, (pair_equiv_symm_apply j i).1, (pair_equiv_symm_apply j i).2]
  set g : ℝ → ℕ → ℂ := fun x j => ∑' i, D (j, i) * (x : ℂ) ^ i
  have height_bihomogeneous_le : ∀ x : ℝ, 0 < x → x < r → ∀ j, HasSum (fun i => D (j, i) * (x : ℂ) ^ i) (g x j) := by
    intro x hx hxr j
    have hy : (0 : ℝ) < x / 2 := by positivity
    have h1 := (hF x (x / 2) hy (by linarith) hxr).summable.prod_factor j
    have eva_108 : ((x / 2 : ℝ) : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hy.ne')
    exact ((summable_mul_right_iff eva_108).mp h1).hasSum
  have hg : ∀ x : ℝ, 0 < x → x < r → ∀ j, g x j = 0 := by
    intro x hx hxr
    refine coeff_zero_of_vanishes_on_interval hx fun y hy hyx => ?_
    exact (hF x y hy hyx hxr).prod_fiberwise fun j => (height_bihomogeneous_le x hx hxr j).mul_right ((y : ℂ) ^ j)
  have hD : ∀ matrix_factor_eq_of_mul_eq, D matrix_factor_eq_of_mul_eq = 0 := by
    rintro ⟨j, i⟩
    refine coeff_zero_of_vanishes_on_interval (a := fun i => D (j, i)) hr (fun x hx hxr => ?_) i
    simpa [hg x hx hxr j] using height_bihomogeneous_le x hx hxr j
  simpa [D] using hD (binary_exponent_equiv e)

theorem discriminant_ne_of_q_param_ne : ∃ δ : ℝ, 0 < δ ∧ ∀ τ₁ τ₂ : ℍ, ‖qParam 1 (τ₁ : ℂ)‖ ≤ δ →
    ‖qParam 1 (τ₂ : ℂ)‖ ≤ δ → qParam 1 (τ₁ : ℂ) ≠ qParam 1 (τ₂ : ℂ) → modular_discriminant τ₁ ≠ modular_discriminant τ₂ := by
  obtain ⟨u, hu1, hu⟩ := exists_bivariate_q_sum
  set ρ : ℝ := ‖qParam 1 ((UpperHalfPlane.I : ℍ) : ℂ)‖
  have hρ : 0 < ρ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  obtain ⟨v₀, hv₀, -⟩ := hu UpperHalfPlane.I UpperHalfPlane.I
  set w : (Fin 2 →₀ ℕ) → ℝ := fun e => ‖((MvPowerSeries.coeff e u : ℤ) : ℂ)‖ * ρ ^ e 0 * ρ ^ e 1
  have hw : Summable w := by
    refine (summable_norm_iff.mpr hv₀.summable).congr fun e => ?_
    simp only [w, ρ, norm_mul, norm_pow]
  set K := ∑' e, w e
  have hK : 0 ≤ K := tsum_nonneg fun e => by positivity
  set ε : ℝ := 1 / (2 * (K + 1))
  have hε : 0 < ε := by positivity
  have congruent_one_pow : ε ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨ε * ρ, by positivity, fun τ₁ τ₂ h₁ h₂ eva_108 hj => ?_⟩
  obtain ⟨v, wed_100, heq⟩ := hu τ₁ τ₂
  have height_cons_one_le_sum : v = 0 := by
    rw [hj, sub_self, mul_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (sub_ne_zero.mpr (Ne.symm eva_108))
  have hb : ∀ e : Fin 2 →₀ ℕ, ‖((MvPowerSeries.coeff e u : ℤ) : ℂ) * qParam 1 (τ₁ : ℂ) ^ e 0 *
      qParam 1 (τ₂ : ℂ) ^ e 1 - (if e = 0 then 1 else 0)‖ ≤ ε * w e := by
    intro e
    by_cases he : e = 0
    · subst he
      have h0 : ((MvPowerSeries.coeff 0 u : ℤ) : ℂ) = 1 := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hu1, Int.cast_one]
      simp only [↓reduceIte, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one, h0, sub_self,
        norm_zero]
      positivity
    · simp only [he, ↓reduceIte, sub_zero]
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have hsum : e 0 + e 1 ≠ 0 := by
        intro h0
        apply he
        ext i
        fin_cases i <;> simp <;> omega
      have ten_101 : ε ^ (e 0 + e 1) ≤ ε := pow_le_of_le_one hε.le congruent_one_pow hsum
      calc ‖((MvPowerSeries.coeff e u : ℤ) : ℂ)‖ * ‖qParam 1 (τ₁ : ℂ)‖ ^ e 0 *
            ‖qParam 1 (τ₂ : ℂ)‖ ^ e 1
          ≤ ‖((MvPowerSeries.coeff e u : ℤ) : ℂ)‖ * (ε * ρ) ^ e 0 * (ε * ρ) ^ e 1 := by gcongr
        _ = ε ^ (e 0 + e 1) * w e := by simp only [w]; ring
        _ ≤ ε * w e := mul_le_mul_of_nonneg_right ten_101 (by positivity)
  have hle := (wed_100.sub (hasSum_ite_eq (0 : Fin 2 →₀ ℕ) (1 : ℂ))).norm_le_of_bounded
    (hw.hasSum.mul_left ε) hb
  rw [height_cons_one_le_sum, zero_sub, norm_neg, norm_one] at hle
  have h_loc_477 : ε * K < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  linarith

theorem exists_q_parameter {h : ℝ} (hh : 0 < h) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ∃ τ : ℍ, qParam h (τ : ℂ) = x := by
  set a : ℝ := -(h * Real.log x) / (2 * π)
  have ha : 0 < a := by
    have hl : Real.log x < 0 := Real.log_neg hx hx1
    have : 0 < -(h * Real.log x) := by nlinarith
    positivity
  refine ⟨UpperHalfPlane.mk ((a : ℂ) * Complex.I) (by simpa using ha), ?_⟩
  have key : 2 * π * a / h = -Real.log x := by
    simp only [a]
    field_simp
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 2 * (π : ℂ) * Complex.I * ((a : ℂ) * Complex.I) / (h : ℂ) = (Real.log x : ℂ) := by
    have hk : ((2 * π * a / h : ℝ) : ℂ) = ((-Real.log x : ℝ) : ℂ) := by rw [key]
    push_cast at hk
    linear_combination (2 * π * a / h : ℂ) * hI - hk
  rw [UpperHalfPlane.coe_mk, qParam, parabolic_lie_automorphism_exp_of_nilpotent_ad, ← Complex.ofReal_exp, Real.exp_log hx]

theorem represents_bivariate_expansion.plane_interpolation_bound {A : ℕ} {R : ℍ → ℍ → ℂ}
    {S₁ S₂ : MvPowerSeries (Fin 2) (prime_complex_subring p)} (h₁ : represents_bivariate_expansion A R S₁)
    (h₂ : represents_bivariate_expansion A R S₂) : S₁ = S₂ := by
  obtain ⟨Y₁, h₁⟩ := h₁
  obtain ⟨Y₂, h₂⟩ := h₂
  obtain ⟨δ, hδ, hj⟩ := discriminant_ne_of_q_param_ne
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set Y := max Y₁ Y₂
  set r : ℝ := min (Real.exp (-2 * π * Y / p)) (min 1 δ)
  have hr : 0 < r := lt_min (Real.exp_pos _) (lt_min one_pos hδ)
  have tangent_size_one_of_height_axioms : ∀ z : ℂ, qParam 1 z = qParam p z ^ p := by
    intro z
    have hpc : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp1
    simp only [qParam]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have has_fderiv_at_im_of_has_deriv_at : ∀ (τ : ℍ) (z : ℝ), 0 < z → z < Real.exp (-2 * π * Y / p) →
      qParam p (τ : ℂ) = z → Y < τ.im := by
    intro τ z hz h_lt_201 hτ
    have h0 : ‖qParam p (τ : ℂ)‖ < Real.exp (-2 * π * Y / p) := by
      rw [hτ, Complex.norm_real, Real.norm_of_nonneg hz.le]
      exact h_lt_201
    simpa using (norm_qParam_lt_iff hp Y τ).mp h0
  have h_le_4556 : ∀ (τ : ℍ) (z : ℝ), 0 < z → z < r → qParam p (τ : ℂ) = z →
      ‖qParam 1 (τ : ℂ)‖ ≤ δ := by
    intro τ z hz hzr hτ
    have coordinate_height_bound_one : z ≤ 1 := hzr.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h_loc_19274 : z ≤ δ := hzr.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [tangent_size_one_of_height_axioms, hτ, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz.le]
    exact (pow_le_of_le_one hz.le coordinate_height_bound_one hp1).trans h_loc_19274
  have key : ∀ x y : ℝ, 0 < y → y < x → x < r → HasSum (fun e : Fin 2 →₀ ℕ =>
      (((MvPowerSeries.coeff e S₁ : prime_complex_subring p) : ℂ) -
        ((MvPowerSeries.coeff e S₂ : prime_complex_subring p) : ℂ)) * (x : ℂ) ^ e 0 * (y : ℂ) ^ e 1)
      0 := by
    intro x y hy hyx hxr
    have hx : 0 < x := hy.trans hyx
    have h_loc_9271 : x < Real.exp (-2 * π * Y / p) := hxr.trans_le (min_le_left _ _)
    have hx1 : x < 1 := hxr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨τ₁, hτ₁⟩ := exists_q_parameter hp hx hx1
    obtain ⟨τ₂, hτ₂⟩ := exists_q_parameter hp hy (hyx.trans hx1)
    have hi₁ := has_fderiv_at_im_of_has_deriv_at τ₁ x hx h_loc_9271 hτ₁
    have hi₂ := has_fderiv_at_im_of_has_deriv_at τ₂ y hy (hyx.trans h_loc_9271) hτ₂
    have h_loc_18113 : modular_discriminant τ₁ ≠ modular_discriminant τ₂ := by
      refine hj τ₁ τ₂ (h_le_4556 τ₁ x hx hxr hτ₁) (h_le_4556 τ₂ y hy (hyx.trans hxr) hτ₂) ?_
      rw [tangent_size_one_of_height_axioms, tangent_size_one_of_height_axioms, hτ₁, hτ₂]
      intro heq
      have hlt : y ^ p < x ^ p := pow_lt_pow_left₀ hyx hy.le hp1
      apply hlt.ne'
      exact_mod_cast heq
    have hs₁ := h₁ τ₁ τ₂ ((le_max_left _ _).trans_lt hi₁) ((le_max_left _ _).trans_lt hi₂) h_loc_18113
    have hs₂ := h₂ τ₁ τ₂ ((le_max_right _ _).trans_lt hi₁) ((le_max_right _ _).trans_lt hi₂) h_loc_18113
    rw [hτ₁, hτ₂] at hs₁ hs₂
    convert hs₁.sub hs₂ using 1
    · funext e
      ring
    · rw [sub_self]
  ext e
  exact sub_eq_zero.mp (coeff_eq_zero_of_bivariate_series_zero hr key e)

theorem represents_bivariate_expansion.diagonal_monomial_series_shift {A : ℕ} {R : ℍ → ℍ → ℂ}
    {S : MvPowerSeries (Fin 2) (prime_complex_subring p)} (h : represents_bivariate_expansion A R S) (k : ℕ) :
    represents_bivariate_expansion (A + k) R
      (MvPowerSeries.monomial (Finsupp.single 0 k + Finsupp.single 1 k) 1 * S) := by
  obtain ⟨Y, h⟩ := h
  refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
  set m : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 k
  have hinj : Function.Injective (fun e : Fin 2 →₀ ℕ => e + m) := add_left_injective m
  rw [← hinj.hasSum_iff]
  · convert (h τ₁ τ₂ h₁ h₂ hj).mul_right ((qParam p (τ₁ : ℂ) * qParam p (τ₂ : ℂ)) ^ k) using 1
    · funext e
      simp only [Function.comp, MvPowerSeries.coeff_monomial_mul, le_add_self, ↓reduceIte,
        add_tsub_cancel_right, one_mul, Finsupp.add_apply, m, Finsupp.single_apply]
      simp
      ring
    · ring
  · intro e he
    rw [MvPowerSeries.coeff_monomial_mul]
    split_ifs with hle
    · exact absurd ⟨e - m, tsub_add_cancel_of_le hle⟩ he
    · simp

end Corollaries_1
