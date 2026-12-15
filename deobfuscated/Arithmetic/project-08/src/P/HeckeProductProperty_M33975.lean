module

public import P.ModularPolynomialCoeffIntegralExpressi_M86719
public import P.ExistsRationalPolynomialRepresentation_M11376
public import P.ExistsIntOfIntegralRat_M45506
public import P.PolynomialExtUpperHalfPlane_M48498
public import P.NatDegreeLeAndCoeffEqOfFourier_M64854
public import P.ExistsSIntegerToValuationSubring_M92808
public import P.CoeSmulHeckeAction_M45615

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

theorem exists_integral_polynomial_coeff_eval (m k : ℕ) :
    ∃ P : ℤ[X], ∀ τ,
      (upper_half_plane_polynomial m τ).coeff k = (P.map (Int.castRingHom ℂ)).eval (upper_half_plane_value_2 τ) := by
  obtain ⟨P₁, hint, h₁⟩ := modular_polynomial_coeff_integral_expression m k
  obtain ⟨P₂, h₂⟩ := hecke_polynomial_coeff_eval m k
  have hP : P₁ = P₂.map (algebraMap ℚ ℂ) := polynomial_ext_upper_half_plane fun τ ↦ by rw [← h₁, h₂]
  have hl : P₁ ∈ Polynomial.lifts (Int.castRingHom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, hz⟩ := exists_int_of_integral_rat (hint n)
      ⟨P₂.coeff n, by rw [hP, Polynomial.coeff_map]; rfl⟩
    exact ⟨z, by simp [hz]⟩
  obtain ⟨P, h_loc_542⟩ := Polynomial.mem_lifts _ |>.mp hl
  exact ⟨P, fun τ ↦ by rw [h_loc_542, h₁]⟩

def integral_auxiliary_polynomial (m k : ℕ) : ℤ[X] :=
  (exists_integral_polynomial_coeff_eval m k).choose

theorem coeff_eq_integral_polynomial_eval (m k : ℕ) (τ : ℍ) :
    (upper_half_plane_polynomial m τ).coeff k =
      ((integral_auxiliary_polynomial m k).map (Int.castRingHom ℂ)).eval (upper_half_plane_value_2 τ) :=
  (exists_integral_polynomial_coeff_eval m k).choose_spec τ

def hecke_auxiliary_polynomial (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range ((hecke_representatives m).card + 1), X ^ k * integral_auxiliary_polynomial m k

theorem hecke_product_property (m : ℕ) (τ : ℍ) :
    ((hecke_auxiliary_polynomial m).map (Int.castRingHom ℂ)).eval (upper_half_plane_value_2 τ) =
      ∏ x ∈ hecke_representatives m, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ)) := by
  have height_bound_prod : ∏ x ∈ hecke_representatives m, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ)) =
      (upper_half_plane_polynomial m τ).eval (upper_half_plane_value_2 τ) := by
    simp [upper_half_plane_polynomial, Polynomial.eval_prod]
  rw [height_bound_prod, Polynomial.eval_eq_sum_range (p := upper_half_plane_polynomial m τ), nat_degree_upper_half_plane_polynomial]
  simp only [hecke_auxiliary_polynomial, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_eq_integral_polynomial_eval, mul_comm]

theorem leading_coeff_unit_of_nonsquare {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    IsUnit (hecke_auxiliary_polynomial m).leadingCoeff := by
  obtain ⟨a, c, hc, he⟩ := hecke_difference_product_meromorphic hm hsq
  obtain ⟨exists_weighted_homogeneous_monic_relation, hcoeff⟩ := nat_degree_le_and_coeff_eq_of_fourier
    (P := (hecke_auxiliary_polynomial m).map (Int.castRingHom ℂ))
    (fun τ ↦ (hecke_product_property m τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hc0 : c 0 ≠ 0 := by
    intro h
    simp [h] at hc
  have h_le_6221 : ((hecke_auxiliary_polynomial m).map (Int.castRingHom ℂ)).natDegree = a :=
    le_antisymm exists_weighted_homogeneous_monic_relation (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hc0))
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at h_le_6221
  have hlc : (((hecke_auxiliary_polynomial m).leadingCoeff : ℤ) : ℂ) = c 0 := by
    rw [Polynomial.leadingCoeff, h_le_6221, ← hcoeff, Polynomial.coeff_map]
    rfl
  have h1 : |((hecke_auxiliary_polynomial m).leadingCoeff : ℝ)| = 1 := by
    rw [← hc, ← hlc, Complex.norm_intCast]
  have h2 : |(hecke_auxiliary_polynomial m).leadingCoeff| = 1 := by exact_mod_cast h1
  rw [Int.isUnit_iff]
  rcases abs_eq zero_le_one |>.mp h2 with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem modular_value_integral_of_fixed_point (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : ¬IsSquare A.det)
    (τ : ℍ) (hτ : (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1)) :
    IsIntegral ℤ (upper_half_plane_value_2 τ) := by
  classical
  have dif_105 : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hy : 0 < τ.im := τ.im_pos
  have twisted_real_part_cosine_bound := congrArg Complex.re hτ
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im hτ
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul,
    sub_zero, add_zero] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
  have hc : A 1 0 ≠ 0 := by
    intro hc0
    have h_le_6229 : ((A 1 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc0
    rw [h_le_6229] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
    have eventually_det_norm_controls_sum : ((A 0 0 : ℤ) : ℝ) = A 1 1 := by
      have : (((A 0 0 : ℤ) : ℝ) - A 1 1) * τ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hy.ne'
    have hb : ((A 0 1 : ℤ) : ℝ) = 0 := by linear_combination twisted_real_part_cosine_bound - τ.re * eventually_det_norm_controls_sum
    apply hA
    refine ⟨A 0 0, ?_⟩
    rw [dif_105, hc0]
    have h1 : A 0 0 = A 1 1 := by exact_mod_cast eventually_det_norm_controls_sum
    have h2 : A 0 1 = 0 := by exact_mod_cast hb
    rw [h1, h2]
    ring
  have hcR : ((A 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
  have hx : ((A 0 0 : ℤ) : ℝ) - A 1 1 = 2 * A 1 0 * τ.re := by
    have : (((A 0 0 : ℤ) : ℝ) - A 1 1 - 2 * A 1 0 * τ.re) * τ.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hy.ne'
  have h4 : 4 * ((A.det : ℤ) : ℝ) =
      (((A 0 0 : ℤ) : ℝ) + A 1 1) ^ 2 + 4 * ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by
    rw [dif_105]
    push_cast
    have hb : ((A 0 1 : ℤ) : ℝ) = -(A 1 0) * (τ.re ^ 2 + τ.im ^ 2) := by
      linear_combination twisted_real_part_cosine_bound - τ.re * hx
    rw [hb]
    have : ((A 0 0 : ℤ) : ℝ) = A 1 1 + 2 * A 1 0 * τ.re := by linarith
    rw [this]
    ring
  have h_lt_871 : 0 < A.det := by
    have : (0 : ℝ) < 4 * ((A.det : ℤ) : ℝ) := by
      rw [h4]
      have : 0 < ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by positivity
      nlinarith [sq_nonneg (((A 0 0 : ℤ) : ℝ) + A 1 1)]
    have : (0 : ℝ) < ((A.det : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  set m := A.det.toNat with hm
  have h_ne_zero_1046 : (m : ℤ) = A.det := Int.toNat_of_nonneg h_lt_871.le
  have hm0 : 0 < m := by omega
  have hsq : ¬IsSquare m := by
    rintro ⟨r, hr⟩
    apply hA
    exact ⟨r, by rw [← h_ne_zero_1046, hr]; push_cast; ring⟩
  obtain ⟨γ, x, hxm, hγ⟩ := coe_smul_hecke_action A h_lt_871
  have hden : ((A 1 0 : ℂ) * τ + A 1 1) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero, Complex.zero_im] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hcR h
    · exact hy.ne' h
  have hfix : γ • hecke_action x τ = τ := by
    apply UpperHalfPlane.ext
    rw [hγ τ, div_eq_iff hden, hτ]
  have h_loc_15441 : upper_half_plane_value_2 τ = upper_half_plane_value_2 (hecke_action x τ) := by
    calc upper_half_plane_value_2 τ = upper_half_plane_value_2 (γ • hecke_action x τ) := by rw [hfix]
      _ = upper_half_plane_value_2 (hecke_action x τ) := modular_value_smul γ _
  have scaled_root_bound : ((hecke_auxiliary_polynomial m).map (Int.castRingHom ℂ)).eval (upper_half_plane_value_2 τ) = 0 := by
    rw [hecke_product_property]
    exact Finset.prod_eq_zero hxm (by rw [h_loc_15441, sub_self])
  obtain ⟨u, hu⟩ := leading_coeff_unit_of_nonsquare hm0 hsq
  refine ⟨Polynomial.C (↑u⁻¹ : ℤ) * hecke_auxiliary_polynomial m, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; simp)
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, algebraMap_int_eq, scaled_root_bound,
      mul_zero]

end PolynomialMinor
