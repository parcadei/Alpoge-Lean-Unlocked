module

public import P.IsEtalePolynomialPresentation_M20256

@[expose] public section

namespace Corollaries_1

open PowerSeries

private def ternary_quadratic_value {R : Type*} [CommRing R] (q₀ q₁ q₂ u₀ u₁ finite_index_system_data : R) : R :=
  (u₀ - q₂ * u₁ + (q₂ ^ 2 - q₁) * finite_index_system_data) * ((u₀ - q₁ * finite_index_system_data) * u₀ - u₁ * (-q₀ * finite_index_system_data)) -
    (u₁ - q₂ * finite_index_system_data) * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * finite_index_system_data) * u₀ - u₁ * (-q₀ * u₁ + q₀ * q₂ * finite_index_system_data)) +
    finite_index_system_data * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * finite_index_system_data) * (-q₀ * finite_index_system_data) -
      (u₀ - q₁ * finite_index_system_data) * (-q₀ * u₁ + q₀ * q₂ * finite_index_system_data))

private theorem map_cubic_norm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q₀ q₁ q₂ u₀ u₁ finite_index_system_data : R) :
    f (ternary_quadratic_value q₀ q₁ q₂ u₀ u₁ finite_index_system_data) =
      ternary_quadratic_value (f q₀) (f q₁) (f q₂) (f u₀) (f u₁) (f finite_index_system_data) := by
  simp only [ternary_quadratic_value, map_add, map_sub, map_mul, map_neg, map_pow]

private theorem cubic_norm_zero_parameters {R : Type*} [CommRing R] (u₀ u₁ finite_index_system_data : R) :
    ternary_quadratic_value 0 0 0 u₀ u₁ finite_index_system_data = u₀ ^ 3 := by
  simp only [ternary_quadratic_value]; ring

private theorem cubic_coefficient_relations {R : Type*} [CommRing R]
    (t₁ t₂ t₃ d₁ d₂ d₃ c l' n' u₀ u₁ finite_index_system_data : R)
    (h₂ : c * (d₁ + d₂ + d₃) - finite_index_system_data * l' * (t₁ + t₂ + t₃) - (finite_index_system_data * n' + u₁ * l') = 0)
    (h₁ : -c * (d₁ * (t₂ + t₃) + d₂ * (t₁ + t₃) + d₃ * (t₁ + t₂)) +
      finite_index_system_data * l' * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) - (u₁ * n' + u₀ * l') = 0)
    (h₀ : c * (d₁ * t₂ * t₃ + d₂ * t₁ * t₃ + d₃ * t₁ * t₂) - finite_index_system_data * l' * (t₁ * t₂ * t₃) -
      u₀ * n' = 0) :
    ternary_quadratic_value (-(t₁ * t₂ * t₃)) (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) (-(t₁ + t₂ + t₃)) u₀ u₁ finite_index_system_data *
      (c * (d₁ * (u₀ + u₁ * t₂ + finite_index_system_data * t₂ ^ 2) * (u₀ + u₁ * t₃ + finite_index_system_data * t₃ ^ 2) +
        d₂ * (u₀ + u₁ * t₁ + finite_index_system_data * t₁ ^ 2) * (u₀ + u₁ * t₃ + finite_index_system_data * t₃ ^ 2) +
        d₃ * (u₀ + u₁ * t₁ + finite_index_system_data * t₁ ^ 2) * (u₀ + u₁ * t₂ + finite_index_system_data * t₂ ^ 2))) = 0 := by
  set q₂ := -(t₁ + t₂ + t₃) with hq₂
  set q₁ := t₁ * t₂ + t₁ * t₃ + t₂ * t₃ with hq₁
  set q₀ := -(t₁ * t₂ * t₃) with hq₀
  set res := (u₀ + u₁ * t₁ + finite_index_system_data * t₁ ^ 2) * (u₀ + u₁ * t₂ + finite_index_system_data * t₂ ^ 2) *
    (u₀ + u₁ * t₃ + finite_index_system_data * t₃ ^ 2) with hres
  simp only [ternary_quadratic_value]
  linear_combination
    (res * ((u₀ - q₁ * finite_index_system_data) * u₀ - u₁ * (-q₀ * finite_index_system_data))) * h₂ +
    (res * -((u₁ - q₂ * finite_index_system_data) * u₀ - finite_index_system_data * (-q₀ * finite_index_system_data))) * h₁ +
    (res * ((u₁ - q₂ * finite_index_system_data) * u₁ - finite_index_system_data * (u₀ - q₁ * finite_index_system_data))) * h₀

private theorem power_series_derivative_mul {A : Type} [CommRing A] (f g : A⟦X⟧) :
    derivative (f * g) = derivative f * g + f * derivative g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

private theorem power_series_derivative_square {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 2) = 2 * f * derivative f := by
  rw [derivative_pow]; norm_num

private theorem power_series_derivative_cube {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 3) = 3 * f ^ 2 * derivative f := by
  rw [derivative_pow]; norm_num

private theorem power_series_derivative_two {A : Type} [CommRing A] : derivative (2 : A⟦X⟧) = 0 := by
  have h : (2 : A⟦X⟧) = ((2 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

private theorem power_series_derivative_three {A : Type} [CommRing A] : derivative (3 : A⟦X⟧) = 0 := by
  have h : (3 : A⟦X⟧) = ((3 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

theorem weierstrass_ring_criterion : formal_curve_condition_neg_sub := by
  intro A _ W P Q S φ ψ hP hQ hS hcol hφ hψ
  obtain ⟨l, n, hlo_200, hPl, hQl, h_loc_7240, hV₂, hV₁, h_ne_zero_1096⟩ := hcol
  refine ⟨by simp [hφ.1, hψ.1], ?_⟩
  have form_nonneg_of_mem : constantCoeff n = 0 := by
    have h := congrArg constantCoeff hPl
    simpa [hP.2.1, hP.1, hlo_200] using h.symm
  obtain ⟨u₀, h_mem_1062⟩ : ∃ u : A⟦X⟧, u = 1 - 2 * C W.a₃ * n - 3 * C W.a₆ * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u : A⟦X⟧,
      u = -C W.a₁ - 2 * C W.a₃ * l - 2 * C W.a₄ * n - 6 * C W.a₆ * l * n := ⟨_, rfl⟩
  obtain ⟨finite_index_system_data, hu₂⟩ : ∃ u : A⟦X⟧, u = -C W.a₂ - 2 * C W.a₄ * l - 3 * C W.a₆ * l ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ u : A⟦X⟧, u = 1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3 := ⟨_, rfl⟩
  have hU : ∀ R : A⟦X⟧ × A⟦X⟧, R.2 = l * R.1 + n →
      weierstrass_series_eval_1 W R = u₀ + u₁ * R.1 + finite_index_system_data * R.1 ^ 2 := by
    intro R hR
    rw [weierstrass_series_eval_1, hR, h_mem_1062, hu₁, hu₂]; ring
  have hunit : ∀ R : A⟦X⟧ × A⟦X⟧, satisfies_weierstrass_equation W R → IsUnit (weierstrass_series_eval_1 W R) := by
    intro R hR
    rw [isUnit_iff_constantCoeff]
    simp [weierstrass_series_eval_1, hR.1, hR.2.1]
  have hcu : IsUnit c := by
    rw [isUnit_iff_constantCoeff, hc]
    simp [hlo_200]
  have dif_105 : IsUnit (ternary_quadratic_value (-(P.1 * Q.1 * S.1)) (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1)
      (-(P.1 + Q.1 + S.1)) u₀ u₁ finite_index_system_data) := by
    rw [isUnit_iff_constantCoeff, map_cubic_norm]
    simp [hP.1, hQ.1, hS.1, h_mem_1062, form_nonneg_of_mem, cubic_norm_zero_parameters]
  have h_loc_17711 := congrArg (fun f => derivative f) hV₂
  have h_loc_286 := congrArg (fun f => derivative f) hV₁
  have h_loc_11515 := congrArg (fun f => derivative f) h_ne_zero_1096
  simp only [power_series_derivative_mul, power_series_derivative_square, power_series_derivative_cube, map_add, map_sub, map_neg,
    derivative_C, power_series_derivative_two, power_series_derivative_three, derivative_one] at h_loc_17711 h_loc_286 h_loc_11515
  have h₂ : c * (derivative P.1 + derivative Q.1 + derivative S.1) -
      finite_index_system_data * derivative l * (P.1 + Q.1 + S.1) - (finite_index_system_data * derivative n + u₁ * derivative l) = 0 := by
    rw [hc, hu₁, hu₂]; linear_combination h_loc_17711
  have h₁ : -c * (derivative P.1 * (Q.1 + S.1) + derivative Q.1 * (P.1 + S.1) +
      derivative S.1 * (P.1 + Q.1)) + finite_index_system_data * derivative l * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) -
      (u₁ * derivative n + u₀ * derivative l) = 0 := by
    rw [hc, h_mem_1062, hu₁, hu₂]; linear_combination h_loc_286
  have h₀ : c * (derivative P.1 * Q.1 * S.1 + derivative Q.1 * P.1 * S.1 +
      derivative S.1 * P.1 * Q.1) - finite_index_system_data * derivative l * (P.1 * Q.1 * S.1) -
      u₀ * derivative n = 0 := by
    rw [hc, h_mem_1062, hu₂]; linear_combination h_loc_11515
  have hsum := cubic_coefficient_relations P.1 Q.1 S.1 (derivative P.1) (derivative Q.1)
    (derivative S.1) c (derivative l) (derivative n) u₀ u₁ finite_index_system_data h₂ h₁ h₀
  rw [dif_105.mul_right_eq_zero, hcu.mul_right_eq_zero] at hsum
  have e₁ := hφ.2
  have e₂ := hψ.2
  rw [hU P hPl] at e₁
  rw [hU Q hQl] at e₂
  have h_loc_14659 := hunit P hP
  have h_loc_16678 := hunit Q hQ
  rw [hU P hPl] at h_loc_14659
  rw [hU Q hQl] at h_loc_16678
  rw [hU S h_loc_7240]
  apply (h_loc_14659.mul h_loc_16678).mul_left_cancel
  rw [map_sub, map_neg]
  linear_combination -((u₀ + u₁ * Q.1 + finite_index_system_data * Q.1 ^ 2) * (u₀ + u₁ * S.1 + finite_index_system_data * S.1 ^ 2)) * e₁ -
    ((u₀ + u₁ * P.1 + finite_index_system_data * P.1 ^ 2) * (u₀ + u₁ * S.1 + finite_index_system_data * S.1 ^ 2)) * e₂ - hsum

end Corollaries_1
