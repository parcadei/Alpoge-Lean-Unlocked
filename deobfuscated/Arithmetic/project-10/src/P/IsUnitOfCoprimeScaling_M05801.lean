module

public import P.PadicCurveRelation_M58766

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 WeierstrassCurve

private theorem is_unit_of_coprime_scaling {A B A' B' d n : ℤ} (h_loc_10644 : szpiro_pair_condition A' B')
    (hcop : IsCoprime d n) (h4 : d ^ 4 * A = n ^ 4 * A') (abv_100 : d ^ 6 * B = n ^ 6 * B') :
    IsUnit d := by
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
  have h_loc_7102 : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
  have hpn : IsCoprime (p : ℤ) n := hcop.of_isCoprime_of_dvd_left h_loc_7102
  refine h_loc_10644 p hp ⟨(hpn.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left ?_,
    (hpn.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left ?_⟩
  · rw [← h4]; exact (pow_dvd_pow_of_dvd h_loc_7102 4).mul_right A
  · rw [← abv_100]; exact (pow_dvd_pow_of_dvd h_loc_7102 6).mul_right B

private theorem int_unit_fourth {d : ℤ} (hd : IsUnit d) : d ^ 4 = 1 := by
  rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, Int.isUnit_sq hd, one_pow]

private theorem int_unit_sixth {d : ℤ} (hd : IsUnit d) : d ^ 6 = 1 := by
  rw [show d ^ 6 = (d ^ 2) ^ 3 by ring, Int.isUnit_sq hd, one_pow]

private theorem szpiro_pair_eq_of_variable_change {A B A' B' : ℤ} (h_loc_10644 : szpiro_pair_condition A B)
    (h_loc_13533 : szpiro_pair_condition A' B') (C : VariableChange ℚ)
    (hC : C • curve_of_invariants A' B' = curve_of_invariants A B) : A = A' ∧ B = B' := by
  have h₁ := congrArg WeierstrassCurve.a₁ hC
  have h₂ := congrArg WeierstrassCurve.a₂ hC
  have h₃ := congrArg WeierstrassCurve.a₃ hC
  have h₄ := congrArg WeierstrassCurve.a₄ hC
  have h₆ := congrArg WeierstrassCurve.a₆ hC
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, curve_of_invariants] at h₁ h₂ h₃ h₄ h₆
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have hs : C.s = 0 := by simpa [hu] using h₁
  have hr : C.r = 0 := by simpa [hu, hs] using h₂
  have ht : C.t = 0 := by simpa [hu, hr] using h₃
  set v : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hA : (A : ℚ) = v ^ 4 * A' := by simpa [hr, hs, ht] using h₄.symm
  have hB : (B : ℚ) = v ^ 6 * B' := by simpa [hr, hs, ht] using h₆.symm
  have wed_100 : v * v.den = v.num := Rat.mul_den_eq_num v
  have h4 : (v.den : ℤ) ^ 4 * A = v.num ^ 4 * A' := by
    have : (v.den : ℚ) ^ 4 * A = (v.num : ℚ) ^ 4 * A' := by
      rw [hA, ← wed_100]; ring
    exact_mod_cast this
  have abv_100 : (v.den : ℤ) ^ 6 * B = v.num ^ 6 * B' := by
    have : (v.den : ℚ) ^ 6 * B = (v.num : ℚ) ^ 6 * B' := by
      rw [hB, ← wed_100]; ring
    exact_mod_cast this
  have hcop : IsCoprime (v.den : ℤ) v.num :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using v.reduced.symm.gcd_eq_one)
  have hd := is_unit_of_coprime_scaling h_loc_13533 hcop h4 abv_100
  have hn := is_unit_of_coprime_scaling h_loc_10644 hcop.symm h4.symm abv_100.symm
  rw [int_unit_fourth hd, int_unit_fourth hn] at h4
  rw [int_unit_sixth hd, int_unit_sixth hn] at abv_100
  exact ⟨by simpa using h4, by simpa using abv_100⟩

theorem rational_model_prime_condition : weierstrass_prime_condition_2 := by
  intro A B A' B' h_loc_10644 h_loc_13533 h
  obtain ⟨C, hC⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  exact szpiro_pair_eq_of_variable_change h_loc_10644 h_loc_13533 C hC

end Corollaries_1.ConductorCount_1
