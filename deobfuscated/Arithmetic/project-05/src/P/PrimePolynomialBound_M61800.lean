module
public import P.SieveCountBound_M28414

@[expose] public section

namespace w_arith.FinitePolynomialEstimates

theorem prime_polynomial_bound : smooth_number_divisor_in_interval := by
  intro d Y Z hY h_le_8416 int_109
  have has_matrix_derivative_at_ratio : d ≠ 0 := by omega
  have hex : ∃ e, e ∣ d ∧ Y < e := ⟨d, dvd_refl d, h_le_8416⟩
  classical
  set e := Nat.find hex with he
  obtain ⟨hed, h_diff_28⟩ := Nat.find_spec hex
  rw [← he] at hed h_diff_28
  refine ⟨e, hed, h_diff_28, ?_⟩
  have he1 : e ≠ 1 := by omega
  set p := e.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime he1
  have hpe : p ∣ e := Nat.minFac_dvd e
  have h_loc_22801 : p ≤ Z :=
    int_109 p (Nat.mem_primeFactors.2 ⟨hpp, hpe.trans hed, has_matrix_derivative_at_ratio⟩)
  have h_loc_3709 : e / p ∣ d := (Nat.div_dvd_of_dvd hpe).trans hed
  have h_lt_1206 : e / p < e := Nat.div_lt_self (by omega) hpp.one_lt
  have h_le_6392 : e / p ≤ Y := by
    by_contra h
    exact Nat.find_min hex (he ▸ h_lt_1206) ⟨h_loc_3709, by omega⟩
  calc e = e / p * p := (Nat.div_mul_cancel hpe).symm
    _ ≤ Y * Z := Nat.mul_le_mul h_le_6392 h_loc_22801

end w_arith.FinitePolynomialEstimates
