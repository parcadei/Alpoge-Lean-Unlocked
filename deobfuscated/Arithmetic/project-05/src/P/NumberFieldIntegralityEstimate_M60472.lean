module
public import P.IntegralCoefficientBounds_M95185

@[expose] public section

namespace Corollaries_1.intermediate_field_valuation_extension_condition

theorem number_field_integrality_estimate_1 : number_field_valuation_condition_134 := by
  rintro c m - ⟨y, hy⟩ p hp projection_intertwines_matrix hpc
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpy : (p : ℤ) ∣ y := hp'.dvd_of_dvd_pow (n := 2) (by
    rw [sq, ← hy]
    exact dvd_mul_of_dvd_right projection_intertwines_matrix c)
  have hcop : IsCoprime ((p : ℤ) ^ 2) c :=
    ((Irreducible.coprime_iff_not_dvd hp'.irreducible).mpr hpc).pow_left
  exact hcop.dvd_of_dvd_mul_right (by
    rw [mul_comm, hy, ← sq]
    exact pow_dvd_pow_of_dvd hpy 2)

end Corollaries_1.intermediate_field_valuation_extension_condition
