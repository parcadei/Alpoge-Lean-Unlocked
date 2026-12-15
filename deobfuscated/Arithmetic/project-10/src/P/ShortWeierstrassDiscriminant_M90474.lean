module

public import P.WeierstrassInvariant_M24438
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

def rational_short_curve (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

theorem short_weierstrass_discriminant (A B : ℤ) : (rational_short_curve A B).Δ = -16 * weierstrass_invariant A B := by
  simp [rational_short_curve, weierstrass_invariant, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

theorem j_eq_prime_measure (A B : ℤ) [(rational_short_curve A B).IsElliptic] :
    (rational_short_curve A B).j = local_rational_factor A B := by
  have h : (rational_short_curve A B).Δ ≠ 0 := (rational_short_curve A B).isUnit_Δ.ne_zero
  have h2 : (weierstrass_invariant A B : ℚ) ≠ 0 := by rw [short_weierstrass_discriminant] at h; simpa using h
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', short_weierstrass_discriminant,
    local_rational_factor]
  simp [rational_short_curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

theorem prime_measure_eq_zeta_ten : (prime_measure_scale_1 : ℂ) = riemannZeta 10 := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), prime_measure_scale_1]
  push_cast
  refine tsum_congr fun n => ?_
  rw [show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

theorem square_dvd_integer_pair_modulus (A B : ℤ) (hD : weierstrass_invariant A B ≠ 0) :
    integral_height A B ^ 2 ∣ integer_pair_modulus A B := by
  unfold integral_height integer_pair_modulus
  rw [← Finset.prod_pow]
  have hm : ∀ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors, (p : ℤ) ∣ A ∧ (p : ℤ) ∣ B :=
    fun p hp =>
      ⟨Int.natCast_dvd.2 ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)),
        Int.natCast_dvd.2 ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _))⟩
  rw [Finset.prod_congr rfl (g := fun p : ℕ => if (p : ℤ) ∣ A then p ^ 2 else p)
    fun p hp => by simp [(hm p (Finset.mem_filter.1 hp).1).1]]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  obtain ⟨h1, h2, _⟩ := Finset.mem_filter.1 hp
  refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors h1, ?_,
    Int.natAbs_ne_zero.2 hD⟩, h2⟩
  refine Int.natCast_dvd.1 (dvd_add ?_ ?_)
  · exact (dvd_pow (hm p h1).1 (by norm_num)).mul_left _
  · exact (dvd_pow (hm p h1).2 (by norm_num)).mul_left _

end Corollaries_1.PrimeWeights_3
