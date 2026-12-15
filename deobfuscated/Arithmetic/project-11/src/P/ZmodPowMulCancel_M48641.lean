import P.PrimeFactorSumEqLogNatAbs_M98938
import P.AdaptedCoefficientsReindex_M61457
import P.DifferentialCoverTransform_M70656
import P.SiegelUniformizationOfFamily_M15248
import P.SingleOneLeOne_M02721
import P.BoundInf_M43649

namespace ExplicitBounds_1.RationalUltrascale

theorem zmod_pow_mul_cancel {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  push_cast at h₂ ⊢
  rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]

end ExplicitBounds_1.RationalUltrascale
