import Mathlib
import P.NumberFieldNormBound_M08264

namespace Deduction_1

namespace SchemeSetting_1

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem abs_norm_eq_prime_pow_order (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (h_loc_6042 : ¬ p ∣ N) (wed_100 : (p : 𝓞 K) ∈ v.asIdeal) :
    Ideal.absNorm v.asIdeal = p ^ orderOf (p : ZMod N) := by
  have : Fact p.Prime := ⟨hp⟩
  have : v.asIdeal.IsPrime := v.isPrime
  have : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
    (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
      (by simpa using wed_100)
  rw [← Ideal.pow_inertiaDeg p v.asIdeal,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K v.asIdeal h_loc_6042]

end SchemeSetting_1

end Deduction_1
