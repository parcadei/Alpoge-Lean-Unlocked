import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem is_complex_of_primitive_root {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (v : InfinitePlace K) : v.IsComplex := by
  by_contra h
  have hr : v.IsReal := not_isComplex_iff_isReal.mp h
  set ψ : K →+* ℝ := embedding_of_isReal hr with hψ
  have hp : IsPrimitiveRoot (ψ ζ) n := hζ.map_of_injective ψ.injective
  have form_nonneg_of_mem : n ≠ 0 := by omega
  have h1 : |ψ ζ| ^ n = 1 := by rw [← abs_pow, hp.pow_eq_one, abs_one]
  have h2 : |ψ ζ| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) form_nonneg_of_mem).mp h1
  have h3 : ψ ζ ^ 2 = 1 := by rw [← sq_abs, h2, one_pow]
  have h4 : n ∣ 2 := (hp.pow_eq_one_iff_dvd 2).mp h3
  have h5 := Nat.le_of_dvd (by norm_num) h4
  omega

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
