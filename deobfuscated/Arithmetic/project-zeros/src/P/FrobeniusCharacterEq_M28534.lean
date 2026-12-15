import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.PowMemZpowersPowIff_M01647

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem frobenius_character_eq [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ χ' : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ two_operator_vanishing_principle.ideal_galois_condition K L p →
      χ (two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K L p) = χ' (two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K L p)) : χ = χ' := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨q, hq, hcop, h_loc_2301, u, hu, h_loc_15541⟩ := two_operator_vanishing_principle.exists_maximal_ideal_of_abelian_galois hab g ha
  have hna : ¬ a ≤ q := by
    intro hle
    have h1 : q ⊔ a = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
    rw [sup_eq_left.mpr hle] at h1
    exact hq.ne_top h1
  have key := h q hq hna h_loc_2301
  rw [h_loc_15541] at key
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hu
  rw [← hm, map_pow χ, map_pow χ', key]

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
