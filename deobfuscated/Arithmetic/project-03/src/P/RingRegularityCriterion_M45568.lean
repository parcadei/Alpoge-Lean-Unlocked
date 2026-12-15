module

public import P.RegularElementInSpanModPrincipal_M11189

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

private lemma mem_non_zero_divisors_of_smul_regular {A : Type} [CommRing A] {x : A}
    (hx : IsSMulRegular A x) : x ∈ nonZeroDivisors A :=
  mem_nonZeroDivisors_iff_right.mpr fun y hy ↦
    hx.right_eq_zero_of_smul (by rw [smul_eq_mul, mul_comm, hy])

theorem ring_regularity_criterion : integral_ideal_compatibility := by
  intro A _ a b ha hb hdvd z ⟨u, m, hu⟩ ⟨v, n, wed_100⟩
  have hinj : Function.Injective (algebraMap A (Localization.Away (a * b))) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_non_zero_divisors_of_smul_regular (ha.mul hb)))
  obtain ⟨t, rfl, -⟩ := hdvd m n u v <| hinj <| by
    rw [map_mul, map_mul, ← hu, ← wed_100]
    ring
  have hunit : IsUnit (algebraMap A (Localization.Away (a * b)) (a ^ m)) :=
    map_pow (algebraMap A (Localization.Away (a * b))) a m ▸
      (IsLocalization.Away.isUnit_of_dvd (a * b) (dvd_mul_right a b)).pow m
  refine ⟨t, hunit.mul_left_inj.mp ?_⟩
  rw [hu, map_mul]
  exact mul_comm _ _

end w_arith.AbelianHeights_1.dedekind_fiber
