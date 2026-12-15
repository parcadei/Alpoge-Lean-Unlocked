module

public import P.WeierstrassUniformizationCoordinate_M78254

@[expose] public section

namespace Corollaries_1

open PeriodPair

private theorem period_invariant_eq_zero_of_multiple_root (L : PeriodPair) {e : ℂ}
    (h₁ : 4 * e ^ 3 - L.g₂ * e - L.g₃ = 0) (h₂ : 6 * e ^ 2 - L.g₂ / 2 = 0) :
    period_invariant L = 0 := by
  have hg₂ : L.g₂ = 12 * e ^ 2 := by linear_combination -2 * h₂
  have hg₃ : L.g₃ = -8 * e ^ 3 := by linear_combination -h₁ - e * hg₂
  rw [period_invariant, hg₂, hg₃]
  ring

theorem meromorphic_curve_condition_1 : weierstrass_expansion_condition := by
  intro h_loc_4524 h_loc_1631 L z
  refine ⟨fun hz => ?_, fun hz h_loc_8089 => ?_, fun h_loc_8089 => ?_⟩
  · have hP : meromorphicOrderAt L.weierstrassP z = ((-2 : ℤ) : WithTop ℤ) := by
      rw [L.order_weierstrassP z hz]
      rfl
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hP
  · have han := L.analyticOnNhd_derivWeierstrassP z hz
    have h0 : L.derivWeierstrassP z = 0 := ((h_loc_4524 L).2 z hz).2 h_loc_8089
    have eva_108 : 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 ≠ 0 := fun h =>
      (h_loc_4524 L).1 <| period_invariant_eq_zero_of_multiple_root L
        (by rw [← L.derivWeierstrassP_sq z hz, h0, zero_pow two_ne_zero]) h
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0
      ((h_loc_1631 L z hz).2.deriv ▸ eva_108)]
    rfl
  · have hz : z ∉ L.lattice := fun hz => h_loc_8089 (by rw [two_mul]; exact add_mem hz hz)
    have han := L.analyticOnNhd_derivWeierstrassP z hz
    rw [han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_zero.mpr (mt ((h_loc_4524 L).2 z hz).1 h_loc_8089)]
    rfl

end Corollaries_1
