module

public import P.HeckeHeightMulNormSq_M95814
public import P.SumInvModularWeightLe_M52169

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

theorem sum_hecke_height_le {m : ℕ} (hm : 0 < m) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hτ2 : τ.im ≤ 2) :
    ∑ x ∈ hecke_representatives m, modular_height_1 (hecke_action x τ) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) := by
  classical
  have key : ∀ x ∈ hecke_representatives m, ∃ w : ℤ × ℤ, w ≠ 0 ∧
      modular_height_1 (hecke_action x τ) * ‖(w.1 : ℂ) * (x.1 * τ + x.2.1) + w.2 * x.2.2‖ ^ 2 =
        m * τ.im := by
    intro x hx
    obtain ⟨c, e, hce, h⟩ := hecke_height_mul_norm_sq hx τ
    exact ⟨(c, e), hce, h⟩
  choose! w hw0 hw using key
  have hpos : (0 : ℝ) < m * τ.im := mul_pos (by exact_mod_cast hm) τ.im_pos
  calc ∑ x ∈ hecke_representatives m, modular_height_1 (hecke_action x τ)
      = ∑ x ∈ hecke_representatives m,
          m * τ.im / ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have eva_108 : ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 ≠ 0 := by
          intro h0
          have := hw x hx
          rw [h0, mul_zero] at this
          exact hpos.ne' this.symm
        rw [eq_div_iff eva_108, hw x hx]
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        sum_hecke_ratios_le hm hτ hτ2 w hw0

end PolynomialMinor
