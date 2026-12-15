module

public import P.AnalyticOnLaplaceTransform_M07941
public import P.EventuallySubLeExpDecay_M01728
public import P.RiemannZetaNeZeroOfMemUnit_M47825
public import P.AnalyticAtZetaAuxiliary_M58427

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem riemann_zeta_add_one_ne_zero {σ : ℝ} (hσ : -1 / 2 < σ) :
    riemannZeta ((σ : ℂ) + 1) ≠ 0 := by
  rcases le_or_gt 0 σ with h0 | h0
  · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  · have hc : (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact riemann_zeta_ne_zero_of_mem_unit (by linarith) (by                  linarith)

end com_125
