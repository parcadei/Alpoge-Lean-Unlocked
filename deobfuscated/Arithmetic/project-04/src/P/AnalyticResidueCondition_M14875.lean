module
public import P.AnalyticTruncationOrder_M64584

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily

open AbcStatement_1

private lemma analytic_at_weierstrass_p (Λ : PeriodPair) {w : ℂ} (hw : w ∉ Λ.lattice) :
    AnalyticAt ℂ Λ.weierstrassP w :=
  Λ.differentiableOn_weierstrassP.analyticAt (Λ.isClosed_lattice.isOpen_compl.mem_nhds hw)

theorem analytic_residue_condition : analytic_at_period_matrix_sum_off_lattice := by
  intro p _ Λ c z hz
  have factor : ∀ (i : Fin 2) (a : Fin 2 → ZMod p),
      AnalyticAt ℂ (fun w : Fin 2 → ℂ => Λ.weierstrassP (w i + scaled_period_vector Λ a)) z := by
    intro i a
    have affine : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w i + scaled_period_vector Λ a) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z |>.add
        analyticAt_const
    exact AnalyticAt.comp (f := fun w : Fin 2 → ℂ => w i + scaled_period_vector Λ a)
      (analytic_at_weierstrass_p Λ (hz i a)) affine
  unfold period_matrix_sum
  exact Finset.analyticAt_fun_sum _ fun m _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => factor i (m i))

end Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily
