module

public import P.NumberFieldAbsoluteValueComparison_M76883
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.PrimeAverages_1
open UnitAddTorus MeasureTheory

namespace cubic_fourier_moment_identity_1

theorem cubic_fourier_character_eq_exp (k : ℤ) (x t : ℝ) :
    mFourier ![k, k ^ 3] ((MeasurableEquiv.piFinTwo fun _ => UnitAddCircle).symm
        ((x : UnitAddCircle), (t : UnitAddCircle))) =
      Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t)) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two]
  simp [MeasurableEquiv.piFinTwo]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem integrable_continuous_torus {f : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem torus_integral_eq_unit_square {f : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) :
    ∫ z, f z = ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      f ((MeasurableEquiv.piFinTwo fun _ => UnitAddCircle).symm ((x : UnitAddCircle), (t : UnitAddCircle))) := by
  set e := MeasurableEquiv.piFinTwo fun _ : Fin 2 => UnitAddCircle
  have hp : MeasurePreserving e.symm volume volume := (volume_preserving_piFinTwo _).symm
  rw [← hp.integral_comp' f]
  have hi : Integrable (fun p => f (e.symm p)) :=
    (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_continuous_torus hf)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have h1 : ∀ u : UnitAddCircle, ∫ v, f (e.symm (u, v)) = ∫ t in (0 : ℝ)..1, f (e.symm (u, (t : UnitAddCircle))) :=
    fun u => by simpa using (UnitAddCircle.intervalIntegral_preimage 0 fun v => f (e.symm (u, v))).symm
  simp_rw [h1]
  simpa using (UnitAddCircle.intervalIntegral_preimage 0
    fun u => ∫ t in (0 : ℝ)..1, f (e.symm (u, (t : UnitAddCircle)))).symm

theorem continuous_torus_exp_sum (I : Finset ℤ) (a : ℤ → ℂ) : Continuous (torus_exp_sum I a) := by
  unfold torus_exp_sum
  fun_prop

end cubic_fourier_moment_identity_1

theorem cubic_fourier_moment_identity : cubic_fourier_moment_identity_1 := by
  intro N a
  rw [cubic_fourier_moment_identity_1.torus_integral_eq_unit_square (f := fun z => ‖torus_exp_sum (Finset.Icc (-(N : ℤ)) N) a z‖ ^ 8)
    ((cubic_fourier_moment_identity_1.continuous_torus_exp_sum _ a).norm.pow 8)]
  simp only [torus_exp_sum, cubic_fourier_moment_identity_1.cubic_fourier_character_eq_exp]

end w_arith.PolynomialMeasure_10.PrimeAverages_1
