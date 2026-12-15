module
public import P.PolynomialHeightBound_M37832
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

open Polynomial NNReal

namespace finite_root_condition

theorem coe_nnnorm_complex_int_cast (n : ℤ) : ((‖(n : ℂ)‖₊ : ℝ≥0) : ℝ) = ((|n| : ℤ) : ℝ) := by
  rw [coe_nnnorm, Complex.norm_intCast, Int.cast_abs]

theorem cauchy_bound_le_of_coeff_bound {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    cauchyBound (f.map (Int.castRingHom ℂ)) ≤ (H : ℝ≥0) + 1 := by
  set p := f.map (Int.castRingHom ℂ) with hp
  have hcoeff : ∀ i, ‖p.coeff i‖₊ ≤ (H : ℝ≥0) := by
    intro i
    rw [← NNReal.coe_le_coe, hp, coeff_map, eq_intCast, coe_nnnorm_complex_int_cast, NNReal.coe_natCast]
    exact_mod_cast hH i
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hlc : (1 : ℝ≥0) ≤ ‖p.leadingCoeff‖₊ := by
    rw [hp, leadingCoeff_map_of_injective hinj, ← NNReal.coe_le_coe, eq_intCast, coe_nnnorm_complex_int_cast,
      NNReal.coe_one]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)
  have hsup : Finset.sup (Finset.range p.natDegree) (‖p.coeff ·‖₊) ≤ (H : ℝ≥0) :=
    Finset.sup_le fun i _ => hcoeff i
  unfold cauchyBound
  gcongr
  exact (div_le_self zero_le hlc).trans hsup

end finite_root_condition

theorem finite_root_criterion : finite_root_condition := by
  intro f H hf hH z hz
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have hp : f.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hf
  have scaled_root_bound : (f.map (Int.castRingHom ℂ)).IsRoot z := by
    rwa [IsRoot.def, ← eval₂_eq_eval_map, ← algebraMap_int_eq, ← aeval_def]
  have hlt := scaled_root_bound.norm_lt_cauchyBound hp
  have hle := finite_root_condition.cauchy_bound_le_of_coeff_bound hf hH
  have h : ‖z‖₊ ≤ (H : ℝ≥0) + 1 := hlt.le.trans hle
  have h' := NNReal.coe_le_coe.mpr h
  simpa using h'

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
