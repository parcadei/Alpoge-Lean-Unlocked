module

public import P.AffineRatioCoverPointCoordinates_M24388
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.PrimeAverages_1
open UnitAddTorus MeasureTheory

namespace fourier_cardinality_bound

theorem fourier_neg_frequency {d : Type*} [Fintype d] (m : d → ℤ) (t : UnitAddTorus d) :
    mFourier (-m) t = mFourier m (-t) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, neg_smul, smul_neg]

theorem torus_volume_is_probability {d : Type*} [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
  ⟨by simp [volume_pi, Measure.pi_univ, AddCircle.measure_univ]⟩

theorem torus_volume_neg {d : Type*} [Fintype d] :
    (volume : Measure (UnitAddTorus d)).neg = volume :=
  have := torus_volume_is_probability (d := d)
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)).neg :=
    ⟨by rw [Measure.neg_apply, Set.neg_univ, measure_univ]⟩
  have : (volume : Measure (UnitAddTorus d)).neg.IsAddHaarMeasure :=
    (AddEquiv.neg (UnitAddTorus d)).isAddHaarMeasure_map volume continuous_neg continuous_neg
  Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem torus_exp_sum_image_neg (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) :
    torus_exp_sum (I.image fun n => -n) a t = torus_exp_sum I (fun n => a (-n)) (-t) := by
  unfold torus_exp_sum
  rw [Finset.sum_image fun x _ y _ h => neg_injective h]
  refine Finset.sum_congr rfl fun n _ => ?_
  have wed_100 : (![-n, (-n) ^ 3] : Fin 2 → ℤ) = -![n, n ^ 3] := by
    ext i
    fin_cases i <;> simp [Odd.neg_pow (by decide : Odd 3)]
  rw [wed_100, fourier_neg_frequency]

end fourier_cardinality_bound

open fourier_cardinality_bound in
theorem fourier_cardinality_bound_1 : fourier_cardinality_bound := by
  intro I a
  have : (volume : Measure (UnitAddTorus (Fin 2))).IsNegInvariant := ⟨torus_volume_neg⟩
  simp_rw [torus_exp_sum_image_neg]
  exact integral_neg_eq_self (fun t => ‖torus_exp_sum I (fun n => a (-n)) t‖ ^ 8) volume

end w_arith.PolynomialMeasure_10.PrimeAverages_1
