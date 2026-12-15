module
public import P.NonnegativeBoundProfile_M19487

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.GaloisPrimeMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {r n : ℕ}

def restrict_sign_order (I : Set ℝ) (t : SignOrderData r) : SignOrderData r := fun i j => I.indicator (t i j)

theorem sign_order_restrict {I : Set ℝ} (hI : MeasurableSet I) {t : SignOrderData r} (ht : sign_order_condition_1 n t) :
    sign_order_condition_1 n (restrict_sign_order I t) := by
  intro i
  obtain ⟨hm, ⟨has_normalized_inverse_data, h_le_2249⟩, hanti, hz⟩ := ht i
  refine ⟨fun m => (hm m).indicator hI, ⟨has_normalized_inverse_data, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact Set.indicator_apply_le' (fun _ => h_le_2249 m μ) (fun _ => zero_le)
  · exact Set.indicator_le_indicator (hanti m μ)
  · show I.indicator (t i m) = 0
    simp [hz m hm']

theorem measurable_parameter_region (a : ℝ) : MeasurableSet (real_parameter_region a) :=
  measurableSet_le measurable_const measurable_id

theorem measurable_set_bounded_adjoint_indices {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (bou_104 a B e) :=
  (hB.diff (measurable_parameter_region a)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

theorem measurable_set_scale_transform {a lo : ℝ} {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (scale_set_transform a lo B) :=
  ((measurable_parameter_region a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurable_set_bounded_adjoint_indices hB e)).compl

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.GaloisPrimeMeasure
