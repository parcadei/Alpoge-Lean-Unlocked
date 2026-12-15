module

public import P.DisjointAverageNormDistBounds_M85473

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MetricConfigurations

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem smul_foldr_add (t : ℝ≥0) (l : List X) :
    t • l.foldr (· ⊞₂ ·) 0 = (l.map (t • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show t • (0 : X) = 0
    rw [← MetricCone.zero_smul' (0 : X), smul_smul, mul_zero]
  | cons x l ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, smul_metric_cone_box, ih]

theorem smul_finset_sum_character_2 {σ : Type} (t : ℝ≥0) (s : Finset σ) (u : σ → X) :
    t • prime_power_fiber_scaling_finset_sum s u = prime_power_fiber_scaling_finset_sum s fun i => t • u i := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [smul_foldr_add, List.map_map]
  rfl

theorem foldr_zero_of_forall_zero (l : List X) (h : ∀ x ∈ l, x = 0) : l.foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, h x (by simp), ih fun y hy => h y (by simp [hy]), zero_box_add_1]

theorem single_index_action_apply {σ : Type} (u : σ → X) (a : σ) (l : List σ) (hl : l.Nodup) (ha : a ∈ l)
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) : (l.map u).foldr (· ⊞₂ ·) 0 = u a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.map_cons, List.foldr_cons]
    rw [List.nodup_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [foldr_zero_of_forall_zero _ fun y hy => ?_, box_zero_eq_top]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hu i (by simp [hi]) fun h => hl.1 (h ▸ hi)
    · rw [hu x (by simp) hx, zero_box_add_1]
      exact ih hl.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm hx)) fun i hi => hu i (by simp [hi])

end MetricConfigurations

namespace ArithmeticMeasureIndices

variable {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices)

def ExtendedAuxiliaryPolynomialBounds (w : Fin F.M → ℝ≥0) : E.w.W.M.F := prime_power_fiber_scaling_finset_sum Finset.univ fun j => w j • F.arithmetic_analytic_parametrization_base_change j

theorem auxiliary_bound_one : F.ExtendedAuxiliaryPolynomialBounds 1 = F.C := by
  unfold ExtendedAuxiliaryPolynomialBounds C
  exact finset_sum_character_congr_1 fun j _ => by rw [Pi.one_apply, one_smul]

theorem auxiliary_bounds_const_inv : F.ExtendedAuxiliaryPolynomialBounds (fun _ => (F.M : ℝ≥0)⁻¹) = F.FilteredCoefficientConditions := by
  unfold ExtendedAuxiliaryPolynomialBounds FilteredCoefficientConditions C
  rw [MetricConfigurations.smul_finset_sum_character_2]

theorem auxiliary_bounds_single (j : Fin F.M) : F.ExtendedAuxiliaryPolynomialBounds (Pi.single j 1) = F.arithmetic_analytic_parametrization_base_change j := by
  unfold ExtendedAuxiliaryPolynomialBounds
  unfold prime_power_fiber_scaling_finset_sum
  refine (MetricConfigurations.single_index_action_apply _ j _ (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ _))
    fun i _ hi => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hi, MetricCone.zero_smul']
  · rw [Pi.single_eq_same, one_smul]

theorem smul_auxiliary_polynomial_bounds (t : ℝ≥0) (w : Fin F.M → ℝ≥0) : t • F.ExtendedAuxiliaryPolynomialBounds w = F.ExtendedAuxiliaryPolynomialBounds (t • w) := by
  unfold ExtendedAuxiliaryPolynomialBounds
  rw [MetricConfigurations.smul_finset_sum_character_2]
  exact finset_sum_character_congr_1 fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

end ArithmeticMeasureIndices

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
