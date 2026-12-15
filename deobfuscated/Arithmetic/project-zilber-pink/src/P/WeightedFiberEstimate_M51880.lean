module
public import P.PadicComplexValuation_M73159
public import P.ArithmeticCompatibilityOfThreeComparis_M91655
public import Mathlib.NumberTheory.NumberField.House

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem is_dense_of_hypotheses : h.W.IsDense :=
  ⟨fun κ _ => Set.eq_univ_of_forall fun S ε hε => h.dense κ S ε hε, ⟨2, two_ne_zero, by norm_num⟩⟩

def height_1 (y : h.W.M.F) : ℝ := -∫ a, h.finite_model_statistic (y.step a)

structure IsRat (y : h.W.M.F) (R B : ℝ) : Prop where
  fin : h.type_a_weight_parity_condition y
  mean : y.mul_volume_ball_le_lintegral_of_circle_average = 0
  range : PrimeLocalAnalysis.filtration_level_condition y R
  ht : h.height_1 y ≤ B

def WeightedFiberEstimate (x : h.W.M.F) (R B e : ℝ) : Prop := ∃ y, h.IsRat y R B ∧ dist y x ≤ e

end Ext

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

structure LocalDivisorSpaces where
  supp : Finset (PadicComplexValuation L)
  n : ∀ p : PadicComplexValuation L, (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X
  compact_chart_density_gluing : ∀ p, (h.exists_alg_closed_valuation_extension p).compact_chart_density_gluing (n p) = 0

def local_divisor_weight (ν : h.LocalDivisorSpaces) (y : h.W.M.F) : ℝ :=
  h.height_1 y - ∑ p ∈ ν.supp, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b y (ν.n p)

structure IntegralUnimodularLifts (k : ℕ) extends weighted_atlas_transform.Data_1 h.W.M k where
  exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  cast : ∀ v, g v = toF (exists_factorial_unit_threshold_of_std v)
  one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1
  fin : ∀ v, h.type_a_weight_parity_condition (z v)
  H : ℕ
  one_le : 1 ≤ H
  bound : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ H

def IntegralUnimodularLifts.IsValuationRingSpecialization {h : MaskedCoefficientBounds L} {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res p.1.P).M k) : Prop :=
  (∀ v, E'.g v = (E.exists_factorial_unit_threshold_of_std v).map p.1.ι) ∧ (∀ v, E'.z v = h.map_105 p (E.z v)) ∧ E'.R = E.R

end MaskedCoefficientBounds

end com_125.Field
