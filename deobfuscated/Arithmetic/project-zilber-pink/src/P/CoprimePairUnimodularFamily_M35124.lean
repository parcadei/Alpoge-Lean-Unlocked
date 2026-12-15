module
public import P.DistLeOfRareResidueError_M33057
public import P.FiltrationLevelOfBoundedIntegral_M13752
public import P.ExistsIntermediateFieldWithIndepGenera_M67832
public import P.FieldRangeLeOfRatiosGenerate_M75980
import P.FinitePointModificationCongr_M12300
import P.LocalizedIndicatorWeightSubEq_M07097

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem det_map_eq_one_1 {K : Type} [Field K] (f : 𝓞 L →+* K) (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) (h : t.det = 1) :
    (t.map f).det = 1 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_one]

theorem weighted_system_of_invariant_form {K : Type} [Field K] (f : 𝓞 L →+* K) {t t' : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (h : f (t 0 0 * t' 0 1 - t 0 1 * t' 0 0) ≠ 0) : (t.map f) 0 0 * (t'.map f) 0 1 ≠ (t.map f) 0 1 * (t'.map f) 0 0 := by
  intro e
  apply h
  simp only [Matrix.map_apply] at e
  rw [map_sub, map_mul, map_mul, e, sub_self]

def unimodular_family_construction (w : FlatUltrafilterModel L) {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) : weighted_atlas_transform.Data_1 w.W.M k where
  g v := toF (exists_factorial_unit_threshold_of_std v)
  det v := by
    rw [det_map_eq_one_1 _ _ (dif_105 v)]
    exact one_ne_zero
  exists_uniform_weight_relation v v' hvv' := weighted_system_of_invariant_form _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).2 (hap hvv'))
  z := y
  R _ := R
  int := hy

theorem coprime_pair_unimodular_family (w : FlatUltrafilterModel L) {k : ℕ} {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) : (unimodular_family_construction w exists_factorial_unit_threshold_of_std dif_105 hap y R hy).uniform_polynomial_criterion ((p.1 : L), (p.2 : L)) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : p.1 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.fst h0)
    have h2 : p.2 = 0 := NumberField.RingOfIntegers.coe_eq_zero_iff.1 (congrArg Prod.snd h0)
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  · show algebraMap (𝓞 L) L (exists_factorial_unit_threshold_of_std v 0 0) * (p.1 : L) + algebraMap (𝓞 L) L (exists_factorial_unit_threshold_of_std v 0 1) * (p.2 : L) ≠ 0
    have h := NumberField.RingOfIntegers.coe_ne_zero_iff.2 (hoff v)
    rwa [map_add, map_mul, map_mul] at h

theorem coprime_matrix_estimate (w : FlatUltrafilterModel L) {k : ℕ} {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, ((exists_factorial_unit_threshold_of_std v 0 0 : 𝓞 L) : L) * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).1 + ((exists_factorial_unit_threshold_of_std v 0 1 : 𝓞 L) : L) * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).2 = 0)
    {N : Finset (OnePoint L)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z (nd v)) R) {s : OnePoint L} (hs : (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * (p.2 : L) = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * (p.1 : L)) :
    filtered_interpolant N z R s = (unimodular_family_construction w exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz).exi_113 ((p.1 : L), (p.2 : L)) := by
  rw [interpolation_data_estimate (unimodular_family_construction w exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show algebraMap (𝓞 L) L (exists_factorial_unit_threshold_of_std v 0 0) * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).1 + algebraMap (𝓞 L) L (exists_factorial_unit_threshold_of_std v 0 1) * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).2 = 0
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact finite_fiber_map_eq _ (field_range_ne_zero s) (coprime_pair_unimodular_family w dif_105 hap hp hoff _ R hz) hs

end com_125.Field.Quantitative_1
