module
public import P.GaloisScaleData_M64671
public import P.OnePointFactorNeZero_M98421

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisFixedField

theorem incidence_integer_bound (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, weighted_incidence_operator ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨-c, by simp [weighted_incidence_operator], by simp⟩
  · exact ⟨0, by simp [weighted_incidence_operator], by omega⟩
  · exact ⟨1, by simp [weighted_incidence_operator], by omega⟩

theorem house_int_cast_1 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def integral_unimodular_lifts_1 (w : FlatUltrafilterModel L) {k : ℕ} (cN : Fin k → ℤ) (D : weighted_atlas_transform.Data_1 w.W.M k)
    (hg : ∀ v, D.g v = toF (weighted_incidence_operator ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.type_a_weight_parity_condition (D.z v)) (hk : 1 ≤ k) :
    w.IntegralUnimodularLifts k where
  toData_1 := D
  exists_factorial_unit_threshold_of_std v := weighted_incidence_operator ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [weighted_incidence_operator, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := incidence_integer_bound (L := L) (cN v) i l
    rw [hx, house_int_cast_1]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

end GaloisFixedField

end com_125.Field.Quantitative_1.GaloisDistributions
