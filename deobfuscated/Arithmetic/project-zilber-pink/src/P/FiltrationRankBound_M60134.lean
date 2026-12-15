module
public import P.SubmoduleValueEqLimit_M62837
import P.LiftMatrixTupleSubspace_M93082

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.NumberFieldVolumes_2.GaloisConjugation
open Ari_102 MetricCone PrimeLocalAnalysis
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem filtration_rank_bound (E : h.IntegralUnimodularLifts k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.WeightedSublatticeFiltration E s W) (hk : 1 ≤ k) (n : ℤ) :
    Fin_101.eta_100 (ArithmeticMeasures.unimodular_tuple_subspace E s n (2 * ∑ v, s v + 1)) ≤ (2 * ∑ v, s v + 1) * Fin_101.eta_100 (W (n - 3)) := by
  classical
  have exists_square_parameter_configuration : ∀ (v : Fin k) (m : ℤ) (i : ℕ), i < s v →
      Fin_101.eta_100 ((E.z v).step ((m : ℝ) * s v - i)) ≤ Fin_101.eta_100 (W (m - 2)) := by
    intro v m i hi
    apply Fin_101.ratio_multiplier_mono
    have h1 : (E.z v).step ((m : ℝ) * s v - i) ≤ (E.z v).step (((m - 1 : ℤ) : ℝ) * s v) := by
      apply (E.z v).anti
      have : (i : ℝ) ≤ s v := by exact_mod_cast hi.le
      push_cast
      nlinarith
    have h2 := hW.ge v (m - 1)
    rw [show m - 1 - 1 = m - 2 by ring] at h2
    exact h1.trans h2
  have hsum : ∀ m : ℤ, n - 1 ≤ m →
      ∑ v, ∑ i ∈ Finset.range (s v), Fin_101.eta_100 ((E.z v).step ((m : ℝ) * s v - i)) ≤
        (∑ v, (s v : ℝ)) * Fin_101.eta_100 (W (n - 3)) := by
    intro m hm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ i ∈ Finset.range (s v), Fin_101.eta_100 ((E.z v).step ((m : ℝ) * s v - i))
        ≤ ∑ i ∈ Finset.range (s v), Fin_101.eta_100 (W (n - 3)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (exists_square_parameter_configuration v m i (Finset.mem_range.mp hi)).trans (Fin_101.ratio_multiplier_mono (hW.anti (by omega)))
      _ = (s v : ℝ) * Fin_101.eta_100 (W (n - 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbot : Fin_101.eta_100 (ArithmeticMeasures.unimodular_tuple_subspace E s (n - 2) 1) ≤ Fin_101.eta_100 (W (n - 3)) := by
    let v0 : Fin k := ⟨0, hk⟩
    have hle : ArithmeticMeasures.unimodular_tuple_subspace E s (n - 2) 1 ≤ ArithmeticMeasures.unimodular_coordinate_submodule E v0 ((n - 2) * s v0) 1 := iInf_le _ v0
    refine (Fin_101.ratio_multiplier_mono hle).trans ?_
    unfold ArithmeticMeasures.unimodular_coordinate_submodule
    rw [weighted_atlas_transform.PolynomialMatrixAction.subspace_bound_of_trivial_kernel (weighted_atlas_transform.PolynomialMatrixAction.invertible_matrix_map_bot (weighted_atlas_transform.det_symmetric_power_ne_zero (E.det v0) 1)), weighted_atlas_transform.rank_direct_sum_eq_sum,
      Fin.sum_univ_one]
    apply Fin_101.ratio_multiplier_mono
    have h2 := hW.ge v0 (n - 2)
    rw [show n - 2 - 1 = n - 3 by ring] at h2
    convert h2 using 2
    push_cast
    simp
  have h1 := ArithmeticMeasures.GaloisPolynomials.tuple_subspace_ratio_bound E s (n - 1) (∑ v, s v + 1)
  have h2 := ArithmeticMeasures.GaloisPolynomials.tuple_subspace_ratio_bound E s (n - 2) 1
  rw [show n - 1 + 1 = n by ring] at h1
  rw [show n - 2 + 1 = n - 1 by ring, show 1 + ∑ v, s v = ∑ v, s v + 1 by ring] at h2
  rw [show 2 * ∑ v, s v + 1 = ∑ v, s v + 1 + ∑ v, s v by ring]
  have h3 := hsum n (by omega)
  have h4 := hsum (n - 1) le_rfl
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith

end com_125.Field.NumberFieldVolumes_2.GaloisConjugation
