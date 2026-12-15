module
public import P.GaloisProfileBaseChangeBound_M70160
public import P.EventuallyNormSubFderivLeSecondVariabl_M70818
public import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_power_lift_condition_1.prime_power_lift_condition_reindex {w : FlatUltrafilterModel L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : characteristic_locus → 𝓞 L} (h : w.prime_power_lift_condition_1 P n τ E V) (hV : Loc V) (g : residue_coordinate_space) :
    w.prime_power_lift_condition_1 P n τ (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g V) := by
  refine ⟨h.1.prime_power_lift_condition_reindex g, ?_⟩
  have hA : Loc fun ω => E ω ≠ w.pow_100 P n (V ω) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, blo_104⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := blo_104 fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun ω => Ari_102.PrimeLocalAnalysis.prime_power_lift_condition_reindex g E ω ≠ w.pow_100 P n (Ari_102.PrimeLocalAnalysis.prime_power_lift_condition_reindex g V ω)) =
      Ari_102.PrimeLocalAnalysis.prime_power_lift_condition_reindex g (fun ω => E ω ≠ w.pow_100 P n (V ω)) := rfl
  rw [e, frame_matrix_reindex_eq g hA]
  exact h.2

private theorem residue_projection_equivariant (w : FlatUltrafilterModel L) (P : Nat.Primes) (hP : P ∈ w.GermExpressionBound) (g : residue_coordinate_space) (y : w.W.M.F) :
    w.dist_le_of_rare_residue_error P (g • y) = g • w.dist_le_of_rare_residue_error P y := by
  simp only [FlatUltrafilterModel.dist_le_of_rare_residue_error, dif_pos hP, MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_105]
  refine Mri_100.filtration_ext_of_dense (D := Set.univ) dense_univ fun a _ => ?_
  rw [Mri_100.map_filtration_step, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_step, NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.action_step,
    Mri_100.map_filtration_step]
  simp only [w.residue_specialization_of_le]
  exact w.specialize_action P (w.prime_power_window_2 P hP) (w.ι P hP) g (y.step a)

theorem residue_smul_dist_eq (w : FlatUltrafilterModel L) (P : Nat.Primes) (hP : P ∈ w.GermExpressionBound) (g : residue_coordinate_space) (y : w.W.M.F)
    {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval (P : ℕ) (mat_100 P γ)) {e : characteristic_locus → ZMod (P : ℕ)} (he : siegel_uniformization_1 e) :
    dist (w.dist_le_of_rare_residue_error P (g • y)) (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P γ e) = dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P γ (prime_power_lift_condition_reindex g⁻¹ e)) := by
  have hb : g⁻¹ • w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P γ e = w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P γ (prime_power_lift_condition_reindex g⁻¹ e) := by
    unfold com_125.FlatUltrafilterModel.indicator_transform_at_six
    rw [← Core.map_smul_residue, (w.exists_derivation_over_algebraic_extension.digits P).eqv _ hγ g⁻¹ e he]
  rw [residue_projection_equivariant w P hP g y, ← smul_inv_smul g (w.exists_derivation_over_algebraic_extension.indicator_transform_at_six P γ e), hb]
  exact _root_.dist_smul g _ _

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
