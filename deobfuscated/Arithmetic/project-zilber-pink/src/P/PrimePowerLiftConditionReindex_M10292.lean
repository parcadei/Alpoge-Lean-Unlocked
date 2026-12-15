module
public import P.ErrorBoundTransform_M77087
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone

theorem modular_event_bound.prime_power_lift_condition_reindex {m : ℕ} [NeZero m] {τ : ℝ} {E : characteristic_locus → ZMod m} {V : characteristic_locus → ℤ} (h : modular_event_bound τ E V) (hV : Loc V)
    (g : residue_coordinate_space) : modular_event_bound τ (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g V) := by
  refine ⟨h.1.prime_power_lift_condition_reindex g, ?_⟩
  have hA : Loc fun ω => E ω ≠ derivation_residue_set m V ω := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, blo_104⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := blo_104 fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [derivation_residue_set, h1, h2]
  have e : (fun ω => Ari_102.PrimeLocalAnalysis.prime_power_lift_condition_reindex g E ω ≠ derivation_residue_set m (Ari_102.PrimeLocalAnalysis.prime_power_lift_condition_reindex g V) ω) =
      Ari_102.PrimeLocalAnalysis.prime_power_lift_condition_reindex g (fun ω => E ω ≠ derivation_residue_set m V ω) := rfl
  rw [e, frame_matrix_reindex_eq g hA]
  exact h.2

theorem FlatUltrafilterModel.residue_smul_dist_eq (w : FlatUltrafilterModel) (P : Nat.Primes) (g : residue_coordinate_space) (y : w.A.M.F) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bounded_on_fundamental_interval (P : ℕ) (mat_100 P γ)) {e : characteristic_locus → ZMod (P : ℕ)} (he : siegel_uniformization_1 e) :
    dist (w.A.map_105 P (g • y)) (w.indicator_transform_at_six P γ e) = dist (w.A.map_105 P y) (w.indicator_transform_at_six P γ (prime_power_lift_condition_reindex g⁻¹ e)) := by
  have hb : g⁻¹ • w.indicator_transform_at_six P γ e = w.indicator_transform_at_six P γ (prime_power_lift_condition_reindex g⁻¹ e) := by
    unfold FlatUltrafilterModel.indicator_transform_at_six
    rw [← Core.map_smul_residue, (w.digits P).eqv _ hγ g⁻¹ e he]
  rw [map_to_residue_field_smul, ← smul_inv_smul g (w.indicator_transform_at_six P γ e), hb, _root_.dist_smul]

end com_125
