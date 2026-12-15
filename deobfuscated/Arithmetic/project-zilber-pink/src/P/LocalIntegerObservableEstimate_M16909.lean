module
public import P.PrimeWeightScaleBound_M99648
public import P.EvalWeightedHomogeneousScale_M70872
public import P.EventuallyPlaneIntegralEstimate_M47195
public import P.UniformizationOfEncodingBounds_M64431

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem FlatUltrafilterModel.local_integer_observable_estimate {w : FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {q₁ : ℕ} [NeZero q₁]
    (h_loc_15316 : EncodingSizeBounds ω S 1 (fun _ : Unit => q₁)) {Z : characteristic_locus → ZMod q₁} (int_109 : siegel_uniformization_1 Z) {V₂ : characteristic_locus → ℤ} (hV₂ : Loc V₂)
    {f g : Nat.Primes → ℝ → ℝ≥0} (h_loc_10566 : prime_family_estimate ω S 1 (fun P (_ : Unit) => profile_sequence (f P)))
    (hst : prime_family_estimate ω S 1 (fun P => Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P))))
    (hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → characteristic_locus → ZMod ((P : ℕ) ^ 1)),
      prime_power_residue_condition_1 (local_component_lifting S) (Sum.elim E E') (Sum.elim (fun _ => exists_uniform_adjoint_residual_bound Z) (fun _ => V₂)) ∧
        Indep (fun o α => E' α o) (exi_114 (fun o (_ : Unit) => exists_uniform_adjoint_residual_bound Z o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1)
    (h : w.prime_weight_estimate_1 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P)))
      (Sum.elim (fun _ => exists_uniform_adjoint_residual_bound Z) (fun _ => V₂)) B e) :
    w.BaseChangeCompatibility ω S 1 (fun P (_ : Unit) => profile_sequence (f P)) (fun _ => q₁) (B + S ^ 30) (e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h_le_1128 : siegel_uniformization_1 fun o (_ : Unit) => Z o := siegel_uniformization_comp_equiv int_109 (Equiv.funUnique Unit (ZMod q₁)).symm
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions ω S 1 (fun P (_ : Unit) => profile_sequence (f P)) (fun _ => exists_uniform_adjoint_residual_bound Z) :=
    uniformization_of_encoding_bounds hS h_loc_10566 h_loc_15316 (X := fun _ => Z) h_le_1128
  have h_loc_19421 : Loc (exists_uniform_adjoint_residual_bound Z) := int_109.1.smooth_curve_pair_function fun ω ω' e => by simp [exists_uniform_adjoint_residual_bound, e]
  have integral_polynomial_relation_holds : SublatticeShiftAndTailConditions ω S 1 (fun P => Sum.elim (fun (_ : Unit) => profile_sequence (f P)) (fun (_ : Unit) => profile_sequence (g P)))
      (Sum.elim (fun _ => exists_uniform_adjoint_residual_bound Z) (fun _ => V₂)) := by
    refine ⟨fun α => ?_, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, ?_⟩⟩
    · cases α with
      | inl _ => exact h_loc_19421
      | inr _ => exact hV₂
    · obtain ⟨E, E', hE, -⟩ := hind P hP
      exact ⟨Sum.elim E E', hE⟩
  have hG : (0 : ℝ) ≤ G := by nlinarith [hreg.2.1, hreg.1, pow_pos (by linarith [hreg.1] : (0 : ℝ) < S) 50]
  have h1 := h.drop hreg integral_polynomial_relation_holds global_bound_of_local_estimates hind (by linarith) (by linarith)
  exact FlatUltrafilterModel.coordinate_extension_uniformization h_loc_10566 (X := fun _ => Z) h_le_1128 h1

end com_125
