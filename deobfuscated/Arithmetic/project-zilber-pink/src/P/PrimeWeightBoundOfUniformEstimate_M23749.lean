module
public import P.RationalScaleSumEstimate_M43166
import P.EventuallyAndOfFieldExtensions_M51302

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem FlatUltrafilterModel.prime_weight_estimate_1.prime_weight_bound_of_uniform_estimate {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L} (ht : w.SublatticeShiftAndTailConditions ω S n a V) {B e : ℝ}
    (he : e ≤ 3 / 2) (h : w.prime_weight_estimate_1 ω S n a V B e) {ν : ℝ} (hν : 1 ≤ ν) (h_loc_12526 : ν ≤ S ^ 2)
    (h_loc_6445 : ∀ P ∈ ω.S, ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), (siegel_uniformization_1 fun o α => E α o) →
      isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E) ≤ ν) :
    w.prime_weight_estimate ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hf⟩ := h
  have ht' := ht
  unfold FlatUltrafilterModel.SublatticeShiftAndTailConditions at ht'
  classical
  let E : (P : Nat.Primes) → σ → characteristic_locus → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then ((ht'.2.2 P hP).2.2.2).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.prime_power_residue_condition_1 P n (local_component_lifting S) (E P) V := by
    intro P hP
    have h_loc_5202 : E P = ((ht'.2.2 P hP).2.2.2).choose := dif_pos hP
    rw [h_loc_5202]
    exact ((ht'.2.2 P hP).2.2.2).choose_spec
  have h_loc_6126 : 0 ≤ local_component_lifting S := by unfold local_component_lifting; positivity
  have submodule_criterion_eq : ∀ P ∈ ω.S, w.prime_power_residue_condition_1 P n (4 * local_component_lifting S) (E P) V := by
    intro P hP
    obtain ⟨hu, hpr⟩ := hE P hP
    exact And.intro hu fun α => (hpr α).trans (by linarith)
  have hR : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine w.rational_prime_residue_estimate hreg ht hy hR hν h_loc_12526 h_loc_6445 E submodule_criterion_eq eq_zero_of_rat_mul_integral he hfe ?_
  have hQ : ∀ P ∈ ω.S, dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) ≤ f P + S⁻¹ ^ 2 := by
    intro P hP
    have h1 := hf P hP (E P) (hE P hP)
    have h2 : 0 ≤ S⁻¹ ^ 2 := by positivity
    linarith
  exact indexed_polynomial_family_parameter_condition.hol_101.mono _ (indexed_polynomial_family_parameter_condition.holds_outside_small_exception_of_forall _ hQ) (pow_nonneg (inv_nonneg.mpr hS0) 9)
    fun _ _ hP => hP

end com_125.Field.Quantitative_1
