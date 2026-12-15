module
public import P.BaseChangeCompatibility_M95510
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.UniformFamilyIntegralBound_M08896
import P.SqrtLogLeCubicSub_M39198
import P.ResidueErrorMapEq_M45951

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

theorem FlatUltrafilterModel.prime_uniformization_estimate_1 (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L} (ht : w.SublatticeShiftAndTailConditions ω S n a V) {P : Nat.Primes}
    (hP : P ∈ ω.S) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 fun o α => E α o) :
    isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E) ≤ S ^ 2 := by
  obtain ⟨-, hcard, htP⟩ := ht
  obtain ⟨hst, hb, hnl, -⟩ := htP P hP
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg _) hcard
  have h := w.exists_derivation_over_algebraic_extension.uniform_family_integral_bound P (ω.seven_le_mem P hP) hst (ϱ := S.toNNReal)
    (fun α μ _ => by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]; exact hb α 0 μ) hE
  rw [Real.coe_toNNReal _ hS0] at h
  have exh_100 : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have height_bound_prod : (Fintype.card σ : ℝ) * n * Real.log P ≤ S * S := by
    rw [mul_assoc]; exact mul_le_mul hcard hnl exh_100 hS0
  have hsq : Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ S := by
    calc Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ Real.sqrt (S * S) := Real.sqrt_le_sqrt height_bound_prod
      _ = S := Real.sqrt_mul_self hS0
  calc isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E) ≤ S * Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) := h
    _ ≤ S * S := mul_le_mul_of_nonneg_left hsq hS0
    _ = S ^ 2 := by ring

theorem FlatUltrafilterModel.rational_prime_residue_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L} (ht : w.SublatticeShiftAndTailConditions ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) {ν : ℝ} (hν : 1 ≤ ν) (h_loc_12526 : ν ≤ S ^ 2)
    (h_loc_6445 : ∀ P ∈ ω.S, ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n), (siegel_uniformization_1 fun o α => E α o) →
      isi_100 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.prime_power_residue_condition_1 P n (4 * local_component_lifting S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ 3 / 2) (has_independent_restrictions : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_loc_8553 : ω.hol_101 (S⁻¹ ^ 9) fun P => dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.prime_weight_estimate ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have h_loc_20897 : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hc := w.rational_point_estimate hreg ht hy hν h_loc_12526 h_loc_6445 E hE hg (by linarith) has_independent_restrictions h_loc_8553
  obtain ⟨y', f, hy', eq_zero_of_rat_mul_integral, hsum, hd⟩ := hc
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) has_independent_restrictions
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, eq_zero_of_rat_mul_integral, hsum, hd⟩
  have : e * (1 + 1 / S) ≤ 3 / 2 * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by norm_num)
  linarith

theorem FlatUltrafilterModel.rational_scale_sum_estimate (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → characteristic_locus → 𝓞 L} (ht : w.SublatticeShiftAndTailConditions ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7)
    (E : (P : Nat.Primes) → σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.prime_power_residue_condition_1 P n (4 * local_component_lifting S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (has_independent_restrictions : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_loc_8553 : ω.hol_101 (S⁻¹ ^ 9) fun P => dist (w.dist_le_of_rare_residue_error P y) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.prime_weight_estimate_1 ω S n a V B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have h_loc_20897 : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hν : (1 : ℝ) ≤ S ^ 2 := by nlinarith
  have hc := w.rational_point_estimate hreg ht hy hν le_rfl (fun P hP E' hle_121 => w.prime_uniformization_estimate_1 ht hP hle_121) E hE hg he
    has_independent_restrictions h_loc_8553
  obtain ⟨y', f, hy', eq_zero_of_rat_mul_integral, hsum, hd⟩ := hc
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, eq_zero_of_rat_mul_integral, hsum, hd⟩
  have hA := sqrt_log_le_cubic_sub hS hν le_rfl
  have : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by linarith)
  nlinarith

end com_125.Field.Quantitative_1
