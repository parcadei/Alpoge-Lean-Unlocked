module
public import P.LocalResidueDistanceBound_M84910
public import P.LocalComponentEq_M96869

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

def weighted_local_divisor_spaces (Ps : Finset Nat.Primes) (X : ∀ α, characteristic_locus → ZMod (q α)) (s : Nat.Primes → σ → ℝ≥0) :
    DenseRationalPlaceSystem.LocalDivisorSpaces w.A :=
  local_divisor_spaces_1 Ps fun P => exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) (s P)

theorem prime_weight_majorant_estimate (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, characteristic_locus → ZMod (q α)}
    (hX : siegel_uniformization_1 fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0) (valuation_weight_1 : Nat.Primes → ℝ)
    (hs : ∀ P α, (s P α : ℝ) ≤ valuation_weight_1 P) {z : ℝ} (hz : ∀ α, Real.log (q α) ≤ z) :
    local_divisor_measure (weighted_local_divisor_spaces w (Ω := Ω) (v := v) Ps X s) ≤
      ∑ P ∈ Ps, Real.log P * (valuation_weight_1 P * Real.sqrt (Fintype.card σ * z)) := by
  unfold weighted_local_divisor_spaces
  refine local_divisor_measure_le _ _ fun P hP => ?_
  have h1 := local_residue_distance_bound w hq hX P (s P) (hs P) hz
  rw [(w.A.pl P).dist_basepoint_eq_filtration_value] at h1
  have h2 : isi_100 (exists_iterate_close_to_constant w.A.toNormalizedMeasureAction (fun α => residue_pair_1 P (Ω α) (v α) (X α)) (s P)).exists_maximal_ideal_of_valuation ≤
      |valuation_weight_1 P| * Real.sqrt (Fintype.card σ * z) := by
    have h3 := Real.abs_le_sqrt (h := h1)
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h3
    exact le_trans (le_abs_self _) h3
  rcases isEmpty_or_nonempty σ with he | eva_108
  · have h0 : (Fintype.card σ : ℝ) = 0 := by simp
    rw [h0, zero_mul, Real.sqrt_zero, mul_zero] at h2 ⊢
    exact h2
  · obtain ⟨α₀⟩ := eva_108
    have hM : 0 ≤ valuation_weight_1 P := le_trans (NNReal.coe_nonneg _) (hs P α₀)
    rwa [abs_of_nonneg hM] at h2

theorem uniform_prime_set_estimate (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (characteristic_locus → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, siegel_uniformization_1 X → (S α X).mul_volume_ball_le_lintegral_of_circle_average = 0) {X : ∀ α, characteristic_locus → ZMod (q α)}
    (hX : siegel_uniformization_1 fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0)
    (valuation_weight_1 : Nat.Primes → ℝ≥0) (hs : ∀ P α, s P α ≤ valuation_weight_1 P) (r : ℕ) (hr : 1 ≤ r) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ P ∈ Ps, ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ P ∈ Ps, ∀ α, (P : ℝ) / Ω α ≤ τ)
    (h_loc_17262 : τ ≤ 1 / 4) (hnorm : ∀ α, isi_100 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ P ∈ Ps, ∀ α (Δ : Type) [Fintype Δ] (Z : characteristic_locus → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (valuation_of_directional_difference (X α) (κ ∘ Z)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (S α (X α) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : characteristic_locus → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z))
    (h_loc_8795 : ∀ α, matrix_family_bilinear_form (S α (X α)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (change_modulus_1 (Ω α) (v α) (X α))) ≤ κ₂) :
    polynomial_sum_bound (weighted_local_divisor_spaces w (Ω := Ω) (v := v) Ps X s) (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => S α (X α)) ⊞₂
             ((2 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)) -
        2 * polynomial_sum_bound (weighted_local_divisor_spaces w (Ω := Ω) (v := v) Ps X s)
          ((r : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)) ≤
      ∑ P ∈ Ps, Real.log P * (∑ α, (s P α : ℝ) * Real.log P +
        valuation_weight_1 P * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * exists_uniform_approximation_exponent (2 * τ) T))) +
        2 * isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω α => change_modulus_1 (Ω α) (v α) (X α) ω)).exists_maximal_ideal_of_valuation) := by
  classical
  unfold polynomial_sum_bound weighted_local_divisor_spaces
  rw [local_divisor_spaces_support, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [local_component_eq _ hP]
  set t : σ → ℝ≥0 := fun α => s P α / valuation_weight_1 P with h_arg_10601
  have hst : s P = valuation_weight_1 P • t := by
    funext α
    simp only [h_arg_10601, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (valuation_weight_1 P) 0 with h0 | h0
    · have h := hs P α
      rw [h0] at h ⊢
      simpa using le_antisymm h zero_le
    · rw [mul_div_cancel₀ _ h0]
  have mem_base_of_mem_dvr_localizations : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hs P α) zero_le
  have height_linear_forms_le := centered_equivariant_residue_bound w hq S hS hS0 hX P (s P) t (valuation_weight_1 P) hst mem_base_of_mem_dvr_localizations r hr (hT P hP) (hτ P hP) h_loc_17262 hnorm
    (hshift P hP) hpos h_loc_8795
  have hei_109 := weighted_log_sum_le w hq hX P (s P) (r : ℝ≥0)
  have exh_100 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have e : ∑ α, (s P α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) =
      ∑ α, (s P α : ℝ) * Real.log P + 2 * ((r : ℝ≥0) : ℝ) * ∑ α, (s P α : ℝ) * Real.log (v α) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    push_cast
    ring
  rw [e] at height_linear_forms_le
  have h1 := mul_le_mul_of_nonneg_left height_linear_forms_le exh_100
  have h2 := mul_le_mul_of_nonneg_left hei_109 exh_100
  nlinarith [h1, h2]

end com_125
