module
public import P.BaseChangeCompatibility_M95510
public import P.RatioLeLocalLifting_M92413
import P.BoundedProfileInterpolation_M37267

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
variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Core
variable {P : Nat.Primes} [Fact (P : ℕ).Prime] {W : prime_measure_space_2 (P : ℕ)} [W.IsDense] {D : CommonMeasureFamily W}
  (OrthogonalMatrixSplitting : Ari_102.Pri_101.DerivationEmbeddingInvariance D) {n : ℕ}

theorem local_family_approximation (w : FlatUltrafilterModel L) {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α)) {ϱ : ℝ≥0}
    (h_loc_1054 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)} {V : σ → characteristic_locus → 𝓞 L}
    (hV : ∀ α, Loc (V α)) {τ' : ℝ} (h_loc_6163 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : w.prime_power_residue_condition_1 P n τ' E V) :
    dist (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A fun o α => E α o) (filtration_level_condition_bounded_filtration_map (fun o α => V α o) (Cone.homogeneous_mem_span_of_degree_gt OrthogonalMatrixSplitting n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * int_to_lex_product (2 * τ') (n * Real.log ((P : ℕ) : ℝ)) :=
  bounded_profile_interpolation OrthogonalMatrixSplitting hA h_loc_1054 hE.1 (Loc.wei_100 hV) (f := fun α z => w.pow_100 P n (z α)) h_loc_6163 hτ₁ fun α => hE.2 α

end Core

theorem log_encoding_cost_le (w : FlatUltrafilterModel L) {S G : ℝ} (hS : 100 ≤ S) (hc : w.extension_set_of_finset ≤ S) (hG : 1 ≤ G)
    (exh_100 : Real.log G ≤ S) {N : ℕ} (hN : (N : ℝ) ≤ 2 * S ^ 20) :
    400 * w.extension_set_of_finset * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 :=
  by
  have hS0 : 0 < S := by linarith
  have hlo_200 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have exc_100 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  have hX : 0 ≤ (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) := by positivity
  calc 400 * w.extension_set_of_finset * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      = 400 * w.extension_set_of_finset * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) := by ring
    _ ≤ 400 * S * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ ≤ 400 * S * ((2 * S ^ 20) * (2 * S ^ 3) * (2 * S)) := by gcongr
    _ = 3200 * S ^ 25 := by ring
    _ ≤ S ^ 5 * S ^ 25 := by
        gcongr
        calc (3200 : ℝ) ≤ 100 ^ 5 := by norm_num
          _ ≤ S ^ 5 := by gcongr
    _ = S ^ 30 := by ring

end com_125.Field.Quantitative_1
