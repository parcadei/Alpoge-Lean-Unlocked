module
public import P.DistLeOfApproxMinimizers_M43750
import P.FinsetSumCharacterCongr_M50030
import P.WeightedFiberComparison_M05796
import P.FiniteWeightedFiberBound_M12591
import P.ProjectionSumEqZero_M98436
import P.HomogeneousSpanEqCoreRelation_M00286
import P.FiniteUnionLeSum_M19182
import P.NonnegativeFamilyBoundZero_M69694

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.GaloisRestriction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem separated_basis_coordinate_bound (sc : RationalUltrascale) {X : ℝ} (h_loc_24386 : 0 ≤ X) (hX : X ≤ 1728 * sc.G ^ 6) :
    X / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hep := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by
    rw [div_le_iff₀ (by linarith)]; linarith)
  have hG : (100 : ℝ) ≤ sc.G := hT.trans hle_120
  have hΛ := sc.bound_trans_eq
  rw [div_pow] at hΛ
  refine le_trans ?_ hΛ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h_le_3279 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le he1
  have h_le_4985 : (1728 * 216 : ℝ) ≤ sc.G ^ 14 :=
    calc (1728 * 216 : ℝ) ≤ 100 ^ 14 := by norm_num
      _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
  have h1 : X * sc.e ^ 17 ≤ 1728 * sc.G ^ 6 := (mul_le_of_le_one_right h_loc_24386 h_le_3279).trans hX
  have intermediate_field_integrality_33 : 0 ≤ sc.G ^ 6 := by positivity
  have h2 : X * sc.e ^ 17 * 216 ≤ sc.G ^ 6 * sc.G ^ 14 := by nlinarith
  have h_loc_4200 : 0 ≤ sc.e ^ 3 / 216 := by positivity
  calc X * sc.e ^ 20 = (X * sc.e ^ 17 * 216) * (sc.e ^ 3 / 216) := by ring
    _ ≤ (sc.G ^ 6 * sc.G ^ 14) * (sc.e ^ 3 / 216) := mul_le_mul_of_nonneg_right h2 h_loc_4200
    _ = sc.G ^ 20 * (sc.e / 6) ^ 3 := by ring

set_option maxHeartbeats 800000 in
theorem two_family_card_bound (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {ν : Type} [Fintype ν] [DecidableEq ν] {ι₁ ι₂ : Type}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) {N : ℕ} (hs : s₁.card + s₂.card ≤ N) (hN : 1 ≤ N)
    (e₁ : ι₁ → ν × (L ≃ₐ[ℚ] L)) (e₂ : ι₂ → ν × (L ≃ₐ[ℚ] L))
    (he₁ : ∀ i ∈ s₁, ∀ j ∈ s₁, e₁ i = e₁ j → i = j) (he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e₂ i = e₂ j → i = j)
    (h_mem_1947 : ∀ i ∈ s₁, ∀ j ∈ s₂, e₁ i ≠ e₂ j) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha0 : ∀ α, (∀ i ∈ s₁, e₁ i ≠ α) → (∀ j ∈ s₂, e₂ j ≠ α) → a α = 0) (ha : ∀ α, nonnegative_function_family_bound sc.n (a α))
    {q₁ : ι₁ → ℕ} [∀ i, NeZero (q₁ i)] {q₂ : ι₂ → ℕ} [∀ i, NeZero (q₂ i)] {G₀ e₀ ε₀ : ℝ}
    (J₁ : ∀ i, w.EquivariantApproximation sc.ω (e₁ i).2 (q₁ i) sc.n (a (e₁ i)) G₀ G₀ e₀ sc.τ ε₀)
    (J₂ : ∀ j, w.EquivariantApproximation sc.ω (e₂ j).2 (q₂ j) sc.n (a (e₂ j)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.GeneratedFunctionAlgebra sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z₁ : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q₁ i)) (h_loc_16244 : ∀ i ∈ s₁, siegel_uniformization_1 (Z₁ i))
    (Z₂ : ∀ j, characteristic_locus → mem_of_coordinate_extension w.D (q₂ j)) (h_loc_9389 : ∀ j ∈ s₂, siegel_uniformization_1 (Z₂ j)) (V : ν → characteristic_locus → 𝓞 L)
    (hV₁ : ∀ i ∈ s₁, V (e₁ i).1 = w.conjugate_integer_family 1 (Z₁ i)) (hV₂ : ∀ j ∈ s₂, V (e₂ j).1 = w.conjugate_integer_family 1 (Z₂ j))
    (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (lie_bracket_eq_zero_of_ne : 3600 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_arg_3695 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.extension_set_of_finset * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G) :
    w.galois_approximation_condition sc a V ((prime_power_fiber_scaling_finset_sum s₁ fun i => (J₁ i).Y (Z₁ i)) ⊞₂ prime_power_fiber_scaling_finset_sum s₂ fun j => (J₂ j).Y (Z₂ j)) := by
  rename_i h_mem_1416 _ _
  clear h_mem_1416
  classical
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have hep := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hc1 : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans hdc
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith
  have log_size_le : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_1119 : (0 : ℝ) < N := by linarith
  have h_loc_5520 : (0 : ℝ) < G₀ := by linarith
  have hs₁ : s₁.card ≤ N := le_trans (Nat.le_add_right _ _) hs
  have hs₂ : s₂.card ≤ N := le_trans (Nat.le_add_left _ _) hs
  obtain ⟨K, h_loc_10744⟩ : ∃ K : ℝ, K = w.extension_set_of_finset * (N : ℝ) ^ 2 * sc.T * G₀ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [h_loc_10744]; positivity
  have h_loc_17465 : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le log_size_le (by linarith)
  have analytic_extension_condition_14 : (N : ℝ) * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 * sc.T :=
      calc (N : ℝ) = N * 1 := (mul_one _).symm
        _ ≤ N * (N * sc.T) := mul_le_mul_of_nonneg_left h_loc_17465 h_le_1119.le
        _ = N ^ 2 * sc.T := by ring
    have h2 : (N : ℝ) ^ 2 * sc.T ≤ w.extension_set_of_finset * (N ^ 2 * sc.T) := le_mul_of_one_le_left (by positivity) hc1
    calc (N : ℝ) * G₀ ≤ (N ^ 2 * sc.T) * G₀ := mul_le_mul_of_nonneg_right h1 h_loc_5520.le
      _ ≤ (w.extension_set_of_finset * (N ^ 2 * sc.T)) * G₀ := mul_le_mul_of_nonneg_right h2 h_loc_5520.le
      _ = K := by rw [h_loc_10744]; ring
  have h_loc_15676 : 100 * K ≤ sc.G := by
    obtain ⟨Y, h_loc_21456⟩ : ∃ Y : ℝ, Y = w.extension_set_of_finset * ((N : ℝ) + 2) ^ 2 * sc.T := ⟨_, rfl⟩
    have h_le_6454 : 1 ≤ Y := by
      rw [h_loc_21456]
      have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 h1) (by linarith)
    have h_loc_7328 : K ≤ Y * G₀ := by
      rw [h_loc_10744, h_loc_21456]
      have h1 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : w.extension_set_of_finset * (N : ℝ) ^ 2 * sc.T ≤ w.extension_set_of_finset * ((N : ℝ) + 2) ^ 2 * sc.T := by gcongr
      exact mul_le_mul_of_nonneg_right h2 h_loc_5520.le
    have e2 : (50 * w.extension_set_of_finset * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ = 2500 * Y ^ 2 * G₀ := by rw [h_loc_21456]; ring
    rw [e2] at hG
    have h_loc_7458 : Y ≤ Y ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) h_le_6454
    have h3 := mul_le_mul_of_nonneg_right h_loc_7458 h_loc_5520.le
    have h4 : 0 ≤ Y * G₀ := by positivity
    linarith
  have h_le_351 : 50 * w.extension_set_of_finset * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    have e : 50 * w.extension_set_of_finset * (N : ℝ) ^ 2 * sc.T * G₀ = 50 * K := by rw [h_loc_10744]; ring
    rw [e]; linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have h_le_3575 : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le log_size_le
  have h_le_2209 : e₀ ≤ 1 := by linarith
  obtain ⟨S, h_loc_17124⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_loc_17124]; positivity
  have root_relations : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [h_loc_17124]
    linarith
  have hS1 : 3 ≤ S := by
    have h := mul_le_mul log_size_le (by linarith : (3 : ℝ) ≤ G₀ + 2) (by norm_num) h_le_1119.le
    rw [h_loc_17124]; linarith
  have h_le_950 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by positivity
  have h_lt_325 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀]; linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_ne_zero_180 : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log h_le_1119 hN'
        _ = sc.T := Real.log_exp _
    have abv_100 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos h_le_950
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) h_le_1119).ne' (div_pos h_loc_5520 he₀).ne',
            Real.log_mul (by norm_num) h_le_1119.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨RationalMatrixFamilyBounds, h_loc_21268⟩ : ∃ RationalMatrixFamilyBounds : ℝ, RationalMatrixFamilyBounds = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_loc_21268] at h_lt_325 hL
  obtain ⟨HeightAxioms, h_arg_4521⟩ : ∃ HeightAxioms : ℝ, HeightAxioms = N * G₀ + w.extension_set_of_finset * N * S * RationalMatrixFamilyBounds := ⟨_, rfl⟩
  have special_linear : S * RationalMatrixFamilyBounds ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul root_relations hL h_lt_325 (by positivity)
  have h_le_3382 : 0 ≤ w.extension_set_of_finset * N * (S * RationalMatrixFamilyBounds) := mul_nonneg (by positivity) (mul_nonneg hS0 h_lt_325)
  have h_le_3381 : 0 ≤ HeightAxioms := by
    rw [h_arg_4521]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have e : w.extension_set_of_finset * N * S * RationalMatrixFamilyBounds = w.extension_set_of_finset * N * (S * RationalMatrixFamilyBounds) := by ring
    linarith
  have h_le_7026 : HeightAxioms ≤ 10 * K := by
    have h1 : w.extension_set_of_finset * (N : ℝ) * (S * RationalMatrixFamilyBounds) ≤ w.extension_set_of_finset * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left special_linear (by positivity)
    have h5 : w.extension_set_of_finset * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * K := by rw [h_loc_10744]; ring
    have abv_100 : w.extension_set_of_finset * N * S * RationalMatrixFamilyBounds = w.extension_set_of_finset * N * (S * RationalMatrixFamilyBounds) := by ring
    rw [h_arg_4521, abv_100]
    linarith
  have h_lt_1250 : 0 ≤ sc.G := by linarith
  have h_le_7099 : HeightAxioms ≤ sc.G := by linarith
  have h_loc_22808 : S ≤ sc.G := by linarith
  have h_loc_18399 : (N : ℝ) ≤ sc.G := by
    have h := le_mul_of_one_le_right h_le_1119.le hG₀
    linarith
  have h_le_8713 : w.extension_set_of_finset ≤ K := by
    have h1 : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ log_size_le) (by linarith)) hG₀
    have e : K = w.extension_set_of_finset * (N ^ 2 * sc.T * G₀) := by rw [h_loc_10744]; ring
    rw [e]; exact le_mul_of_one_le_right hc0 h1
  have h_le_3399 : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have h_cont_51 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.extension_set_of_finset * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_loc_21268, ← h_arg_4521]
    refine separated_basis_coordinate_bound sc (by positivity) ?_
    have size_le_theta_pow : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) h_loc_18399 3
    have h_le_2008 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_loc_22808 size_le_theta_pow (by positivity) h_lt_1250
    have h_le_433 : S * N ^ 3 * HeightAxioms ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_le_2008 h_le_7099 h_le_3381 (by positivity)
    have hX : (Fintype.card w.D : ℝ) * (S * N ^ 3 * HeightAxioms) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul h_le_3399 h_le_433 (by positivity) h_lt_1250
    have intermediate_field_integrality_33 : 0 ≤ sc.G ^ 6 := by positivity
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * HeightAxioms) = 8 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * HeightAxioms)) := by
      ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) = sc.G ^ 6 := by ring
    rw [e1]; rw [e2] at hX
    linarith
  obtain ⟨h_arg_6229, h_arg_2980⟩ := w.finite_weighted_fiber_bound s₁ hs₁ hN (fun i => (J₁ i).Y (Z₁ i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J₁ i).preserved_under_nonneg_shift _ (h_loc_16244 i hi)).mul_volume_ball_le_lintegral_of_circle_average) (fun i hi => (J₁ i).approx _ (h_loc_16244 i hi)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ h_le_2209 (by positivity) h_loc_17124 h_cont_51
  obtain ⟨h_arg_2699, h_arg_8938⟩ := w.finite_weighted_fiber_bound s₂ hs₂ hN (fun j => (J₂ j).Y (Z₂ j)) (fun _ => 1) sc.ω hω
    (fun j hj => ((J₂ j).preserved_under_nonneg_shift _ (h_loc_9389 j hj)).mul_volume_ball_le_lintegral_of_circle_average) (fun j hj => (J₂ j).approx _ (h_loc_9389 j hj)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ h_le_2209 (by positivity) h_loc_17124 h_cont_51
  simp only [one_smul] at h_arg_6229 h_arg_2980 h_arg_2699 h_arg_8938
  rw [← h_loc_21268, ← h_arg_4521] at h_arg_6229 h_arg_2699
  have hm₁ := w.projection_sum_eq_zero_1 s₁ _ fun i hi => ((J₁ i).preserved_under_nonneg_shift _ (h_loc_16244 i hi)).mul_volume_ball_le_lintegral_of_circle_average
  have hm₂ := w.projection_sum_eq_zero_1 s₂ _ fun j hj => ((J₂ j).preserved_under_nonneg_shift _ (h_loc_9389 j hj)).mul_volume_ball_le_lintegral_of_circle_average
  set x₁ := prime_power_fiber_scaling_finset_sum s₁ fun i => (J₁ i).Y (Z₁ i) with hx₁
  set x₂ := prime_power_fiber_scaling_finset_sum s₂ fun j => (J₂ j).Y (Z₂ j) with hx₂
  have h_le_6587 : 20 * (N : ℝ) * e₀ ≤ 1 := by linarith
  have h_lt_861 : 0 < 20 * (N : ℝ) * e₀ := by positivity
  obtain ⟨paired_coordinate_locus_1, h_arg_12884⟩ : ∃ paired_coordinate_locus_1 : ℝ, paired_coordinate_locus_1 = 2 * (2 * S + 2) := ⟨_, rfl⟩
  have h_loc_7713 : (1 : ℝ) ≤ N * G₀ := one_le_mul_of_one_le_of_one_le log_size_le hG₀
  have h_le_1944 : paired_coordinate_locus_1 ≤ 16 * (N * G₀) := by rw [h_arg_12884]; linarith
  have h_lt_531 : 0 < paired_coordinate_locus_1 := by rw [h_arg_12884]; linarith
  obtain ⟨h_arg_6856, h_arg_8093⟩ : ∃ h_arg_6856 : ℝ, h_arg_6856 = Real.log (2 * paired_coordinate_locus_1 / (20 * N * e₀)) := ⟨_, rfl⟩
  have h_le_3654 : 0 ≤ h_arg_6856 := by
    rw [h_arg_8093]
    exact Real.log_nonneg (by rw [le_div_iff₀ h_lt_861]; linarith)
  have h_le_342 : h_arg_6856 ≤ 2 * sc.T := by
    have h_loc_9650 : 2 * paired_coordinate_locus_1 / (20 * N * e₀) ≤ 2 * (G₀ / e₀) := by
      rw [div_le_iff₀ h_lt_861]
      have e : 2 * (G₀ / e₀) * (20 * N * e₀) = 40 * (N * G₀) := by field_simp; ring
      rw [e]; linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl : Real.log (2 * paired_coordinate_locus_1 / (20 * N * e₀)) ≤ Real.log (2 * (G₀ / e₀)) :=
      Real.log_le_log (by positivity) h_loc_9650
    rw [Real.log_mul (by norm_num) (div_pos h_loc_5520 he₀).ne'] at hl
    rw [h_arg_8093]; linarith
  obtain ⟨differential_field_condition_11, h_arg_13610⟩ : ∃ differential_field_condition_11 : ℝ, differential_field_condition_11 = 2 * HeightAxioms + w.extension_set_of_finset * 2 * paired_coordinate_locus_1 * h_arg_6856 := ⟨_, rfl⟩
  have h_loc_4114 : w.extension_set_of_finset * N * sc.T * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 := by rw [sq]; exact le_mul_of_one_le_right h_le_1119.le log_size_le
    rw [h_loc_10744]
    have h2 : w.extension_set_of_finset * N * sc.T * G₀ = (N : ℝ) * (w.extension_set_of_finset * sc.T * G₀) := by ring
    have h3 : w.extension_set_of_finset * (N : ℝ) ^ 2 * sc.T * G₀ = (N : ℝ) ^ 2 * (w.extension_set_of_finset * sc.T * G₀) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h_le_4365 : 0 ≤ differential_field_condition_11 := by rw [h_arg_13610]; positivity
  have h_le_2753 : differential_field_condition_11 ≤ sc.G := by
    have h1 : w.extension_set_of_finset * 2 * paired_coordinate_locus_1 * h_arg_6856 ≤ w.extension_set_of_finset * 2 * (16 * (N * G₀)) * (2 * sc.T) := by
      have nor_101 : 0 ≤ w.extension_set_of_finset * 2 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left h_le_1944 nor_101) h_le_342 h_le_3654 (by positivity)
    have e : w.extension_set_of_finset * 2 * (16 * (N * G₀)) * (2 * sc.T) = 64 * (w.extension_set_of_finset * N * sc.T * G₀) := by ring
    rw [h_arg_13610]; linarith
  have h_le_3258 : 2 * paired_coordinate_locus_1 ≤ sc.G := by linarith
  have h_le_6791 : (Fintype.card w.D : ℝ) * (8 * paired_coordinate_locus_1 * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * HeightAxioms +
      w.extension_set_of_finset * ((2 : ℕ) : ℝ) * paired_coordinate_locus_1 * Real.log (2 * paired_coordinate_locus_1 / (20 * N * e₀)))) / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    push_cast
    rw [← h_arg_8093, ← h_arg_13610]
    refine separated_basis_coordinate_bound sc (by positivity) ?_
    have hSB : paired_coordinate_locus_1 * differential_field_condition_11 ≤ sc.G * sc.G := mul_le_mul (by linarith) h_le_2753 h_le_4365 h_lt_1250
    have hX : (Fintype.card w.D : ℝ) * (paired_coordinate_locus_1 * differential_field_condition_11) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul h_le_3399 hSB (by positivity) h_lt_1250
    have lift_compatibility_1 : sc.G * (sc.G * sc.G) ≤ sc.G ^ 6 := by
      have h1 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
      have e : sc.G ^ 6 = sc.G ^ 3 * sc.G ^ 3 := by ring
      rw [e, show sc.G * (sc.G * sc.G) = sc.G ^ 3 by ring]
      exact le_mul_of_one_le_right (by positivity) h1
    have e1 : (Fintype.card w.D : ℝ) * (8 * paired_coordinate_locus_1 * 2 ^ 3 * differential_field_condition_11) = 64 * ((Fintype.card w.D : ℝ) * (paired_coordinate_locus_1 * differential_field_condition_11)) := by ring
    rw [e1]
    have intermediate_field_integrality_33 : 0 ≤ sc.G ^ 6 := by positivity
    linarith
  have h_loc_6004 : paired_coordinate_locus_1 = ((2 : ℕ) : ℝ) * (2 * S + 2) := by rw [h_arg_12884]; norm_num
  obtain ⟨h_loc_15843, h_loc_189⟩ := w.finite_weighted_fiber_bound (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num)
    ![x₁, x₂] (fun _ => 1) sc.ω hω (R₀ := 2 * S) (B₀ := HeightAxioms) (e₀ := 20 * N * e₀) (e₁ := sc.e / 6)
    (fun k _ => by fin_cases k; exacts [hm₁, hm₂]) (fun k _ => by fin_cases k; exacts [h_arg_6229, h_arg_2699])
    (fun _ _ => le_rfl) (by linarith) h_le_3381 h_lt_861 h_le_6587 (by positivity) h_loc_6004 h_le_6791
  simp only [one_smul] at h_loc_15843 h_loc_189
  have height_bound_scaled_monomial : (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin 2 => ![x₁, x₂] k) = x₁ ⊞₂ x₂ := by
    rw [PrimeIndexedMeasures.sum_eq_pair_add_sum_erase]; rfl
  rw [height_bound_scaled_monomial] at h_loc_15843
  refine ⟨?_, FlatUltrafilterModel.WeightedFiberEstimate.mono w h_loc_15843 h_le_3258 (by push_cast; rw [← h_arg_8093]; linarith) (by push_cast; linarith), ?_⟩
  · have h := w.projection_sum_eq_zero_1 (Finset.univ : Finset (Fin 2)) ![x₁, x₂]
      (fun k _ => by fin_cases k; exacts [hm₁, hm₂])
    rwa [height_bound_scaled_monomial] at h
  have h_loc_19595 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := sc.ω) s₁ (fun _ => ε₀)
    (fun i P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n sc.τ E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim (e₁ i).2) (Z₁ i o)) →
      dist (w.dist_le_of_rare_residue_error P ((J₁ i).Y (Z₁ i))) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e₁ i)) E) ≤ e₀)
    fun i hi => (J₁ i).names (Z₁ i) (h_loc_16244 i hi)
  have h_loc_14046 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := sc.ω) s₂ (fun _ => ε₀)
    (fun j P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), w.prime_power_lift_condition_1 P sc.n sc.τ E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim (e₂ j).2) (Z₂ j o)) →
      dist (w.dist_le_of_rare_residue_error P ((J₂ j).Y (Z₂ j))) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e₂ j)) E) ≤ e₀)
    fun j hj => (J₂ j).names (Z₂ j) (h_loc_9389 j hj)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_loc_19595 h_loc_14046
  have hc₁ : (s₁.card : ℝ) * ε₀ + (s₂.card : ℝ) * ε₀ ≤ N * ε₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hε₀
  have h_loc_13512 : ((s₁.card : ℝ) * ε₀ + s₂.card * ε₀) + ((sc.e / 6 + sc.e / 6) + sc.e / 6) ≤ 1 / 10 := by
    linarith only [hc₁, hε]
  refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) h_loc_19595 h_loc_14046)
    (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := sc.ω) h_arg_2980 h_arg_8938) h_loc_189)) h_loc_13512 ?_
  rintro P _ ⟨⟨hn₁, hn₂⟩, ⟨hp₁, hp₂⟩, hp⟩ E hE
  have h_loc_10509 : ∀ i, siegel_uniformization_1 (E i) := fun i => com_125.uniformization_coord hE.1 i
  have h_mem_651 : ∀ i ∈ s₁, thi_100 (fun o => E (e₁ i) o ≠ w.pow_100 P sc.n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim (e₁ i).2) (Z₁ i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e₁ i).1 (e₁ i).2
    rw [hV₁ i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.pow_100 P sc.n) (w.conjugate_integer_family_eq_smul (e₁ i).2 (Z₁ i) o)
  have h_mem_898 : ∀ j ∈ s₂, thi_100 (fun o => E (e₂ j) o ≠ w.pow_100 P sc.n (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim (e₂ j).2) (Z₂ j o))) ≤ sc.τ := by
    intro j hj
    have h1 := hE.2 (e₂ j).1 (e₂ j).2
    rw [hV₂ j hj] at h1
    convert h1 using 4 with o
    exact congrArg (w.pow_100 P sc.n) (w.conjugate_integer_family_eq_smul (e₂ j).2 (Z₂ j) o)
  let a₁ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ i ∈ s₁, e₁ i = α then a α else 0
  let a₂ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ j ∈ s₂, e₂ j = α then a α else 0
  have ha₁ : ∀ α, nonnegative_function_family_bound sc.n (a₁ α) := fun α => by
    by_cases h : ∃ i ∈ s₁, e₁ i = α
    · rw [show a₁ α = a α from if_pos h]; exact ha α
    · rw [show a₁ α = 0 from if_neg h]; exact com_125.Cone.PrimeBilinearForms.nonnegative_family_bound_zero_1 sc.n
  have ha₂ : ∀ α, nonnegative_function_family_bound sc.n (a₂ α) := fun α => by
    by_cases h : ∃ j ∈ s₂, e₂ j = α
    · rw [show a₂ α = a α from if_pos h]; exact ha α
    · rw [show a₂ α = 0 from if_neg h]; exact com_125.Cone.PrimeBilinearForms.nonnegative_family_bound_zero_1 sc.n
  have hsplit : a = a₁ + a₂ := by
    funext α
    rw [Pi.add_apply]
    by_cases h1 : ∃ i ∈ s₁, e₁ i = α
    · have h2 : ¬ ∃ j ∈ s₂, e₂ j = α := by
        rintro ⟨j, hj, hj'⟩
        obtain ⟨i, hi, hi'⟩ := h1
        exact h_mem_1947 i hi j hj (hi'.trans hj'.symm)
      rw [show a₁ α = a α from if_pos h1, show a₂ α = 0 from if_neg h2, add_zero]
    · rw [show a₁ α = 0 from if_neg h1, zero_add]
      by_cases h2 : ∃ j ∈ s₂, e₂ j = α
      · rw [show a₂ α = a α from if_pos h2]
      · rw [show a₂ α = 0 from if_neg h2]
        exact ha0 α (fun i hi h => h1 ⟨i, hi, h⟩) (fun j hj h => h2 ⟨j, hj, h⟩)
  have h_loc_2670 : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i)) =
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a₁ i) (E i)) ⊞₂
        prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a₂ i) (E i) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have h := com_125.FlatUltrafilterModel.weighted_construction_add w.exists_derivation_over_algebraic_extension P h7 ha₁ ha₂ hE.1
      rw [hsplit]; exact h
    · have hz : ∀ b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0,
          (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (b i) (E i)) = 0 := fun b =>
        PrimeIndexedMeasures.finset_sum_character_zero fun i _ => by simp [com_125.FlatUltrafilterModel.con_100, h7]
      rw [hz, hz, hz, box_zero_eq_top]
  have hT₁ : (prime_power_fiber_scaling_finset_sum s₁ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e₁ i)) (E (e₁ i))) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a₁ i) (E i) :=
    (PrimeIndexedMeasures.finset_sum_character_congr_1 fun i hi => by rw [show a₁ (e₁ i) = a (e₁ i) from if_pos ⟨i, hi, rfl⟩]).trans
      (w.uniformization_of_coordinate_family P sc.n a₁ ha₁ E hE.1 s₁ e₁ he₁ fun α hα =>
        if_neg (by rintro ⟨i, hi, h⟩; exact hα i hi h))
  have hT₂ : (prime_power_fiber_scaling_finset_sum s₂ fun j => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e₂ j)) (E (e₂ j))) =
      prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a₂ i) (E i) :=
    (PrimeIndexedMeasures.finset_sum_character_congr_1 fun j hj => by rw [show a₂ (e₂ j) = a (e₂ j) from if_pos ⟨j, hj, rfl⟩]).trans
      (w.uniformization_of_coordinate_family P sc.n a₂ ha₂ E hE.1 s₂ e₂ he₂ fun α hα =>
        if_neg (by rintro ⟨j, hj, h⟩; exact hα j hj h))
  set T₁ := prime_power_fiber_scaling_finset_sum s₁ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e₁ i)) (E (e₁ i)) with h_arg_5981
  set T₂ := prime_power_fiber_scaling_finset_sum s₂ fun j => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e₂ j)) (E (e₂ j)) with h_arg_6749
  have hfin : (prime_power_fiber_scaling_finset_sum Finset.univ fun i => w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a i) (E i)) = T₁ ⊞₂ T₂ := by
    rw [h_loc_2670, ← hT₁, ← hT₂]
  have hd₁ : dist (w.dist_le_of_rare_residue_error P x₁) T₁ ≤ 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by
    calc dist (w.dist_le_of_rare_residue_error P x₁) T₁ ≤ dist (w.dist_le_of_rare_residue_error P x₁) (prime_power_fiber_scaling_finset_sum s₁ fun i => w.dist_le_of_rare_residue_error P ((J₁ i).Y (Z₁ i))) +
          dist (prime_power_fiber_scaling_finset_sum s₁ fun i => w.dist_le_of_rare_residue_error P ((J₁ i).Y (Z₁ i))) T₁ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ i ∈ s₁, dist (w.dist_le_of_rare_residue_error P ((J₁ i).Y (Z₁ i))) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e₁ i)) (E (e₁ i))) :=
        add_le_add hp₁ (dist_finset_sum_le_sum_dist_1 _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ i ∈ s₁, e₀ := by
        gcongr with i hi
        exact hn₁ i hi (E (e₁ i)) ⟨h_loc_10509 (e₁ i), h_mem_651 i hi⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hd₂ : dist (w.dist_le_of_rare_residue_error P x₂) T₂ ≤ 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by
    calc dist (w.dist_le_of_rare_residue_error P x₂) T₂ ≤ dist (w.dist_le_of_rare_residue_error P x₂) (prime_power_fiber_scaling_finset_sum s₂ fun j => w.dist_le_of_rare_residue_error P ((J₂ j).Y (Z₂ j))) +
          dist (prime_power_fiber_scaling_finset_sum s₂ fun j => w.dist_le_of_rare_residue_error P ((J₂ j).Y (Z₂ j))) T₂ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ j ∈ s₂, dist (w.dist_le_of_rare_residue_error P ((J₂ j).Y (Z₂ j))) (w.exists_derivation_over_algebraic_extension.con_100 P sc.n (a (e₂ j)) (E (e₂ j))) :=
        add_le_add hp₂ (dist_finset_sum_le_sum_dist_1 _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ j ∈ s₂, e₀ := by
        gcongr with j hj
        exact hn₂ j hj (E (e₂ j)) ⟨h_loc_10509 (e₂ j), h_mem_898 j hj⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_loc_7251 : dist (w.dist_le_of_rare_residue_error P (x₁ ⊞₂ x₂)) (w.dist_le_of_rare_residue_error P x₁ ⊞₂ w.dist_le_of_rare_residue_error P x₂) ≤ 20 * 2 * (20 * N * e₀) + sc.e / 6 := by
    have h := hp
    rw [height_bound_scaled_monomial, PrimeIndexedMeasures.sum_eq_pair_add_sum_erase] at h
    push_cast at h
    exact h
  have hcard : (s₁.card : ℝ) * e₀ + s₂.card * e₀ ≤ N * e₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) he₀.le
  have h3 := dist_translate_scaled_sum (w.dist_le_of_rare_residue_error P x₁) (w.dist_le_of_rare_residue_error P x₂) T₁ T₂
  have h4 := dist_triangle (w.dist_le_of_rare_residue_error P (x₁ ⊞₂ x₂)) (w.dist_le_of_rare_residue_error P x₁ ⊞₂ w.dist_le_of_rare_residue_error P x₂) (T₁ ⊞₂ T₂)
  have h5 : dist (w.dist_le_of_rare_residue_error P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) ≤ sc.e := by
    linarith only [h_loc_7251, hd₁, hd₂, h3, h4, hcard, lie_bracket_eq_zero_of_ne, hNe]
  calc _ = dist (w.dist_le_of_rare_residue_error P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) := congrArg (dist (w.dist_le_of_rare_residue_error P (x₁ ⊞₂ x₂))) hfin
    _ ≤ sc.e := h5

end com_125.Field.Quantitative_1.GaloisRestriction
