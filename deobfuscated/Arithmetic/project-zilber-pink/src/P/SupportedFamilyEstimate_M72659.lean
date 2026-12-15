module
public import P.GaloisScaleData_M64671
public import P.ReduceProjectiveInteger_M34956
import P.PrimePowerBoundsEq_M87313

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisInvariance
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def paired_conjugates {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁] (A₀ : Finset (σ₀ ⊕ σ₁)) (j : σ₁) (scaled_pair_sum : L ≃ₐ[ℚ] L) :
    Finset (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) :=
  (A₀.image some) ×ˢ Finset.univ ∪ (Finset.univ.filter (· ≠ scaled_pair_sum)).image fun τ'' => (some (.inr j), τ'')

open Classical in
theorem supported_family_estimate (hW : pri_102) {p n : ℕ} [Fact p.Prime] {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (j : σ₁) (scaled_pair_sum : L ≃ₐ[ℚ] L)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hle : ∀ m μ, b (some (.inr j), scaled_pair_sum) m μ ≤ b (none, scaled_pair_sum) m μ) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_inj_43 : .inr j ∉ A₀) {t : ℝ} (ht : 0 ≤ t) :
    profile_pair_integral p n b (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (paired_conjugates A₀ j scaled_pair_sum) t.toNNReal = galois_weight_sum n b j scaled_pair_sum A₀ t := by
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := fun α m μ hμ => by
    by_contra h
    exact hμ (hs α m μ h)
  have h_loc_18941 : ∀ α, Cone.paired_integrals_eq_diagonal p n (b α) = weight_family_integral n (b α) := by
    intro α
    unfold Cone.paired_integrals_eq_diagonal weight_family_integral
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [com_125.restrict_eq_self_of_support hW (hs α m), Ari_102.Pri_101.prime_profile_value, com_125.integral_inv_mul]
    refine com_125.integral_div_1 fun μ hμ => ?_
    simp [hz α m μ hμ]
  have h_le_5261 : ∀ m, Ari_102.Pri_101.pri_101 p (com_125.mat_100 p fun μ => b (none, scaled_pair_sum) m μ - b (some (.inr j), scaled_pair_sum) m μ)
      (com_125.mat_100 p fun μ => min t.toNNReal μ.toNNReal) =
      ∫ μ in Set.Ioi (0 : ℝ), ((b (none, scaled_pair_sum) m μ : ℝ) - b (some (.inr j), scaled_pair_sum) m μ) * min t μ / μ := by
    intro m
    rw [Ari_102.Pri_101.pri_101, com_125.integral_inv_mul, com_125.integral_div_1]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ0 => ?_
      by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
      · simp only [com_125.mat_100, hW.1 p, Set.indicator_of_mem hμ]
        rw [NNReal.coe_sub (hle m μ), NNReal.coe_min, Real.coe_toNNReal _ ht,
          Real.coe_toNNReal _ (Set.mem_Ioi.1 hμ0).le]
      · simp [hz _ m μ hμ, com_125.mat_100, hW.1 p, Set.indicator_of_notMem hμ]
    · intro μ hμ
      simp [com_125.mat_100, hW.1 p, Set.indicator_of_notMem hμ]
  have hA : ∑ α ∈ paired_conjugates A₀ j scaled_pair_sum, Cone.paired_integrals_eq_diagonal p n (b α) =
      ∑ γ ∈ A₀, ∑ τ' : L ≃ₐ[ℚ] L, weight_family_integral n (b (some γ, τ')) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ scaled_pair_sum), weight_family_integral n (b (some (.inr j), τ'')) := by
    unfold paired_conjugates
    rw [Finset.sum_union]
    · rw [Finset.sum_product, Finset.sum_image, Finset.sum_image]
      · congr 1
        · exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun τ _ => h_loc_18941 _
        · exact Finset.sum_congr rfl fun τ _ => h_loc_18941 _
      all_goals
        intro x _ y _ h
        simpa using h
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_product, Finset.mem_image] at h1 h2
      obtain ⟨⟨γ, h_mem_998, hγ⟩, -⟩ := h1
      obtain ⟨τ'', -, h⟩ := h2
      subst h
      simp only [Option.some.injEq] at hγ
      subst hγ
      exact h_inj_43 h_mem_998
  have hsplit : ∑ τ' : L ≃ₐ[ℚ] L, weight_family_integral n (b (some (.inr j), τ')) =
      weight_family_integral n (b (some (.inr j), scaled_pair_sum)) +
        ∑ τ'' ∈ Finset.univ.filter (· ≠ scaled_pair_sum), weight_family_integral n (b (some (.inr j), τ'')) := by
    have hf : Finset.univ.filter (· ≠ scaled_pair_sum) = Finset.univ.erase scaled_pair_sum := by
      ext
      simp
    rw [hf]
    exact (Finset.add_sum_erase _ (fun τ => weight_family_integral n (b (some (.inr j), τ))) (Finset.mem_univ scaled_pair_sum)).symm
  unfold profile_pair_integral galois_weight_sum
  rw [Real.coe_toNNReal _ ht, hA, h_loc_18941, hsplit]
  rw [Finset.sum_congr rfl fun m _ => h_le_5261 m]
  ring

end com_125.Field.Quantitative_1.GaloisInvariance
