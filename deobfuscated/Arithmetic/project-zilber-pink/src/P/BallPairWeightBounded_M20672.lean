module
public import P.RelativeDifferentialPointData_M26888
public import P.NumberFieldCoordinateConditions_M21008
public import P.FiniteBallBoundMono_M25350
public import P.WeightIntegralEqDoubleSum_M09873

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FieldMeasureBounds_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem ball_pair_weight_bounded (g : FiniteSetWithZeroAndFinset) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.is_ball_bound (g.ball_pair_weight i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.tendsto_centered_value_log i →
      ∀ i', (g.tendsto_centered_value_log i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem
        (fun h' => Set.disjoint_left.mp (com_125.ContinuousFieldMeasure.disjoint_of_index_ne g hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold FiniteSetWithZeroAndFinset.ball_pair_weight
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold FiniteSetWithZeroAndFinset.ball_pair_weight
    split_ifs
    · exact Finset.sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem scaled_ball_weight_reindex (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (Alg_100 : κ ⊕ Unit → ℕ) (hQ : ∀ γ, K.finite_scale_condition (Alg_100 γ)) :
    K.galois_profile_condition Alg_100 (FlatUltrafilterModel.galois_reindex_weights (Sum.inl : κ → κ ⊕ Unit) σ fun α => scaled_ball_weight g (K.iA α) (padic_place_weight p)) := by
  classical
  have hP : (1 : ℝ) ≤ (place_index p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_loc_3705 : (1 : ℝ) ≤ padic_place_weight p := one_le_pow₀ hP
  have house_zero_2 : nonnegative_function_family_bound sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.is_ball_bound (0 : ℕ → ℝ → ℝ≥0) ∧
      ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
    ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
  refine ⟨fun i => ?_, hQ⟩
  rcases i with ⟨x, τ⟩
  simp only [FlatUltrafilterModel.galois_reindex_weights]
  split_ifs with h
  · rcases x with α | u
    · rw [Sum.inl_injective.extend_apply]
      obtain ⟨-, ⟨hm, hb, hd, hz⟩, hle, -⟩ := log_sub_le_weight_integral g (K.iA α) h_loc_3705
      exact ⟨⟨hm, hb, hd, fun m hm' => hz m (le_trans sc.one_le_parameter hm')⟩,
        ball_pair_weight_bounded g (K.log_place_bound α), hle⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]
      exact house_zero_2
  · exact house_zero_2

end com_125.Field.Quantitative_1.subspace_bound_condition.FieldMeasureBounds_2
