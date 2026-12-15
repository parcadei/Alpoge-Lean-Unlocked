module

public import P.AlgebraicIndependentOfAdjoinEqTop_M41141
public import P.DistLeOfObservableFamilyClose_M80661
import P.BoundedThetaMeasureWitness_M80052
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1.LocalIndexEstimate
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.IsSaturated_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem coordinate_weight_eq_ite (k' : ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    finite_relation_data_of_height_bound r k' (CoordinateComplexityBounds r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - i - j) : ℕ) : ℝ≥0) else 0 := by
  have hi := i.isLt
  simp only [finite_relation_data_of_height_bound, CoordinateComplexityBounds]
  by_cases h1 : k' ≤ (i : ℕ)
  · rw [dif_pos ⟨h1, by omega⟩]
    have h3 : r - k' - ((i : ℕ) - k') - j = r - i - j := by omega
    simp only [h3, h1, true_and]
  · rw [dif_neg (fun h => h1 h.1)]
    simp [h1]

private theorem coefficient_eq_zero_of_no_index {i : Fin (r + 1)} {j : ℕ} {μ : ℝ}
    (h : ∀ k' ≤ k, ¬ (k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ)) : sign_order_data_sup_range r k f i j μ = 0 := by
  refine le_antisymm (Finset.sup_le fun k' hk' => ?_) (zero_le)
  rw [coordinate_weight_eq_ite, if_neg (h k' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk')))]

private theorem coordinate_complexity_mono_1 {k' : ℕ} (hk' : k' ≤ k) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    finite_relation_data_of_height_bound r k' (CoordinateComplexityBounds r (r - k') k' f) i j μ ≤ sign_order_data_sup_range r k f i j μ :=
  Finset.le_sup (f := fun k' => finite_relation_data_of_height_bound r k' (CoordinateComplexityBounds r (r - k') k' f) i j μ)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk'))

private def hom_congruence_of_trace_nondegenerate (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (μ : ℝ) : ℝ≥0 :=
  if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k then ((5 * r - (k + 1) + (r - i - (f μ + k - i)) : ℕ) : ℝ≥0) else 0

private theorem coordinate_step_le (hk : k < r) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (finite_relation_data_of_height_bound r (k + 1) (CoordinateComplexityBounds r (r - (k + 1)) (k + 1) f) i j μ ≤ hom_congruence_of_trace_nondegenerate r k f i μ ∨
        finite_relation_data_of_height_bound r (k + 1) (CoordinateComplexityBounds r (r - (k + 1)) (k + 1) f) i j μ ≤ sign_order_data_sup_range r k f i j μ) ∧
      (sign_order_data_sup_range r k f i j μ ≤ finite_relation_data_of_height_bound r (k + 1) (CoordinateComplexityBounds r (r - (k + 1)) (k + 1) f) i j μ ∨
        hom_congruence_of_trace_nondegenerate r k f i μ ≤ finite_relation_data_of_height_bound r (k + 1) (CoordinateComplexityBounds r (r - (k + 1)) (k + 1) f) i j μ) := by
  have hi := i.isLt
  rw [coordinate_weight_eq_ite]
  unfold hom_congruence_of_trace_nondegenerate
  by_cases height_bihomogeneous_le : k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k
  · rw [if_pos height_bihomogeneous_le]
    rcases lt_trichotomy j (f μ + k - i) with hj | hj | hj
    · rw [if_pos (by omega)]
      refine ⟨Or.inr ?_, Or.inr (Nat.cast_le.2 (by omega))⟩
      refine le_trans ?_ (coordinate_complexity_mono_1 (k' := (i : ℕ) + j + 1 - f μ) (by omega) i j μ)
      rw [coordinate_weight_eq_ite, if_pos (by omega)]
      exact Nat.cast_le.2 (by omega)
    · subst hj
      rw [if_pos (by omega), coefficient_eq_zero_of_no_index (fun k' hk' => by omega)]
      exact ⟨Or.inl le_rfl, Or.inl (zero_le)⟩
    · rw [if_neg (by omega), coefficient_eq_zero_of_no_index (fun k' hk' => by omega)]
      exact ⟨Or.inr le_rfl, Or.inl le_rfl⟩
  · rw [if_neg height_bihomogeneous_le, if_neg (by omega)]
    exact ⟨Or.inl le_rfl, Or.inr le_rfl⟩

theorem exists_measurable_coefficients (hf : SupportedCountingFunction p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ ima_100 p, finite_relation_data_of_height_bound r (k + 1) (CoordinateComplexityBounds r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        sign_order_data_sup_range r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ ima_100 p, min (sign_order_data_sup_range r k f i j μ) (c i μ) ≤
        min (finite_relation_data_of_height_bound r (k + 1) (CoordinateComplexityBounds r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) := by
  refine ⟨hom_congruence_of_trace_nondegenerate r k f, fun i => ?_, fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ => if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ t + k then
      ((5 * r - (k + 1) + (r - i - (t + k - i)) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · rcases (coordinate_step_le hk i j μ).1 with h | h
    · rw [tsub_eq_zero_of_le h]
      exact zero_le
    · exact tsub_le_tsub_right h _
  · rcases (coordinate_step_le hk i j μ).2 with h | h
    · exact min_le_min_right _ h
    · exact le_min (min_le_right _ _ |>.trans h) (min_le_right _ _)

end ExtendedRiemannHypothesis_1.IsSaturated_1.LocalIndexEstimate
