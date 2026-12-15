module

public import P.MulVecEqDerivativeSum_M49084
public import P.GaloisPowerSeriesBound_M56326
public import P.WeightSequenceBounds_M17198

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7.GaloisMeasure_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem galois_weight_bound_of_relations (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ (F : E.WeightSequenceData) (j : ℕ),
    E.galois_weight_bound_1 F.m' F.r (E.Z ^ k)⁻¹ (F.e j) := by
  intro k
  obtain ⟨c, hc⟩ := BlowupSequenceOpenCover.galois_power_series_bound hH k
  refine ⟨c, fun E hE F j => ?_⟩
  let v : BlowupSequenceOpenCover.PrimeSumParameters_1 L := fun τ' i' k' =>
    if τ' = F.τ ∧ i' = F.i then (F.α (k' + j) / (E.A : ℝ)).toNNReal else 0
  let f : BlowupSequenceOpenCover.PolynomialListBounds L := fun τ' i' => if τ' = F.τ ∧ i' = F.i then F.r else 0
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hβ : 0 < E.g.β := E.g.beta_condition
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [BlowupSequenceOpenCover.A]
    exact Real.coe_toNNReal _ (mul_pos hβ (lt_of_lt_of_le one_pos int_109)).le
  have h_ne_zero_1198 : 0 < (E.A : ℝ) := by rw [hA]; exact mul_pos hβ (lt_of_lt_of_le one_pos int_109)
  have wed_100 : E.frame_vanishing_and_independence v = F.e j := by
    funext τ' k' μ
    simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, BlowupSequenceOpenCover.WeightSequenceData.e, BlowupSequenceOpenCover.galois_weight_of_sequence, v]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl, Finset.sum_eq_single_of_mem F.i (Finset.mem_range.2 F.relfinrank_and_pow_lt_char)]
      · simp
      · intro b _ hb
        simp [hb]
    · simp [hτ]
  have hm' : 1 ≤ F.m' := le_trans F.one_le_m F.nat_abs_le_level_bound
  rw [← wed_100]
  refine hc E hE F.m' F.r v f hm' F.index_le_scale F.index_le_scale_size ?_ ?_ ?_ ?_ ?_
  · have h1 : (F.r : ℝ) ≤ F.m' := by exact_mod_cast F.r_le
    have h2 : E.Z ≤ E.Z ^ 3 := by
      calc E.Z = E.Z ^ 1 := (pow_one _).symm
        _ ≤ E.Z ^ 3 := pow_le_pow_right₀ int_109 (by norm_num)
    linarith [F.index_le_scale]
  · intro τ' i'
    simp only [f]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  · rw [wed_100]
    exact PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j
  · rw [wed_100]
    intro τ' k' μ
    simp only [BlowupSequenceOpenCover.WeightSequenceData.e, BlowupSequenceOpenCover.galois_weight_of_sequence, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j' => if k' < f F.τ j' then
        (E.real_slice j').indicator 1 μ else 0) (fun _ _ => zero_le) (Finset.mem_range.2 F.relfinrank_and_pow_lt_char))
      simp only [f, and_self, if_true]
      by_cases hk : k' < F.r
      · rw [if_pos hk]
        refine mul_le_of_le_one_left zero_le ?_
        rw [Real.toNNReal_le_one, div_le_one h_ne_zero_1198, hA]
        exact le_trans (F.alpha_le_one _) (F.sigma_le_beta_mul_z _)
      · rw [F.coeff_eq_zero_of_ge (k' + j) (by omega)]
        simp
    · rw [if_neg hτ]
      exact zero_le
  · intro V
    unfold BlowupSequenceOpenCover.conjugate_index_1
    have hf : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f x.1 x.2 = if x = (F.τ, F.i) then F.r else 0 := by
      intro x
      simp only [f, Prod.ext_iff]
    simp only [hf]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7.GaloisMeasure_8

end
