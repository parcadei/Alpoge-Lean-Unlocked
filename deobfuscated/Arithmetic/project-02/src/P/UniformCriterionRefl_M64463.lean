import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition translated_modular_norm
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)

namespace finite_set_arithmetic_condition_1

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem uniform_criterion_refl {τ : Type} (Z : τ → augmented_index_sum) : uniform_polynomial_criterion Z Z 0 := by
  simp [uniform_polynomial_criterion, PrimeLocalAnalysis.thi_100]

theorem weight_map_compatible_with_inclusion [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    weight_map_compatible (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (block_sum_weights w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, block_sum_weights]

theorem restrict_relation_to_right_summand [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    weight_map_compatible (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (block_sum_weights w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, block_sum_weights]

theorem projective_direction_block_sum {A : MaskedCoefficientBounds} (P : A.IntegralFieldRealization) (w : σ → 𝒜 → A.Pol_101) (w' : σ' → 𝒜' → A.Pol_101)
    (hw : projective_direction_relation P w) (hw' : projective_direction_relation P w') : projective_direction_relation P (block_sum_weights w w') := by
  unfold projective_direction_relation IntegralDifferentialBasis at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (PrimeLocalAnalysis.padic_matrix_set_transform (P.1 : ℕ))
    (PrimeLocalAnalysis.padic_matrix_set_transform (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, block_sum_weights]

end finite_set_arithmetic_condition_1

theorem finite_nonnegative_sum_bound : boundedness_hypothesis_3 := by
  intro scale_compatibility scale_condition_6 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP int_109 hZ' h
    h' ht
  have hF := finite_set_arithmetic_condition_1.projective_direction_block_sum P w w' h.1 h'.1
  have exists_uniform_rank_threshold : ∀ {τ : Type} [Fintype τ] (X : τ → augmented_index_sum), permute_configuration 1 X = X :=
    fun X => funext fun _ => PrimeLocalAnalysis.FiniteSetMeasure.residue_reindex_one _
  have hl : S.weighted_realization_estimate P (Sum.elim Z Z') (block_sum_weights w w' ∘ Sum.inl) a y e p := by
    have := (scale_condition_6 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 int_109
      (by rw [exists_uniform_rank_threshold]; exact finite_set_arithmetic_condition_1.uniform_criterion_refl Z) (finite_set_arithmetic_condition_1.weight_map_compatible_with_inclusion w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.weighted_realization_estimate P (Sum.elim Z Z') (block_sum_weights w w' ∘ Sum.inr) a' y' e' p := by
    have := (scale_condition_6 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [exists_uniform_rank_threshold]; exact finite_set_arithmetic_condition_1.uniform_criterion_refl Z') (finite_set_arithmetic_condition_1.restrict_relation_to_right_summand w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.weighted_realization_estimate P (Sum.elim Z Z') (block_sum_weights w w') (sum_weights a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((scale_compatibility S P (block_sum_weights w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.weighted_realization_estimate P (Sum.elim Z Z') (block_sum_weights w w') (sum_weights (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((scale_compatibility S P (block_sum_weights w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (scale_condition_6 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : sum_weights a (0 : σ' × Fin n → ℝ≥0) + sum_weights 0 a' = sum_weights a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [sum_weights]
  rwa [hw] at hsum

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
