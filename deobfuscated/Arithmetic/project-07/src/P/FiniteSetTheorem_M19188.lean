module
public import P.NumberFieldTowerCondition_M35896

@[expose] public section

namespace w_arith.PolynomialMeasure_10.admissible_support_index

private lemma ite_nonneg_mono {P Q : Prop} [Decidable P] [Decidable Q] {t : ℝ} (ht : 0 ≤ t) (h : P → Q) :
    (if P then t else 0) ≤ if Q then t else 0 := by
  split_ifs with hP hQ
  · exact le_rfl
  · exact absurd (h hP) hQ
  · exact ht
  · exact le_rfl

private lemma ite_or_le_add {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} {_ : Decidable (P ∨ Q)} {t : ℝ} (ht : 0 ≤ t) :
    (if P ∨ Q then t else 0) ≤ (if P then t else 0) + if Q then t else 0 := by
  split_ifs <;> simp_all

theorem finite_set_theorem : quadruple_weight_union_bound_and_swap := by
  classical
  intro d n R S a
  refine ⟨fun h => ?_, ?_, ?_⟩
  · unfold quartic_relation_sum
    refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun x₃ _ =>
      Finset.sum_le_sum fun x₄ _ => ite_nonneg_mono (by positivity) (h x₁ x₂ x₃ x₄)
  · unfold quartic_relation_sum
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => Finset.sum_le_sum fun x₃ _ =>
      Finset.sum_le_sum fun x₄ _ => ite_or_le_add (by positivity)
  · unfold quartic_relation_sum
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
    rw [mul_right_comm (‖a x₁‖) (‖a x₃‖) (‖a x₂‖)]

end w_arith.PolynomialMeasure_10.admissible_support_index
