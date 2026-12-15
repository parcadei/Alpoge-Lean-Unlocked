import P.FieldValuedPointCoordinateCondition_M08415

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents

theorem prime_field_condition_21 : witt_relation_value_mem_filtration := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ
  have hR : AdditiveRelation fun (m : ℕ) (w : RelationTerm dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (sum_prime_powers_le_1 D β.1.2), hw.2⟩) (F.prod_mem_both_filtrations hR _ fun i _ => ?_)
  obtain ⟨g, -, hg⟩ := polynomial_relation_of_independent_subfamily hc.zero (β.1.2 + 1) (-witt_component_transform p i ξ) (n β i)
  rw [hg]
  refine aeval_mem_of_integral_coeffs (fun s => ?_) g
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.pow_mem_witt_evaluation_submodule β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
