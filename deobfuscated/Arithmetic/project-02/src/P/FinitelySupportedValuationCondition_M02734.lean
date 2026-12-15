import P.GradedOperatorExpansion_M36065
import P.ExistsPeriodEndomorphism_M49711
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem finitely_supported_valuation_condition : binary_rational_region_reduction := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' e he x
  have hC := G.has_100
  let φ : (S.ι → L) →ₗ[L] ∀ i, S.K i := .pi fun i => Algebra.linearMap L (S.K i) ∘ₗ .proj i
  let D : CartierDivisor Ω F := Finsupp.single x (S.n + prime_matrix_condition_of_siegel_geometry Ω F : ℤ)
  have hD : D.finrank_adjoin_le_card_of_galois_labels = S.n + prime_matrix_condition_of_siegel_geometry Ω F := Finsupp.sum_single_index rfl
  have h1 := hC.chart_compatibility Ω F X D
  have h2 := φ.finrank_range_le
  rw [finrank_fintype_fun_eq_card] at h2
  obtain ⟨q, hq, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ q ∈ galois_double_theta_translate Ω D, (∀ i, M.v i q ≤ 1) ∧ (fun i => M.red i q) ∉ LinearMap.range φ := by
    by_contra h
    have := (W.reduce L Ω F t hB X b S M hM 1 (galois_double_theta_translate Ω D) (LinearMap.range φ)
      (fun h => one_ne_zero (congrFun h S.pos.some)) (hC.field_algebra_condition_18 _ _ _) inferInstance fun q hq h1 => by
        simp only [Pi.one_apply, mul_one] at h1 ⊢
        exact not_not.mp fun h2 => h ⟨q, hq, h1, h2⟩).1
    change _ ≤ S.n at h2
    omega
  obtain ⟨γ, hγ⟩ : ∃ γ : S.monodromy_comparison_condition, ¬γ.2.finrank_le_sum_local_contributions 0 (M.red γ.1 q) := by
    by_contra h
    choose c hc using fun i => hC.field_algebra_condition_20 L (S.K i) (M.red i q) fun P => not_not.mp fun h' => h ⟨⟨i, P⟩, h'⟩
    exact definable_formula_exists_arrays ⟨c, funext fun i => (hc i).symm⟩
  have reg : ∀ y, y ≠ x → y.finrank_le_sum_local_contributions 0 q := fun y hy => by
    simpa [D, Finsupp.single_eq_of_ne hy] using (hC.algebraic_extension_condition_1 _ _ _ q).mp hq y
  refine ⟨γ, not_not.mp fun h => hγ ((K.fill L Ω F t hB X b S M hM).value γ q
    ⟨fun y hy => reg y fun e => h (e ▸ hy), bracket_quadratic_form_le _, bracket_quadratic_form_le _⟩).1, not_not.mp fun h => hγ (.inr ?_)⟩
  obtain ⟨δ, hδ⟩ := e.surjective (S'.adj_100 (e γ))
  rw [← ((he γ).2 q (bracket_quadratic_form_le _)).1]
  rcases ((K.fill L Ω F t hB X b S' M' hM').value (e γ) q ⟨fun y hy => reg y fun e => h (e ▸ hy), (he γ).1 ▸ bracket_quadratic_form_le _, by
    rw [← hδ, (he δ).1]
    exact bracket_quadratic_form_le _⟩).1 with h | h
  · rw [h, Place_1.valuation_eq_exp_neg_order]
  · exact h

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
