module
public import P.UnivariateSpecializationCondition_M85885

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.MvPolynomialSubstitution_2
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

theorem constant_label_weight (p : ℕ) {ι : Type} {dep : ι → ℕ} (t : ℝ) (c : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (fun _ => t) c = t * finrank_adjoin_le_card_of_galois_labels p 1 c := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.MvPolynomialSubstitution_2

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition in
theorem w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.indicator_decomposition_polynomial_identity : w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.polynomial_model_le_weight_filtration := by
  intro p _ K _ _ n α β _ _ den num T k θ a P hT hP
  classical
  have hgen : ∀ (τ : α ⊕ β → ℝ) (B : ℝ), T (P ^ (a + θ)) ∈ weight_filtration_1 p _ K τ B → (∀ l, 0 ≤ τ l) →
      polynomial_model_submodule p K n T θ a P ≤ weight_filtration_1 p _ K τ B := by
    intro τ B hB hτ
    refine Submodule.span_le.mpr ?_
    rintro x ⟨I, -, rfl⟩
    have h := derivative_mem_weight_filtration_2 I hB
    exact mem_iff_support_weight_le.2 fun c hc => le_trans (mem_iff_support_weight_le.1 h c hc) (by linarith [degree_nonneg_of_effective (p := p) hτ I])
  refine ⟨fun k' hk' => ?_, fun τ t₀ γ ht₀ hτ hγ h_loc_6642 => ?_⟩
  · refine hgen 1 k' ?_ (fun _ => by simp)
    have h1 := hT.deg 1 1 _ _ zero_le_one (fun _ => ⟨by simp, by simp⟩) (pow_mem_weight_filtration_4 hP (a + θ))
    refine mem_iff_support_weight_le.2 fun c hc => le_trans (mem_iff_support_weight_le.1 h1 c hc) ?_
    have hk : ((polynomial_degree_parameter n k θ a : ℕ) : ℝ) ≤ k' := by exact_mod_cast hk'
    simp only [polynomial_degree_parameter] at hk
    push_cast at hk ⊢
    linarith
  · have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
    have h_loc_6280 : P ∈ weight_filtration_1 p _ K τ (t₀ * k) := mem_iff_support_weight_le.2 fun c hc => by
      have e1 := adjoint_bound_mono (p := p) (ω' := fun _ => t₀) (fun l => (hτ l).2) c
      rw [MvPolynomialSubstitution_2.constant_label_weight] at e1
      have e2 := mem_iff_support_weight_le.1 hP c hc
      linarith [mul_le_mul_of_nonneg_left e2 ht₀]
    have ten_101 : P ^ (a + θ) ∈ weight_filtration_1 p _ K τ (a * γ + θ * (t₀ * k)) := by
      rw [pow_add]
      exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_loc_6642 a) (pow_mem_weight_filtration_4 h_loc_6280 θ)
    have h1 := hT.deg τ t₀ _ _ ht₀ hτ ten_101
    refine hgen τ _ (mem_iff_support_weight_le.2 fun c hc => le_trans (mem_iff_support_weight_le.1 h1 c hc) (le_of_eq ?_)) h_le_4907
    push_cast
    ring
