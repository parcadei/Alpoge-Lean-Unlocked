import P.WittColumnTransform_M32587

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

private lemma coeff_pow_mem_witt_evaluation {p : ℕ} {m : ℕ} {K S η : Type} [Field K]
    [CommRing S] [Algebra K S] (x : η → WittVector p S) (γ : Mat_100 fun _ : η => m + 1) :
    γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) ∈
      witt_evaluation_submodule p K (m + 1) x (finrank_adjoin_le_card_of_galois_labels p (1 : η → ℝ) γ) := by
  refine ⟨monomial γ (1 : K), ?_, ?_⟩
  · change monomial γ (1 : K) ∈ restrictSupport K _
    rw [mem_restrictSupport_iff]
    intro a ha
    have : a = γ := by simpa using support_monomial_subset ha
    simp only [Set.mem_ofPred_eq, this, le_refl]
  · simp [ev, aeval_monomial]

private lemma coeff_eq_sum_support {p : ℕ} {m : ℕ} {S η : Type} [CommRing S]
    (x : η → WittVector p S) (F : Pol_101 S fun _ : η => m + 1) :
    ev S _ x F = ∑ γ ∈ F.support, F.coeff γ * γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [ev, aeval_monomial]
  rfl

theorem prime_matrix_statement_holds : witt_column_eval_mem_product := by
  intro hL p _ m c d K S ι κ η _ _ _ _ ν w 𝔅 k G hν hG exists_weighted_homogeneous_monic_relation
  obtain ⟨hmono, -, hmul, -, -, -, -, hsub⟩ := hL p K (m + 1) η S w
  set y : ι × κ → WittVector p S := fun q => ν q.1 q.2
  set z : ι → WittVector p S := fun l => ν l k
  rw [coeff_eq_sum_support]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  rw [coeff_map]
  change ev S _ y (G.coeff γ) * _ ∈ _
  rw [coeff_eq_sum_support, Finset.sum_mul]
  refine Submodule.sum_mem _ fun b hb => ?_
  have analytic_polynomial_condition_of_special_linear : (G.coeff γ).coeff b ≠ 0 := mem_support_iff.mp hb
  have hB : (G.coeff γ).coeff b ∈ 𝔅 := hG γ b
  have h1 := hsub (ι × κ) y c _ (fun q => hν q.1 q.2) (coeff_pow_mem_witt_evaluation (K := K) y b)
  have h2 := hsub ι z c _ (fun l => hν l k) (coeff_pow_mem_witt_evaluation (K := K) z γ)
  have h3 := hmul _ _ _ _ h1 h2
  have hle : (c : ℝ) * finrank_adjoin_le_card_of_galois_labels p (1 : ι × κ → ℝ) b + c * finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) γ ≤ ((c * d : ℕ) : ℝ) := by
    have := exists_weighted_homogeneous_monic_relation γ b analytic_polynomial_condition_of_special_linear
    rw [← mul_add]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
  rw [mul_assoc]
  exact Submodule.mul_mem_mul hB (hmono hle h3)

end w_arith.FixedDegree_1
