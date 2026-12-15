import P.LinearSystemSolutionQuotSizeBound_M25056

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Fintype (card)

namespace polynomial_fiber_condition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def exists_analytic_spanning_family (κ : AnalyticLocalSection σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem analytic_section_encoding_injective : Function.Injective (exists_analytic_spanning_family : AnalyticLocalSection σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [exists_analytic_spanning_family, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def substitution_index_data (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem encoding_mem_of_weight_bound {W : ℕ} {κ : AnalyticLocalSection σ s s' r} (h : κ.valuation_weight_bound W) :
    exists_analytic_spanning_family κ ∈ substitution_index_data σ s s' r W := by
  simp only [substitution_index_data, exists_analytic_spanning_family, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
    Finset.mem_Icc, true_and, and_true]
  intro l
  have := h.1 l
  omega

theorem card_equiv_le_factorial : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem card_section_encodings_le (W : ℕ) : (substitution_index_data σ s s' r W).card ≤ monomial_count_bound_1 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have h_loc_14752 : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, h_loc_14752, Finset.prod_const, Finset.card_univ, hN]
  simp only [substitution_index_data, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := card_equiv_le_factorial (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold monomial_count_bound_1
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end polynomial_fiber_condition

open polynomial_fiber_condition in
theorem polynomial_fiber : polynomial_fiber_condition := by
  intro σ _ _ s s' r W
  have hsub : exists_analytic_spanning_family '' {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W} ⊆ ↑(substitution_index_data σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact encoding_mem_of_weight_bound hκ
  have hinj : Set.InjOn exists_analytic_spanning_family {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W} := analytic_section_encoding_injective.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (exists_analytic_spanning_family '' {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W}).ncard ≤
        (↑(substitution_index_data σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (substitution_index_data σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ monomial_count_bound_1 (card σ + r) s' W := card_section_encodings_le W

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
