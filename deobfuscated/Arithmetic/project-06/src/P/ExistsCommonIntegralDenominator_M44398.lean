import P.HeightSubNatLe_M96261

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Polynomial w_arith.D

variable {F : Type} [Field F] [NumberField F]

theorem exists_common_integral_denominator_3 (hb : logarithmic_height_finite_place_condition) (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) :
    ∃ m : 𝓞 F, m ≠ 0 ∧ w_arith.translated_modular_norm.lie_hom_of_commutator m ≤ local_polynomial_height G α β lam + 2 * logarithmic_field_height F ∧
      (∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧
        w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ local_polynomial_height G α β lam + 2 * logarithmic_field_height F) ∧
      (∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ local_polynomial_height G α β lam + 2 * logarithmic_field_height F) ∧
      (∃ y : 𝓞 F, (y : F) = m * α ∧ w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ local_polynomial_height G α β lam + 2 * logarithmic_field_height F) ∧
      (∃ y : 𝓞 F, (y : F) = m * β ∧ w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ local_polynomial_height G α β lam + 2 * logarithmic_field_height F) := by
  classical
  set B := local_polynomial_height G α β lam + 2 * logarithmic_field_height F with h_arg_4920
  have hB0 : 0 ≤ B := by
    have := local_polynomial_height_nonneg G α β lam
    have := one_le_logarithmic_field_height (F := F)
    linarith
  let x : ((Σ _ : ℕ, Fin 2 →₀ ℕ) ⊕ ((Fin 2 →₀ ℕ) ⊕ Fin 2)) → F :=
    Sum.elim (fun p => (G.coeff p.1).coeff p.2) (Sum.elim lam.coeff ![α, β])
  let s := (G.support.sigma fun i => (G.coeff i).support).disjSum (lam.support.disjSum (Finset.univ : Finset (Fin 2)))
  have hsum : ∑ k ∈ s, AbcStatement_1.ht (x k) = local_polynomial_height G α β lam := by
    simp only [s, x, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_sigma, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold local_polynomial_height bivariate_coefficient_height hP_1
    ring
  obtain ⟨m, y, hm0, hml, hy⟩ := hb F _ s x
  rw [hsum] at hml hy
  have h0 : w_arith.translated_modular_norm.lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
    simp [w_arith.translated_modular_norm.lie_hom_of_commutator, w_arith.D.CommonModulusApproximation_1.house_zero]
  have house_zero_2 : ∀ z : F, z = 0 → ∃ y : 𝓞 F, (y : F) = m * z ∧ w_arith.translated_modular_norm.lie_hom_of_commutator y ≤ B := fun z hz =>
    ⟨0, by rw [hz, mul_zero]; rfl, by rw [h0]; exact hB0⟩
  refine ⟨m, hm0, hml, fun i e => ?_, fun e => ?_, ?_, ?_⟩
  · by_cases hmem : (⟨i, e⟩ : Σ _ : ℕ, Fin 2 →₀ ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · exact ⟨y (Sum.inl ⟨i, e⟩), hy _ (Finset.inl_mem_disjSum.2 hmem)⟩
    · refine house_zero_2 _ ?_
      simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
        not_not] at hmem
      rcases hmem with h | h
      · rw [h]; rfl
      · exact h
  · by_cases hmem : e ∈ lam.support
    · exact ⟨y (Sum.inr (Sum.inl e)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.2 hmem))⟩
    · exact house_zero_2 _ (by rwa [MvPolynomial.mem_support_iff, not_not] at hmem)
  · exact ⟨y (Sum.inr (Sum.inr 0)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩
  · exact ⟨y (Sum.inr (Sum.inr 1)), hy _ (Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_univ _)))⟩

end w_arith.AllDegreesForm_1
