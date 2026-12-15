module
public import P.IsEtalePolynomialPresentation_M94985

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open ApproximateRootTranslations

theorem independence_support_bound : polynomial_support_condition_12 := by
  intro hΨ h_loc_8800 p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ 𝒟 μ ε δ₀ δ h_arg_4253 ϖ y t e β
    ⟨ω, hω⟩ h₀ hs hε he hdiff
  obtain ⟨Ψ, h_loc_22401, h_loc_17562⟩ := hΨ p g n n' ι B S R K 𝒟
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin g → (L → A) →ₗ[A] A, ∀ b x, Λ b x = ∑ l, x l * e (Ψ b (ω l)) :=
    ⟨fun b =>
      { toFun := fun x => ∑ l, x l * e (Ψ b (ω l))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have com_102 : ∀ b η, Λ b (μ.specialization_at_marked_point y η) = e (Ψ b η) := by
    intro b η
    conv_rhs => rw [hω η, map_sum, map_sum]
    simp [hΛ, TranslationTestFamily.specialization_at_marked_point, Algebra.smul_def, he]
  have hu : ∀ a b, Λ b (μ.specialization_at_marked_point y (h_arg_4253 a) + ∑ s, t s • μ.specialization_at_marked_point y (ϖ s a)) =
      if a = b then y ε else 0 := by
    intro a b
    simp [map_sum, com_102, h_loc_17562 _ _ _ h₀, h_loc_17562 _ _ _ (hs _), he, apply_ite y]
  have hd : ∀ b j, Λ b (μ.specialization_at_marked_point y (𝒟.translation_linear_map (μ.func (β j)))) = 0 := by
    intro b j
    rw [com_102, h_loc_22401, map_zero]
  have hli : LinearIndependent A (Sum.elim
      (fun a => μ.specialization_at_marked_point y (h_arg_4253 a) + ∑ s, t s • μ.specialization_at_marked_point y (ϖ s a))
      fun j => μ.specialization_at_marked_point y (𝒟.translation_linear_map (μ.func (β j)))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hl : ∀ a, c (.inl a) = 0 := fun b => by
      have h := congrArg (Λ b) hc
      rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at h
      simp only [Sum.elim_inl, Sum.elim_inr, map_smul, hu, hd, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero,
        map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hε
    have hr := Fintype.linearIndependent_iff.mp hdiff (fun j => c (.inr j))
      (by simpa [Fintype.sum_sum_type, hl] using hc)
    rintro (a | j)
    exacts [hl a, hr j]
  obtain ⟨γ, hγ⟩ := h_loc_8800 A (Fin g ⊕ Fin r) L _ hli
  exact ⟨γ, by rwa [TranslationTestFamily.principal_minor_matrix_substitution]⟩

end w_arith.AbelianHeights_1.valuation_level_condition
