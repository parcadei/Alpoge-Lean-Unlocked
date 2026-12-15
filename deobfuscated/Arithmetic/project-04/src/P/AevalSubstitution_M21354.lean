module
public import P.RelationTermSubstitution_M51548

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality

namespace coordinate_condition_of_etale_substitution

private theorem sum_mul_pderiv_rename {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

private theorem aeval_substitution {π ι F : Type} [Field F] (p : π → F) (x : ι → F) (q : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p q) = aeval (Sum.elim p x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

private theorem pderiv_aeval_sum_inr {π ι F : Type} [Field F] (p : π → F) (l : ι) (q : MvPolynomial (π ⊕ ι) ℤ) :
    pderiv l (subst p q) = subst p (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

private theorem directional_derivative_subst {π ι F : Type} [Fintype π] [Fintype ι] [Field F] (p : π → F) (v x : ι → F)
    (q : MvPolynomial (π ⊕ ι) ℤ) :
    ∑ l, v l * aeval x (pderiv l (subst p q)) =
      ∑ l, Sum.elim (fun _ => (0 : F)) v l * aeval (Sum.elim p x) (pderiv l q) := by
  simp [Fintype.sum_sum_type, pderiv_aeval_sum_inr, aeval_substitution]

end coordinate_condition_of_etale_substitution

open coordinate_condition_of_etale_substitution in
theorem extension_degree_bound_8 : coordinate_condition_of_etale_substitution := by
  intro X τ _ ω S c a h_loc_14065 hT ha
  classical
  set p : Fin X.m ⊕ Fin X.s → ℚ := X.z.val ∘ X.y
  set t₀ : Fin X.s ⊕ τ → ℚ := Sum.elim (X.z.val ∘ X.T) ω
  have memU : ∀ j, (Sum.inl j : S.γ ⊕ τ) ∈ relation_term_substitution X S a ↔ j ∈ S.U ∧ ∀ k, a k ≠ j := by
    intro j; simp [relation_term_substitution]
  have mem_of_commutator_vanishes : ∀ t, (Sum.inr t : S.γ ⊕ τ) ∈ relation_term_substitution X S a ↔ (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T := by
    intro t; simp [relation_term_substitution]
  have hpc : ∀ k, p (.inl k) = c (a k) := fun k => ((ha k).2).symm
  have hpT : Sum.elim p (Sum.elim c ω) ∘ (Sum.elim (fun l => Sum.inr (Sum.inl l))
      (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')) :
        S.γ ⊕ (Fin X.s ⊕ τ) → (Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) = Sum.elim c t₀ := by
    ext (j | i | t) <;> rfl
  have h_inj_75 : Function.Injective (Sum.elim (fun l => Sum.inr (Sum.inl l))
      (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')) :
        S.γ ⊕ (Fin X.s ⊕ τ) → (Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) := by
    rintro (a | a | a) (b | b | b) h <;> simp_all
  have h_inj_149 : Function.Injective (fun l => Sum.inr (Sum.inl l) : S.γ → (Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) := by
    intro a b h; simpa using h
  have hH : ∀ j, j ∉ S.U → extended_variable_polynomial_1 X S a (.inl j) = rename (fun l => Sum.inr (Sum.inl l)) (S.H j) := by
    intro j hj
    have hk : ¬ ∃ k, a k = j := by rintro ⟨k, rfl⟩; exact hj (ha k).1
    simp [extended_variable_polynomial_1, hk, hj]
  have hR : ∀ t, (Sum.inr t : Fin X.s ⊕ τ) ∉ S.T → extended_variable_polynomial_1 X S a (.inr t) =
      rename (Sum.elim (fun l => Sum.inr (Sum.inl l))
        (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t'))) (S.R (.inr t)) := by
    intro t ht
    simp [extended_variable_polynomial_1, ht]
  have hA : ∀ j (h : ∃ k, a k = j), extended_variable_polynomial_1 X S a (.inl j) =
      MvPolynomial.X (.inr (.inl j)) - MvPolynomial.X (.inl (.inl h.choose)) := by
    intro j h
    simp [extended_variable_polynomial_1, h]
  refine ⟨fun l hl => ?_, fun v wed_100 hsum => ?_⟩
  · beta_reduce
    rcases l with j | t
    · by_cases h : ∃ k, a k = j
      · rw [hA j h, aeval_substitution]
        simp [hpc, h.choose_spec]
      · have hj : j ∉ S.U := fun hj => hl ((memU j).2 ⟨hj, fun k hk => h ⟨k, hk⟩⟩)
        rw [hH j hj, aeval_substitution, aeval_rename]
        exact h_loc_14065.1.1 j hj
    · have ht : (Sum.inr t : Fin X.s ⊕ τ) ∉ S.T := fun h => hl ((mem_of_commutator_vanishes t).2 h)
      rw [hR t ht, aeval_substitution, aeval_rename, hpT]
      have h₂ : aeval t₀ (subst c (S.R (.inr t))) = 0 := h_loc_14065.2.1 (.inr t) ht
      rwa [aeval_substitution] at h₂
  have hc : (fun j => v (.inl j)) = 0 := by
    refine h_loc_14065.1.2 _ (fun j hj => ?_) (fun j hj => ?_)
    · by_cases h : ∃ k, a k = j
      · have := hsum (.inl j) (fun hm => ((memU j).1 hm).2 _ h.choose_spec)
        beta_reduce at this
        rw [hA j h, directional_derivative_subst] at this
        simpa [Fintype.sum_sum_type, pderiv_X, Pi.single_apply] using this
      · exact wed_100 _ ((memU j).2 ⟨hj, fun k hk => h ⟨k, hk⟩⟩)
    · have := hsum (.inl j) (fun hm => hj ((memU j).1 hm).1)
      beta_reduce at this
      rw [hH j hj, directional_derivative_subst, sum_mul_pderiv_rename h_inj_149] at this
      exact this
  have hc' : ∀ j, v (.inl j) = 0 := fun j => congrFun hc j
  have hτ : (Sum.elim (fun _ => (0 : ℚ)) (fun t => v (.inr t)) : Fin X.s ⊕ τ → ℚ) = 0 := by
    refine h_loc_14065.2.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · rcases l with i | t
      · rfl
      · exact wed_100 _ ((mem_of_commutator_vanishes t).2 hl)
    · rcases i with i | t
      · exact absurd (hT i) hi
      · have := hsum (.inr t) (fun hm => hi ((mem_of_commutator_vanishes t).1 hm))
        beta_reduce at this
        rw [hR t hi, directional_derivative_subst, sum_mul_pderiv_rename h_inj_75, hpT, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun j _ => by simp [hc']), zero_add] at this
        change ∑ l, _ * aeval t₀ (pderiv l (subst c (S.R (.inr t)))) = 0
        simp only [pderiv_aeval_sum_inr, aeval_substitution]
        refine (Finset.sum_congr rfl fun l _ => ?_).trans this
        rcases l with i | t <;> rfl
  funext l
  rcases l with j | t
  · exact hc' j
  · exact congrFun hτ (.inr t)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
