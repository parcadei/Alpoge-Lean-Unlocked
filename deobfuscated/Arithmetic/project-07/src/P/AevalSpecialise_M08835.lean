module
public import P.ShadowVariableSupport_M66704

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.FieldWithFinitelyGeneratedSubfield
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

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

private theorem aeval_specialise {γ σ F : Type} [Field F] (c : γ → F) (t : σ → F)
    (p : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) p : MvPolynomial σ F) = aeval (Sum.elim c t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    rcases n with j | i <;> simp

private theorem pderiv_aeval_constants {γ σ F : Type} [Field F] (c : γ → F) (s : σ)
    (p : MvPolynomial (γ ⊕ σ) ℤ) :
    pderiv s (aeval (Sum.elim (fun j => C (c j)) X) p : MvPolynomial σ F) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr s) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rcases n with j | i
    · simp [hp]
    · by_cases h : i = s <;> simp [hp, h]

theorem polynomial_degree_condition_102 : bounded_polynomial_evaluation_2 := by
  intro σ ν F _ _ _ _ _ ρ S x c hρ dif_105 h_loc_14065
  classical
  have memU : ∀ j, (Sum.inl j : S.γ ⊕ (σ ⊕ ν)) ∈ shadow_variable_support ν S ↔ j ∈ S.U := by simp [shadow_variable_support]
  have mem_of_commutator_vanishes : ∀ i, (Sum.inr (Sum.inl i) : S.γ ⊕ (σ ⊕ ν)) ∈ shadow_variable_support ν S ↔ i ∈ S.T := by simp [shadow_variable_support]
  have h_loc_24481 : ∀ k, (Sum.inr (Sum.inr k) : S.γ ⊕ (σ ⊕ ν)) ∉ shadow_variable_support ν S := by simp [shadow_variable_support]
  have hinj : Function.Injective (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) : S.γ ⊕ σ → S.γ ⊕ (σ ⊕ ν)) := by
    rintro (a | a) (b | b) h <;> simp_all
  have hcomp : (Sum.elim c x ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) : S.γ ⊕ σ → F) =
      Sum.elim c (x ∘ Sum.inl) := by
    ext (a | a) <;> rfl
  refine ⟨fun l hl => ?_, fun v wed_100 hsum => ?_⟩
  · rcases l with j | i | k
    · simp only [shadow_polynomial_substitution, Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact h_loc_14065.1.1 j fun h => hl ((memU j).2 h)
    · simp only [shadow_polynomial_substitution, Sum.elim_inr, Sum.elim_inl, aeval_rename, hcomp, ← aeval_specialise]
      exact h_loc_14065.2.1 i fun h => hl ((mem_of_commutator_vanishes i).2 h)
    · simp only [shadow_polynomial_substitution, Sum.elim_inr, aeval_rename, Sum.elim_comp_inr]
      exact hρ k
  have hc : (fun j => v (.inl j)) = 0 := by
    refine h_loc_14065.1.2 _ (fun j hj => wed_100 _ ((memU j).2 hj)) fun j hj => ?_
    have := hsum (.inl j) fun h => hj ((memU j).1 h)
    simp only [shadow_polynomial_substitution, Sum.elim_inl] at this
    rwa [sum_mul_pderiv_rename Sum.inl_injective, Sum.elim_comp_inl] at this
  have hc' : ∀ j, v (.inl j) = 0 := fun j => congrFun hc j
  have hs : (fun i => v (.inr (.inl i))) = 0 := by
    refine h_loc_14065.2.2 _ (fun i hi => wed_100 _ ((mem_of_commutator_vanishes i).2 hi)) fun i hi => ?_
    have := hsum (.inr (.inl i)) fun h => hi ((mem_of_commutator_vanishes i).1 h)
    simp only [shadow_polynomial_substitution, Sum.elim_inr, Sum.elim_inl] at this
    rw [sum_mul_pderiv_rename hinj, hcomp, Fintype.sum_sum_type] at this
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hc', zero_mul, Finset.sum_const_zero,
      zero_add] at this
    simpa only [pderiv_aeval_constants, aeval_specialise] using this
  have hs' : ∀ i, v (.inr (.inl i)) = 0 := fun i => congrFun hs i
  have hν : (fun k => v (.inr (.inr k))) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero dif_105 (funext fun k => ?_)
    have := hsum (.inr (.inr k)) (h_loc_24481 k)
    simp only [shadow_polynomial_substitution, Sum.elim_inr] at this
    rw [sum_mul_pderiv_rename Sum.inr_injective, Sum.elim_comp_inr, Fintype.sum_sum_type] at this
    simp only [hs', zero_mul, Finset.sum_const_zero, zero_add] at this
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  funext l
  rcases l with j | i | k
  · exact hc' j
  · exact hs' i
  · exact congrFun hν k

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.FieldWithFinitelyGeneratedSubfield
