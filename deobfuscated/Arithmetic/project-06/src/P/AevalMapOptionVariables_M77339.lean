module
public import P.NumberFieldLinearIndependenceBound_M66576
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.HeightOneArithmetic
open MvPolynomial w_arith.V.EffectiveForm_1

namespace algebraic_parameter_bound

theorem aeval_map_option_variables {τ K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (t : τ → K) (θ : S)
    (H : MvPolynomial (Option τ) ℤ) :
    aeval t (map (aeval (R := ℤ) fun _ : Unit => θ).toRingHom
      (sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H))) =
      aeval (fun o : Option τ => o.elim (θ : K) t) H := by
  have h : (aeval t).toRingHom.comp ((map (aeval (R := ℤ) fun _ : Unit => θ).toRingHom).comp
      ((sumAlgEquiv ℤ τ Unit).toRingEquiv.toRingHom.comp (rename (Equiv.optionEquivSumPUnit τ)).toRingHom)) =
      (aeval fun o : Option τ => o.elim (θ : K) t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [sumAlgEquiv_C_inl]
    · intro o
      cases o <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact DFunLike.congr_fun h H

theorem coe_aeval_unit {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (θ : S) (c : MvPolynomial Unit ℤ) :
    ((aeval fun _ : Unit => θ) c : K) = aeval (fun _ : Unit => (θ : K)) c := by
  have h : S.val.toRingHom.comp (aeval (R := ℤ) fun _ : Unit => θ).toRingHom = (aeval (R := ℤ) fun _ : Unit => (θ : K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp
  exact DFunLike.congr_fun h c

end algebraic_parameter_bound

open algebraic_parameter_bound in
theorem algebraic_parameter_estimate : algebraic_parameter_bound := by
  intro g K τ _ _ t θ ht hθ hsize
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_mem_1351⟩ := hsize
  have h_mem_1539 : θ ∈ Subalgebra.algebraicClosure ℚ K := (Subalgebra.mem_algebraicClosure ℚ K).2 hθ
  have hS : AlgebraicIndependent (Subalgebra.algebraicClosure ℚ K) t := ht.subalgebraAlgebraicClosure
  obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_25116, -⟩ := bombieri_lang_height_conjecture_holds_1 (Option τ) (τ ⊕ Unit) g g H H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := bombieri_lang_height_conjecture_holds_1 τ Unit g g 0 0
  have hb2 := h_loc_25116 h_loc_24104 (Equiv.optionEquivSumPUnit τ)
  have hle_122 : sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H) ≠ 0 := by
    intro h
    apply h_ne_zero_173
    have h1 : rename (Equiv.optionEquivSumPUnit τ) H = 0 :=
      (sumAlgEquiv ℤ τ Unit).injective (h.trans (map_zero _).symm)
    exact rename_injective _ (Equiv.injective _) (h1.trans (map_zero _).symm)
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hle_122
  have hQ : map (aeval (R := ℤ) fun _ : Unit => (⟨θ, h_mem_1539⟩ : Subalgebra.algebraicClosure ℚ K)).toRingHom
      (sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H)) = 0 := by
    refine (injective_iff_map_eq_zero
      (aeval t : MvPolynomial τ (Subalgebra.algebraicClosure ℚ K) →ₐ[_] K)).1 hS _ ?_
    rw [aeval_map_option_variables]
    exact h_mem_1351
  refine ⟨_, hm, hsum _ hb2 m, ?_⟩
  have h1 := congrArg (fun q : MvPolynomial τ (Subalgebra.algebraicClosure ℚ K) => q.coeff m) hQ
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  have h2 := congrArg Subtype.val h1
  exact (coe_aeval_unit _ ⟨θ, h_mem_1539⟩ _).symm.trans h2

end w_arith.HeightOneArithmetic
