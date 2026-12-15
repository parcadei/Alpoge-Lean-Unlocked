import P.PointedExtensionSubstitution_M63410

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints

private theorem bounded_rename_of_injective_1 {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem subst_rename_left {σ γ γ' : Type} {r : ℕ} (c : γ → ℚ) (c' : γ' → ℚ)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    MultivariateArithmetic.exponential_integrability_inequality.subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r))
        P) =
      rename Sum.inl (MultivariateArithmetic.exponential_integrability_inequality.subst c P) := by
  simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem subst_extend_constants {ι γ γ' : Type} (c : γ → ℚ) (c' : γ' → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MultivariateArithmetic.exponential_integrability_inequality.subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) =
        MultivariateArithmetic.exponential_integrability_inequality.subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι ℚ) = Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, aeval_rename, h]

private theorem aeval_substitution {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (MultivariateArithmetic.exponential_integrability_inequality.subst c P) = eval_sum_vars c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = eval_sum_vars c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [eval_sum_vars]
    · rintro (k | l) <;> simp [eval_sum_vars]
  exact RingHom.congr_fun h P

private theorem pderiv_inr_rename_inl {σ ν : Type} (Q : MvPolynomial σ ℚ) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem finite_family_property : polynomial_degree_hypothesis := by
  intro σ γ' _ _ r g 𝓛 c' x V A hS hA
  classical
  have hF : ∀ l, MultivariateArithmetic.exponential_integrability_inequality.subst (Sum.elim 𝓛.c c') (lifted_relation_family 𝓛 γ' (.inl l)) =
      rename Sum.inl (MultivariateArithmetic.exponential_integrability_inequality.subst 𝓛.c (𝓛.R l)) :=
    fun l => subst_rename_left 𝓛.c c' (𝓛.R l)
  have hG : ∀ i, MultivariateArithmetic.exponential_integrability_inequality.subst (Sum.elim 𝓛.c c') (lifted_relation_family 𝓛 γ' (.inr i)) =
      MultivariateArithmetic.exponential_integrability_inequality.subst 𝓛.c (𝓛.ρ i) :=
    fun i => subst_extend_constants 𝓛.c c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact bounded_rename_of_injective_1 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact bounded_rename_of_injective_1 (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, aeval_substitution]
      exact hA.zero i
  · intro v wed_100 hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact wed_100 _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, pderiv_inr_rename_inl] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have dif_105 := hA.jacobian_ne_zero
      rw [complement_jacobian, AlgHom.map_det] at dif_105
      by_contra eva_108
      refine dif_105 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, eva_108, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
