module
public import P.DerivationEvaluationChainRule_M86687
public import P.MapEvalNestedMvPolynomial_M11734

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses

namespace regular_system_independence

variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] {s r : ℕ}
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))

omit [Fintype γ] in
theorem map_eval_nested_mv_polynomial (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (eval_nested_mv_polynomial c x f) = eval_nested_mv_polynomial (φ ∘ c) (φ ∘ x) f := by
  unfold eval_nested_mv_polynomial
  rw [MvPolynomial.map_eval₂Hom, show φ.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom S') y f) (funext fun i => by cases i <;> rfl)

omit [Fintype γ] in
theorem derivation_eval_nested_polynomial (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (eval_polynomial_mv_polynomial c x Θ a) = eval_polynomial_mv_polynomial (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  unfold eval_polynomial_mv_polynomial
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (map_eval_nested_mv_polynomial φ c x)

omit [Fintype σ] [DecidableEq σ] in
theorem map_extended_substitution (φ : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.extended_substitution c t ϑ z l) = 𝒮.extended_substitution (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp only [MonicPolynomialSystem.extended_substitution, MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, map_sub, map_div₀, map_mul, map_sum, derivation_eval_nested_polynomial, Function.comp_apply]

def eval_polynomial_at_coordinate (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  eval_polynomial_mv_polynomial c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) - eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative f) *
    eval_polynomial_mv_polynomial c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) / eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype σ] [DecidableEq σ] in
theorem fiber_sum_eq_linear_combination (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z f = ∑ k, z k * eval_polynomial_at_coordinate 𝒮 c t ϑ k f := by
  simp only [MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, eval_polynomial_at_coordinate, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem evaluation_eq_sum_single (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ z l = ∑ k, z k * (eval_polynomial_at_coordinate 𝒮 c t ϑ k (𝒮.A l) / eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) -
      eval_polynomial_at_coordinate 𝒮 c t ϑ k 𝒮.B / eval_polynomial_mv_polynomial c t ϑ 𝒮.B) := by
  simp only [MonicPolynomialSystem.extended_substitution, fiber_sum_eq_linear_combination, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

omit [Fintype σ] [DecidableEq σ] in
theorem extended_substitution_sum_smul {β : Type} [Fintype β] (c : γ → S) (t : Fin s → S) (ϑ : S) (a : β → S)
    (w : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (∑ b, a b • w b) l = ∑ b, a b * 𝒮.extended_substitution c t ϑ (w b) l := by
  simp only [evaluation_eq_sum_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

theorem derivation_related_system (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.Regular_1 c t ϑ)
    (l : σ ⊕ Fin r) :
    D (𝒮.exists_geometric_bound_of_generators c t ϑ l) / 𝒮.exists_geometric_bound_of_generators c t ϑ l = 𝒮.extended_substitution c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : eval_polynomial_mv_polynomial c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, h0])
  have hA : eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, h0])
  have hxl := hx l
  have key : 𝒮.exists_geometric_bound_of_generators c t ϑ l * eval_polynomial_mv_polynomial c t ϑ 𝒮.B = eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) := by
    simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [MonicPolynomialSystem.extended_substitution, ← polynomial_descent_1 γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

end regular_system_independence

theorem intermediate_field_polynomial_condition_76 : intermediate_field_polynomial_condition_82 := by
  intro dual _ γ σ Ω _ _ _ _ _ _ s r 𝒮 c t ϑ hreg hind
  classical
  set κ := IntermediateField.adjoin ℚ (Set.range c ∪ Set.range t ∪ {ϑ})
  have hc : ∀ k, c k ∈ κ := fun k => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨k, rfl⟩))
  have ht : ∀ j, t j ∈ κ := fun j => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have theta_pos_1 : ϑ ∈ κ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hfg : κ.FG := IntermediateField.fg_adjoin_of_finite
    (((Set.finite_range c).union (Set.finite_range t)).union (Set.finite_singleton ϑ))
  let c' : γ → κ := fun k => ⟨c k, hc k⟩
  let t' : Fin s → κ := fun j => ⟨t j, ht j⟩
  let h_loc_19482 : κ := ⟨ϑ, theta_pos_1⟩
  let φ : κ →+* Ω := algebraMap κ Ω
  have hφc : φ ∘ c' = c := rfl
  have hφt : φ ∘ t' = t := rfl
  have h_loc_1558 : φ h_loc_19482 = ϑ := rfl
  have com_102 : ∀ f, φ (eval_polynomial_mv_polynomial c' t' h_loc_19482 f) = eval_polynomial_mv_polynomial c t ϑ f := fun f => by
    rw [regular_system_independence.derivation_eval_nested_polynomial]; rfl
  have h_loc_18213 : ∀ l, φ (𝒮.exists_geometric_bound_of_generators c' t' h_loc_19482 l) = 𝒮.exists_geometric_bound_of_generators c t ϑ l := fun l => by
    simp only [MonicPolynomialSystem.exists_geometric_bound_of_generators, map_div₀, com_102]
  obtain ⟨h1, h2, h3⟩ := hreg
  have h_loc_13664 : 𝒮.Regular_1 c' t' h_loc_19482 := by
    refine ⟨φ.injective ?_, fun h => h2 ?_, fun l h => h3 l ?_⟩
    · rw [com_102, h1, map_zero]
    · rw [← com_102, h, map_zero]
    · rw [← h_loc_18213, h, map_zero]
  let x : σ → κ := fun i => 𝒮.exists_geometric_bound_of_generators c' t' h_loc_19482 (.inl i)
  have h_loc_22936 : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.of_comp κ.val (by convert hind using 1; funext i; exact h_loc_18213 (.inl i))
  have h_loc_12856 : AlgebraicIndependent (⊥ : IntermediateField ℚ κ) x := h_loc_22936.extendScalars _
  obtain ⟨u, hu, hbasis⟩ := exists_isTranscendenceBasis_superset h_loc_12856.to_subtype_range
  obtain ⟨δ, -, hδ⟩ := dual κ ⊥ u Subtype.val hbasis
  have hxu : ∀ i, x i ∈ u := fun i => hu ⟨i, rfl⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i h => h_loc_13664.2.2 (.inl i) h
  let e := Fintype.equivFin σ
  let D : Fin (Fintype.card σ) → Derivation ℚ κ κ := fun b => x (e.symm b) • δ ⟨x (e.symm b), hxu _⟩
  have hD : ∀ b i, D b (x i) = if e.symm b = i then x i else 0 := by
    intro b i
    have := hδ ⟨x (e.symm b), hxu _⟩ ⟨x i, hxu i⟩
    simp only [D, Derivation.smul_apply, smul_eq_mul]
    rw [this]
    by_cases hb : e.symm b = i
    · subst hb; simp
    · have : (⟨x (e.symm b), hxu _⟩ : u) ≠ ⟨x i, hxu i⟩ := fun h => hb (h_loc_22936.injective (congrArg Subtype.val h))
      simp [this, hb]
  refine ⟨κ, hc, D, hfg, fun v => ⟨fun j => ∑ b, v (e.symm b) * φ (D b (t' j)), fun b => v (e.symm b),
    fun i => ?_⟩⟩
  have hw : Sum.elim (∑ b, v (e.symm b) • fun k => (D b ⟨c k, hc k⟩ : Ω))
      (fun j => ∑ b, v (e.symm b) * φ (D b (t' j))) =
      ∑ b, v (e.symm b) • (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) := by
    funext k
    cases k <;> simp [Finset.sum_apply, φ, c']
  rw [hw, regular_system_independence.extended_substitution_sum_smul]
  have bounded_field_representation_one : ∀ b, 𝒮.extended_substitution c t ϑ (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) =
      if e.symm b = i then 1 else 0 := by
    intro b
    rw [← hφc, ← hφt, ← h_loc_1558, ← regular_system_independence.map_extended_substitution]
    have h := regular_system_independence.derivation_related_system 𝒮 ((D b).restrictScalars ℤ) c' t' h_loc_19482 h_loc_13664 (.inl i)
    change (D b) (x i) / x i = 𝒮.extended_substitution c' t' h_loc_19482 (Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) at h
    rw [← h, hD]
    split_ifs <;> simp [hx0 i]
  simp only [bounded_field_representation_one, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_equiv e.symm _ (fun i' => if i' = i then v i' else 0) (fun b => by simp)]
  simp

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
