import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace weighted_polynomial_endomorphism

variable {Ω J : Type} [Field Ω] [Fintype J] {r : ℕ}

omit [Fintype J] in
theorem eval_sum_base_change_derivations (σ : Fin r ≃ J) (d : J → Ω) (a : Fin r → Ω) (j : J) :
    (∑ i, a i • d (σ i) • Pi.single (σ i) (1 : Ω) : J → Ω) j = a (σ.symm j) * d j := by
  rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro i _ hi
    have h : σ i ≠ j := fun h => hi (by simp [← h])
    simp [h.symm]
  · simp

theorem weighted_sup_single_estimate (σ : Fin r ≃ J) (b : Valuation Ω ℝ≥0) (m : J → ℝ≥0) (d : J → Ω)
    (hm : ∀ j, m j ≠ 0) (hd : ∀ j, b (d j) = m j) :
    valued_family_condition b (fun z : J → Ω => Finset.univ.sup fun j => b (z j) / m j)
      (fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) := by
  intro a
  simp only [eval_sum_base_change_derivations, map_mul, hd, mul_div_cancel_right₀ _ (hm _)]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ _)
  · have h := Finset.le_sup (f := fun j => b (a (σ.symm j))) (Finset.mem_univ (σ i))
    simpa using h

theorem valuation_extension_estimate (σ : Fin r ≃ J) (d : J → Ω) (hd : ∀ j, d j ≠ 0) :
    Submodule.span Ω (Set.range fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  rw [← Finset.univ_sum_single z]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 : Pi.single j (z j) =
      (z j * (d j)⁻¹) • (d (σ (σ.symm j)) • Pi.single (σ (σ.symm j)) (1 : Ω)) := by
    rw [Equiv.apply_symm_apply, smul_smul, inv_mul_cancel_right₀ (hd j)]
    ext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ.symm j, rfl⟩)

theorem eq_of_ratio_multiplier_eq {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : eta_100 x = eta_100 y) : x = y := by
  have h' : Real.log x = Real.log y := by simpa [eta_100] using h
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h'
  exact_mod_cast this

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem uniform_extension_finset (hA : ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (p : ι → AbsoluteValueExtensionPoint L t → Prop) (h : ∀ j ∈ s, uniform_extension_property (p j)) :
    uniform_extension_property fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ _ j hj => by simp at hj⟩
  | insert j s hj ih =>
    obtain ⟨a, ha, hb⟩ := hA _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨a, ha, fun b hb' i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hb b hb').1
    · exact (hb b hb').2 i hi

end weighted_polynomial_endomorphism

theorem weighted_polynomial_endomorphism : polynomial_valuation_condition_17 := by
  intro hB L Ω _ _ _ t ht J _ l hl
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht (J → Ω) (J → Ω) (J → Ω)
  let σ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  choose c hc0 hcb using fun j b => (hl j).1 b
  have hlo_200 : ∀ j b, l j b ≠ 0 := fun j b => by
    rw [← hcb j b]; exact (Valuation.ne_zero_iff _).mpr (hc0 j b)
  choose h_loc_11212 h_loc_8813 using fun j => (hl j).2.1
  have : ∀ j, FiniteDimensional L⟮t⟯ (h_loc_11212 j).1 := fun j => (h_loc_11212 j).2
  let N : IterateUpperBound L t := ⟨⨆ j, (h_loc_11212 j).1, IntermediateField.finiteDimensional_iSup_of_finite⟩
  have h_le_6503 : ∀ j, (h_loc_11212 j).1 ≤ N.1 := fun j => le_iSup (fun j => (h_loc_11212 j).1) j
  let e₀ : Fin (Fintype.card J) → J → Ω := fun i => (fun _ : J => (1 : Ω)) (σ i) • Pi.single (σ i) 1
  have h_loc_16935 : Submodule.span Ω (Set.range e₀) = ⊤ :=
    weighted_polynomial_endomorphism.valuation_extension_estimate σ (fun _ : J => (1 : Ω)) fun _ => one_ne_zero
  have h_loc_11045 : ∀ (a : Fin (Fintype.card J) → Ω) j, (∑ i, a i • e₀ i) j = a (σ.symm j) :=
      fun a j => by
    have h := weighted_polynomial_endomorphism.eval_sum_base_change_derivations σ (fun _ : J => (1 : Ω)) a j
    rw [mul_one] at h; exact h
  have h_loc_19963 : ∀ j (b b' : AbsoluteValueExtensionPoint L t), AbsoluteValueExtensionPoint.SamePowerClasses N b b' → l j b = l j b' := fun j b b' h =>
    weighted_polynomial_endomorphism.eq_of_ratio_multiplier_eq (hlo_200 j b) (hlo_200 j b') (h_loc_8813 j b b' fun a ha => h a (h_le_6503 j ha))
  have valuation_test_element : is_bounded_subspace (exists_rational_shift_diagonal l) (⊤ : Submodule Ω (J → Ω)) := by
    refine ⟨fun b => ⟨_, _, weighted_polynomial_endomorphism.valuation_extension_estimate σ (fun j => c j b) fun j => hc0 j b,
      weighted_polynomial_endomorphism.weighted_sup_single_estimate σ b.1 (fun j => l j b) (fun j => c j b) (fun j => hlo_200 j b) fun j => hcb j b⟩,
      N, _, e₀, h_loc_16935, ?_, ?_⟩
    · intro γ b b' h_cont_63 a
      have hs : AbsoluteValueExtensionPoint.SamePowerClasses N b b' := fun x hx => by
        rw [h_cont_63 x]; congr 1; exact (γ.commutes ⟨x, hx⟩).symm
      have hl' : ∀ j, l j b' = l j b := fun j => (h_loc_19963 j b b' hs).symm
      show (Finset.univ.sup fun j => b'.1 ((∑ i, a i • e₀ i) j) / l j b') =
        Finset.univ.sup fun j => b.1 ((∑ i, γ (a i) • e₀ i) j) / l j b
      have h_loc_13368 : ∀ x, b'.1 x = b.1 (γ x) := h_cont_63
      simp only [h_loc_11045, h_loc_13368, hl']
    · obtain ⟨a, ha, hab⟩ := weighted_polynomial_endomorphism.uniform_extension_finset hM.both Finset.univ (fun j b => eta_100 (l j b) = 0)
        fun j _ => (hl j).2.2
      refine ⟨a, ha, fun b hb => ?_⟩
      have h1 : ∀ j, l j b = 1 := fun j =>
        weighted_polynomial_endomorphism.eq_of_ratio_multiplier_eq (hlo_200 j b) one_ne_zero ((hab b hb j (Finset.mem_univ j)).trans multiplier_one.symm)
      exact weighted_polynomial_endomorphism.weighted_sup_single_estimate σ b.1 (fun j => l j b) (fun _ => 1) (fun j => hlo_200 j b) fun j => by simp [h1]
  refine ⟨valuation_test_element, ?_⟩
  have hli : LinearIndependent Ω e₀ := by
    have h : e₀ = fun i => Pi.basisFun Ω J (σ i) := by funext i; simp [e₀]
    rw [h]; exact (Pi.basisFun Ω J).linearIndependent.comp _ σ.injective
  obtain ⟨-, exists_weighted_homogeneous_monic_relation, -⟩ := hD.basis (exists_rational_shift_diagonal l) _ e₀ (by rw [h_loc_16935]; exact valuation_test_element) hli
  rw [h_loc_16935] at exists_weighted_homogeneous_monic_relation
  have hvol : ∀ b : AbsoluteValueExtensionPoint L t, eta_100 (compact_chart_density_gluing Ω (exists_rational_shift_diagonal l b) e₀) = -∑ j, eta_100 (l j b) := by
    intro b
    have h_loc_1051 := weighted_polynomial_endomorphism.weighted_sup_single_estimate σ b.1 (fun j => l j b) (fun j => c j b) (fun j => hlo_200 j b)
      fun j => hcb j b
    have h := (hB.2.norm Ω (J → Ω) (J → Ω) b.1).log_derivative_eq_derivative_mul_inv_prod _ _ _
      (Matrix.diagonal fun i => (c (σ i) b)⁻¹) h_loc_1051
    have he : (fun i => ∑ k, Matrix.diagonal (fun i => (c (σ i) b)⁻¹) i k •
        (fun j => c j b) (σ k) • Pi.single (σ k) (1 : Ω)) = e₀ := by
      funext i
      simp [Matrix.diagonal_apply, smul_smul, inv_mul_cancel₀ (hc0 _ b), e₀]
    rw [he] at h
    have h' : compact_chart_density_gluing Ω (exists_rational_shift_diagonal l b) e₀ = b.1 (Matrix.diagonal fun i => (c (σ i) b)⁻¹).det := h
    rw [h', Matrix.det_diagonal, map_prod, log_prod_1 _ _ fun i _ => by
      rw [map_inv₀, hcb]; exact inv_ne_zero (hlo_200 _ b)]
    simp only [map_inv₀, hcb, val_102, Finset.sum_neg_distrib]
    rw [Equiv.sum_comp σ (fun j => eta_100 (l j b))]
  have h_loc_24996 : (fun b => eta_100 (compact_chart_density_gluing Ω (exists_rational_shift_diagonal l b) e₀)) = (-1 : ℝ) • ∑ j, fun b => eta_100 (l j b) := by
    funext b; simp [hvol b, Finset.sum_apply]
  obtain ⟨hs, hsum⟩ := hM.valuation_extension_condition_77.pol_100 hM.both Finset.univ (fun j b => eta_100 (l j b)) fun j _ => (hl j).2
  rw [exists_weighted_homogeneous_monic_relation, h_loc_24996, hM.valuation_extension_condition_77.smul _ _ hs, hsum]
  ring

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
