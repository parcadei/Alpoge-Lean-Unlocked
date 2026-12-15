import P.RationalAdjointSpanCongr_M24687
noncomputable section
namespace w_arith.EffectiveForm_1
open scoped Classical

namespace FiniteSumEstimates
variable {P : Type} [Pol_100 P] {V : P → Type}

theorem rational_adjoint_span_isup (ha : PolynomialPullbackAxioms) {I : P → Type} {F : ∀ π, supported_on (V π) → I π → ℝ} (hI : subgroup_growth_condition I)
    (hF : Mat_100 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : Mat_100 V fun π τ => ⨆ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := ultrascale_estimate hF
  have hc : FiniteScaleParameters (fun q : (Σ p : (Σ π, I π), I p.1) => V q.1.1)
      fun q τ => if q.1.2 = q.2 then a q.1 τ else b ⟨q.1.1, q.2⟩ τ := by
    refine FiniteScaleParameters.cases ha (fun q => q.1.2 = q.2) ?_ ?_
    · exact (FiniteScaleParameters.pull ha h₁ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // q.1.2 = q.2} => q.1.1)
        (bounded_sum_of_size_le fun _ => le_rfl)).congr fun q τ => if_pos q.2
    · exact (FiniteScaleParameters.pull ha h₂ (ρ := fun q : {q : (Σ p : (Σ π, I π), I p.1) // ¬q.1.2 = q.2} =>
        (⟨q.1.1.1, q.1.2⟩ : Σ π, I π)) (bounded_sum_of_size_le fun _ => le_rfl)).congr fun q τ => if_neg q.2
  have hN := FiniteScaleParameters.witt_filtration_finset_prod ha (P := Σ π, I π) (I := fun p => I p.1)
    (F := fun p τ j => if p.2 = j then a p τ else b ⟨p.1, j⟩ τ) (hI.comp (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support .id')) hc
    fun _ => Finset.univ
  have hN' := FiniteScaleParameters.ana_100 ha (F := fun π τ i => ∏ j ∈ Finset.univ, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) hI hN
  have hD := FiniteScaleParameters.witt_filtration_finset_prod ha (F := fun π τ j => b ⟨π, j⟩ τ) hI h₂ fun _ => Finset.univ
  refine rational_adjoint_span_of_div hN' hD (fun π τ => (Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ).ne') fun π τ => ?_
  have hB : 0 < ∏ j, b ⟨π, j⟩ τ := Finset.prod_pos fun j _ => hb ⟨π, j⟩ τ
  have key : ∀ i, (∏ j, if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) = F π τ i * ∏ j, b ⟨π, j⟩ τ := fun i => by
    have embed_doubled_index : F π τ i = a ⟨π, i⟩ τ / b ⟨π, i⟩ τ := e ⟨π, i⟩ τ
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ)
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => b ⟨π, j⟩ τ) (Finset.mem_univ i), embed_doubled_index, if_pos rfl,
      Finset.prod_congr (f := fun j => if i = j then a ⟨π, i⟩ τ else b ⟨π, j⟩ τ) (g := fun j => b ⟨π, j⟩ τ) rfl
        fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm,
      ← mul_assoc, div_mul_cancel₀ _ (hb ⟨π, i⟩ τ).ne']
  simp only [key]
  rw [← Real.iSup_mul_of_nonneg hB.le, mul_div_cancel_right₀ _ hB.ne']

theorem rational_adjoint_span_iinf (ha : PolynomialPullbackAxioms) {I : P → Type} {F : ∀ π, supported_on (V π) → I π → ℝ} (hI : subgroup_growth_condition I)
    (hF : Mat_100 (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : Mat_100 V fun π τ => ⨅ i, F π τ i := by
  have : ∀ π, Fintype (I π) := fun π => @Fintype.ofFinite _ (hI.1 π)
  have hP := rational_adjoint_span_prod ha hI hF fun _ => Finset.univ
  have hG : Mat_100 (fun p : Σ π, I π => V p.1) fun p τ => ∏ j ∈ Finset.univ.erase p.2, F p.1 τ j :=
    rational_adjoint_span_prod ha (P := Σ π, I π) (I := fun p => I p.1) (F := fun p τ j => F p.1 τ j) (hI.comp (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support .id'))
      (rational_adjoint_span_comp ha hF (ρ := fun q : (Σ p : (Σ π, I π), I p.1) => (⟨q.1.1, q.2⟩ : Σ π, I π))
        (bounded_sum_of_size_le fun _ => le_rfl)) fun p => Finset.univ.erase p.2
  have hS := rational_adjoint_span_isup ha (F := fun π τ i => ∏ j ∈ Finset.univ.erase i, F π τ j) hI hG
  exact rational_adjoint_span_congr (rational_adjoint_span_mul ha hP (rational_adjoint_span_inv ha hS)) fun π τ =>
    inf_distance_eq_restricted_valuation (F π τ) fun i => rational_adjoint_span_nonneg hF ⟨π, i⟩ τ

theorem rational_adjoint_span_of_partition (ha : PolynomialPullbackAxioms) {f : ∀ π, supported_on (V π) → ℝ} (p : P → Prop)
    (h₁ : Mat_100 (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : Mat_100 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : Mat_100 V f := by
  obtain ⟨a₁, b₁, n₁, d₁, hb₁, e₁⟩ := ultrascale_estimate h₁
  obtain ⟨a₂, b₂, n₂, d₂, hb₂, e₂⟩ := ultrascale_estimate h₂
  refine rational_adjoint_span_of_div (a := fun π τ => if h : p π then a₁ ⟨π, h⟩ τ else a₂ ⟨π, h⟩ τ)
    (b := fun π τ => if h : p π then b₁ ⟨π, h⟩ τ else b₂ ⟨π, h⟩ τ)
    (FiniteScaleParameters.cases ha p (n₁.congr fun π τ => dif_pos π.2) (n₂.congr fun π τ => dif_neg π.2))
    (FiniteScaleParameters.cases ha p (d₁.congr fun π τ => dif_pos π.2) (d₂.congr fun π τ => dif_neg π.2)) (fun π τ => ?_)
    fun π τ => ?_
  · by_cases h : p π
    · rw [dif_pos h]
      exact (hb₁ ⟨π, h⟩ τ).ne'
    · rw [dif_neg h]
      exact (hb₂ ⟨π, h⟩ τ).ne'
  · by_cases h : p π
    · rw [dif_pos h, dif_pos h]
      exact e₁ ⟨π, h⟩ τ
    · rw [dif_neg h, dif_neg h]
      exact e₂ ⟨π, h⟩ τ

end FiniteSumEstimates

open FiniteSumEstimates in
theorem absolute_value_finite_family : intermediate_abs_comparison := by
  intro ha
  refine
    { pull := fun h t => rational_adjoint_span_comp ha h t
      atom := fun hf => rational_adjoint_span_of_div (FiniteScaleParameters.hypersurface_bound_of_jacobian ha hf) (FiniteScaleParameters.hypersurface_bound_of_jacobian ha ha.one) (fun π τ => by simp) fun π τ => by simp
      zero := rational_adjoint_span_of_div (FiniteScaleParameters.hypersurface_bound_of_jacobian ha ha.zero) (FiniteScaleParameters.hypersurface_bound_of_jacobian ha ha.one) (fun π τ => by simp) fun π τ => by simp
      one := rational_adjoint_span_of_div (FiniteScaleParameters.hypersurface_bound_of_jacobian ha ha.one) (FiniteScaleParameters.hypersurface_bound_of_jacobian ha ha.one) (fun π τ => by simp) fun π τ => by simp
      mul := fun hf hg => rational_adjoint_span_mul ha hf hg
      inv := fun hf => rational_adjoint_span_inv ha hf
      pow := ?_
      max := fun hf hg => rational_adjoint_span_max ha hf hg
      elim := ?_
      many := ?_ }
  · intro P _ V f n hf hn
    refine rational_adjoint_span_congr (rational_adjoint_span_prod ha (I := fun π => Fin (n π)) (F := fun π τ _ => f π τ) (subgroup_growth_condition.fin hn)
      (rational_adjoint_span_comp ha hf (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support .id')) fun _ => Finset.univ) fun π τ => ?_
    show _ = ∏ _i : Fin (n π), f π τ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro P _ V I J f j hI blo_104
    refine rational_adjoint_span_of_partition ha (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine rational_adjoint_span_congr (hI _ Subtype.val (SublatticeShiftAndTailConditions.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine rational_adjoint_span_congr (blo_104 _ Subtype.val (SublatticeShiftAndTailConditions.val .id') fun π => Classical.choose (weighted_order_ideal_sum _ π.2))
        fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (weighted_order_ideal_sum _ π.2))
  · intro P _ V I f hI hf
    have hF := hf (Σ π, I π) Sigma.fst (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support .id') Sigma.snd
    exact ⟨rational_adjoint_span_isup ha hI hF, rational_adjoint_span_iinf ha hI hF, fun s => rational_adjoint_span_prod ha hI hF s⟩

end w_arith.EffectiveForm_1
