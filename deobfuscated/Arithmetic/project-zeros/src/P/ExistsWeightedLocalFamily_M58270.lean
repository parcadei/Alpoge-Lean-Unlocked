module

public import P.AlgebraicIndependentOfAdjoinEqTop_M67777
public import P.TraceSpanOfPairedScalars_M94940
public import P.RenamingSymm_M08489

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.ThetaRelationMatrices

variable {ρ κ ρ' κ' : Type} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {q J : prime_measure_space_type indexed_three_by_three_matrix} {ℓ : ℕ}

private theorem OrderedFamilyIso.valid [DecidableEq ρ] [DecidableEq ρ'] {Q : configuration_space indexed_three_by_three_matrix → Prop}
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hI : OrderedFamilyIso s s') (hs : s.theta_value_entry_nonvanishing Q) : s'.theta_value_entry_nonvanishing Q := by
  obtain ⟨e, g, h⟩ := hI
  refine ⟨fun i => by simpa [h.x] using hs.1 (g.symm i), fun j => ?_⟩
  obtain ⟨i, hi⟩ := hs.2 (e.symm j)
  exact ⟨g i, fun j' => by simpa [h.v] using hi (e.symm j')⟩

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'}

theorem bounded_correspondence_of_normalized_gap_bases (hq : integral_matrix_criterion I E q) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ₁ κ₁), t.theta_value_entry_nonvanishing (Local_1 I E) → q (s.pol_100 t) ≤ q (s'.pol_100 t) + c) :
    Bou_100 (polynomial_list_size q) (exists_multiple_of_eigenvalue_mem hs) (exists_multiple_of_eigenvalue_mem hs') c := fun u => PolynomialListBounds.algebraic_independent_of_adjoin_eq_top u fun ht => by
  rw [normalized_gap_basis_comparison, normalized_gap_basis_comparison, basis_reindex_apply hq, basis_reindex_apply hq]
  exact h _ ht

theorem exists_weighted_local_family (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : ∃ (x : ρ → configuration_space indexed_three_by_three_matrix) (β : ρ → ℝ)
    (hx : ∀ j, Local_1 I E (x j)),
    ∀ q : prime_measure_space_type indexed_three_by_three_matrix, integral_matrix_criterion I E q → Bou_100 (polynomial_list_size q) (exists_multiple_of_eigenvalue_mem (normalized_gap_basis_of_forall hx β)) (exists_multiple_of_eigenvalue_mem hs) 0 := by
  choose g hg using hs.2
  have hA : ThetaRelationEmbedding (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => ((hg i j).trans Matrix.one_apply.symm).symm, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 (g j),
    fun q hq => bounded_correspondence_of_normalized_gap_bases hq _ hs fun t ht => ?_⟩
  rw [add_zero]
  exact ThetaRelationEmbedding.le (e := .sumCongr (.refl _) (.refl _)) hq
    (normalized_gap_basis_sum_1 (normalized_gap_basis_of_forall (fun j => hs.1 (g j)) _) ht) (normalized_gap_basis_sum_1 hs ht) (hA.pol_100 (.exists_root_reflection_matrix t))

theorem integral_criterion_of_unit_scaling (hq : integral_matrix_criterion I E q) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E))
    {p : Matrix ρ' ρ ℤ} {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1)
    (h₂ : p' * p = 1) (wed_100 : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) :
    Bou_100 (polynomial_list_size q) (exists_multiple_of_eigenvalue_mem hs') (exists_multiple_of_eigenvalue_mem hs) 0 := by
  refine bounded_correspondence_of_normalized_gap_bases hq hs' hs fun t ht => ?_
  classical
  rw [add_zero]
  refine hq _ _ (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1)
    (Matrix.fromBlocks m 0 0 1) (normalized_gap_basis_sum_1 hs ht) (normalized_gap_basis_sum_1 hs' ht) ?_ ?_ ?_ ?_
  iterate 3 simp [Matrix.fromBlocks_multiply, h₁, h₂, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, wed_100]
  · rintro (i | i) (i' | i') h
    · exact hm i i' h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · obtain rfl : i = i' := by by_contra eva_108; exact h (Matrix.one_apply_ne eva_108)
      exact ⟨rfl, le_rfl⟩

theorem normalized_gap_basis_integrality (hq : integral_matrix_criterion I E q) (h_loc_16003 : normalized_gap_basis_inequality I E q) (hs : s.theta_value_entry_nonvanishing (Local_1 I E))
    (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) {u : Matrix ρ κ' ℤ} (hu : (s.bal_100 u s').theta_value_entry_nonvanishing (Local_1 I E)) :
    Bou_100 (polynomial_list_size q) (exists_multiple_of_eigenvalue_mem (normalized_gap_basis_sum_1 hs hs')) (exists_multiple_of_eigenvalue_mem hu) 0 := by
  refine bounded_correspondence_of_normalized_gap_bases hq _ hu fun t ht => ?_
  have hA : OrderedFamilyIso ((s.bal_100 u s').pol_100 t) (s.bal_100 (Matrix.fromCols u 0) (s'.pol_100 t)) :=
    ⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩
  have hB := hA.valid (normalized_gap_basis_sum_1 hu ht)
  rw [add_zero, OrderedFamilyIso.eq hq (normalized_gap_basis_sum_1 (normalized_gap_basis_sum_1 hs hs') ht) (normalized_gap_basis_sum_1 hs (normalized_gap_basis_sum_1 hs' ht))
    (filtration_sum_assoc s s' t), OrderedFamilyIso.eq hq (normalized_gap_basis_sum_1 hu ht) hB hA]
  exact h_loc_16003 _ _ _ hs (normalized_gap_basis_sum_1 hs' ht) hB

theorem gap_basis_preserves_form [DecidableEq κ] (hprime : integral_matrix_level_condition_1 I E q ℓ) (hs : s.theta_value_entry_nonvanishing (Local_1 I E))
    (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) {i : κ} (hi : (s.invariant_of_normalized_gap_basis i ℓ 1).theta_value_entry_nonvanishing (Local_1 I E)) :
    q ((s.invariant_of_normalized_gap_basis i ℓ 1).pol_100 s') = q (s.pol_100 s') := by
  classical
  have e : (s.invariant_of_normalized_gap_basis i ℓ 1).pol_100 s' = (s.pol_100 s').invariant_of_normalized_gap_basis (.inl i) ℓ 1 := by
    simp only [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis]
    congr 1 <;> funext j <;> rcases j with j | j <;> try (funext k; rcases k with k | k)
    all_goals simp [Matrix.fromBlocks]
  rw [e]
  exact hprime _ _ (normalized_gap_basis_sum_1 hs hs') (e ▸ normalized_gap_basis_sum_1 hi hs')

end rel

variable {Δ : PolynomialListBounds I E →+ ℝ} (hΔ : ∀ a b c, Bou_100 (polynomial_list_size q) a b c → Δ a ≤ Δ b + c)

theorem polynomial_matrix_weight_condition (Δ : PolynomialListBounds I E →+ ℝ) : normalized_gap_basis_additivity I E (polynomial_matrix_weight Δ) := by
  intro _ _ _ _ _ _ _ _ _ _ s s' hs hs'
  beta_reduce
  rw [gap_bound_eq_of_normalized_basis _ hs, gap_bound_eq_of_normalized_basis _ hs', gap_bound_eq_of_normalized_basis _ (normalized_gap_basis_sum_1 hs hs'),
    ← map_add, normalized_gap_basis_comparison]

include hΔ

theorem polynomial_matrix_weight_eq_add_of_gap_bases (hq : integral_matrix_criterion I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s₁ s₂ : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (h₁ : s₁.theta_value_entry_nonvanishing (Local_1 I E)) (h₂ : s₂.theta_value_entry_nonvanishing (Local_1 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ₁ κ₁),
      t.theta_value_entry_nonvanishing (Local_1 I E) → q (s₁.pol_100 t) = q (s₂.pol_100 t) + c) :
    polynomial_matrix_weight Δ s₁ = polynomial_matrix_weight Δ s₂ + c := by
  rw [gap_bound_eq_of_normalized_basis _ h₁, gap_bound_eq_of_normalized_basis _ h₂]
  refine le_antisymm (hΔ _ _ _ (bounded_correspondence_of_normalized_gap_bases hq h₁ h₂ fun t ht => (h t ht).le)) ?_
  have := hΔ _ _ _ (bounded_correspondence_of_normalized_gap_bases hq h₂ h₁ (c := -c) fun t ht => by linarith [h t ht])
  linarith

theorem matrix_weight_shift_of_normalized_gap_bases (hq : integral_matrix_criterion I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s₁ s₂ : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'}
    (h₁ : s₁.theta_value_entry_nonvanishing (Local_1 I E)) (h₂ : s₂.theta_value_entry_nonvanishing (Local_1 I E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ₁ κ₁), t.theta_value_entry_nonvanishing (Local_1 I E) → q (s₁.pol_100 t) = q (s₂.pol_100 t) + c) :
    polynomial_matrix_weight Δ (s₁.pol_100 s') = polynomial_matrix_weight Δ (s₂.pol_100 s') + c := by
  linarith [polynomial_matrix_weight_condition Δ _ _ h₁ hs', polynomial_matrix_weight_condition Δ _ _ h₂ hs', polynomial_matrix_weight_eq_add_of_gap_bases hΔ hq h₁ h₂ h]

theorem theta_relations_of_integral_matrix (hq : integral_matrix_criterion I E q) (hsub : matrix_integral_condition I E q) [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : polynomial_matrix_weight Δ s ≤ q s := by
  have h := hΔ (exists_multiple_of_eigenvalue_mem hs) 0 (q s) fun u => PolynomialListBounds.algebraic_independent_of_adjoin_eq_top u fun ht => by
    rw [normalized_gap_basis_comparison, PolynomialListBounds.zero_add_polynomial_bounds, basis_reindex_apply hq, basis_reindex_apply hq, add_comm]
    exact hsub _ _ hs ht
  rw [gap_bound_eq_of_normalized_basis _ hs]
  simpa using h

theorem integral_matrix_bounds_reweight (hq : IntegralMatrixBounds I E q J ℓ) (hsub : matrix_integral_condition I E q) : IntegralMatrixBounds I E (polynomial_matrix_weight Δ) J ℓ where
  mono := by
    intro _ _ _ _ _ _ _ _ _ _ s s' p p' m hs hs' h₁ h₂ wed_100 hm
    simpa [gap_bound_eq_of_normalized_basis _ hs, gap_bound_eq_of_normalized_basis _ hs'] using hΔ _ _ _ (integral_criterion_of_unit_scaling hq.mono hs hs' h₁ h₂ wed_100 hm)
  exi_200 := by
    intro _ _ _ _ _ _ _ _ _ _ s u s' hs hs' hu
    simpa [gap_bound_eq_of_normalized_basis _ hu, gap_bound_eq_of_normalized_basis _ (normalized_gap_basis_sum_1 hs hs')] using
      hΔ _ _ _ (normalized_gap_basis_integrality hq.mono hq.exi_200 hs hs' hu)
  prime := by
    intro _ _ _ _ _ _ s i hs hi
    exact (polynomial_matrix_weight_eq_add_of_gap_bases hΔ hq.mono hi hs fun t ht =>
      (gap_basis_preserves_form hq.prime hs ht hi).trans (add_zero _).symm).trans (add_zero _)
  move := by
    intro _ _ _ _ _ _ _ _ _ _ s s' g hs hs' hg
    refine (matrix_weight_shift_of_normalized_gap_bases hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm).trans (add_zero _)
    exact ⟨fun i => locality_of_renaming (hs.1 i) hg, hs.2⟩
  context := by
    intro _ _ _ _ _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h₁ hx' h₂ hI hI₁ hI₂
    refine (matrix_weight_shift_of_normalized_gap_bases hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht h₁ hx' h₂ hI hI₁ hI₂).trans (add_zero _).symm).trans
      (add_zero _)
    exact ⟨fun i => local_add (hs.1 i) hx', hs.2⟩
  raise := by
    intro _ _ _ _ _ _ _ _ _ _ s s' c hs hs'
    refine matrix_weight_shift_of_normalized_gap_bases hΔ hq.mono ?_ hs hs' fun t ht => hq.raise s t c hs ht
    exact hs
  le := by
    intro _ _ _ _ _ s hs
    exact (theta_relations_of_integral_matrix hΔ hq.mono hsub hs).trans (hq.le s hs)

end Ari_102.FiniteConfigurations.ThetaRelationMatrices
