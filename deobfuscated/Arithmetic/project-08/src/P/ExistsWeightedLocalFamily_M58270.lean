module

public import P.AlgebraicIndependentOfAdjoinEqTop_M67777
public import P.TraceSpanOfPairedScalars_M94940
public import P.RenamingSymm_M08489

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.ThetaRelationMatrices

variable {ρ κ ρ' κ' : Type} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {q J : prime_measure_space_type indexed_three_by_three_matrix} {ℓ : ℕ}

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
  {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'}

theorem bounded_correspondence_of_normalized_gap_bases (hq : integral_matrix_criterion I E q) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ₁ κ₁), t.theta_value_entry_nonvanishing (Local_1 I E) →
      q (s.pol_100 t) ≤ q (s'.pol_100 t) + c) : Bou_100 (polynomial_list_size q) (exists_multiple_of_eigenvalue_mem hs) (exists_multiple_of_eigenvalue_mem hs') c := fun u =>
  u.algebraic_independent_of_adjoin_eq_top fun ht => by
    rw [normalized_gap_basis_comparison, normalized_gap_basis_comparison, basis_reindex_apply hq, basis_reindex_apply hq]
    exact h _ ht

theorem exists_weighted_local_family (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : ∃ (x : ρ → configuration_space indexed_three_by_three_matrix) (β : ρ → ℝ) (hx : ∀ j, Local_1 I E (x j)),
    ∀ q : prime_measure_space_type indexed_three_by_three_matrix, integral_matrix_criterion I E q → Bou_100 (polynomial_list_size q) (exists_multiple_of_eigenvalue_mem (normalized_gap_basis_of_forall hx β)) (exists_multiple_of_eigenvalue_mem hs) 0 := by
  choose g hg using hs.2
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 _, fun q hq => bounded_correspondence_of_normalized_gap_bases hq _ _ fun t ht => ?_⟩
  have h : ThetaRelationEmbedding (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hg i j).symm, fun _ => rfl, fun _ => rfl⟩
  rw [add_zero]
  exact ThetaRelationEmbedding.le hq (normalized_gap_basis_sum_1 (normalized_gap_basis_of_forall (fun j => hs.1 _) _) ht) (normalized_gap_basis_sum_1 hs ht)
    (e := (Equiv.refl ρ).sumCongr (.refl _)) (h.pol_100 (ThetaRelationEmbedding.exists_root_reflection_matrix t))

theorem integral_criterion_of_unit_scaling (hq : integral_matrix_criterion I E q) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) {p : Matrix ρ' ρ ℤ}
    {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1) (h₂ : p' * p = 1) (wed_100 : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : Bou_100 (polynomial_list_size q) (exists_multiple_of_eigenvalue_mem hs') (exists_multiple_of_eigenvalue_mem hs) 0 := by
  classical
  refine bounded_correspondence_of_normalized_gap_bases hq _ _ fun t ht => ?_
  rw [add_zero]
  refine hq (s.pol_100 t) (s'.pol_100 t) (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1) (Matrix.fromBlocks m 0 0 1)
    (normalized_gap_basis_sum_1 hs ht) (normalized_gap_basis_sum_1 hs' ht) ?_ ?_ ?_ ?_
  · simp [Matrix.fromBlocks_multiply, h₁]
  · simp [Matrix.fromBlocks_multiply, h₂]
  · simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, Matrix.fromBlocks_multiply, wed_100]
  · rintro (i | i) (i' | i') hi
    · exact hm i i' hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · obtain rfl : i = i' := by
        by_contra eva_108
        exact hi (Matrix.one_apply_ne eva_108)
      exact ⟨rfl, le_rfl⟩

theorem normalized_gap_basis_integrality (hq : integral_matrix_criterion I E q) (h_loc_16003 : normalized_gap_basis_inequality I E q) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E))
    {u : Matrix ρ κ' ℤ} (hu : (s.bal_100 u s').theta_value_entry_nonvanishing (Local_1 I E)) :
    Bou_100 (polynomial_list_size q) (exists_multiple_of_eigenvalue_mem (normalized_gap_basis_sum_1 hs hs')) (exists_multiple_of_eigenvalue_mem hu) 0 := by
  refine bounded_correspondence_of_normalized_gap_bases hq _ _ fun {ρ₁ κ₁} _ _ _ t ht => ?_
  have hiso : ThetaRelationEmbedding ((s.bal_100 u s').pol_100 t) (s.bal_100 (Matrix.fromCols u 0) (s'.pol_100 t)) (Equiv.sumAssoc _ _ _)
      (Equiv.sumAssoc _ _ _) :=
    ⟨by rintro ((j | j) | j) ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl⟩
  have wed_100 : (s.bal_100 (Matrix.fromCols u 0) (s'.pol_100 t)).theta_value_entry_nonvanishing (Local_1 I E) := by
    refine ⟨(normalized_gap_basis_sum_1 hs (normalized_gap_basis_sum_1 hs' ht)).1, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (normalized_gap_basis_sum_1 hu ht).2 ((Equiv.sumAssoc _ _ _).symm j)
    refine ⟨Equiv.sumAssoc _ _ _ i, fun j' => ?_⟩
    obtain ⟨j', rfl⟩ := (Equiv.sumAssoc ρ ρ' ρ₁).surjective j'
    rw [← hiso.v, hi]
    simp only [Equiv.eq_symm_apply]
  rw [add_zero, (filtration_sum_assoc s s' t).eq hq (normalized_gap_basis_sum_1 (normalized_gap_basis_sum_1 hs hs') ht) (normalized_gap_basis_sum_1 hs (normalized_gap_basis_sum_1 hs' ht)),
    OrderedFamilyIso.eq hq (normalized_gap_basis_sum_1 hu ht) wed_100 ⟨_, _, hiso⟩]
  exact h_loc_16003 _ _ _ hs (normalized_gap_basis_sum_1 hs' ht) wed_100

theorem gap_basis_preserves_form [DecidableEq κ] (hprime : integral_matrix_level_condition_1 I E q ℓ) (hs : s.theta_value_entry_nonvanishing (Local_1 I E))
    (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) {i : κ} (hi : (s.invariant_of_normalized_gap_basis i ℓ 1).theta_value_entry_nonvanishing (Local_1 I E)) :
    q ((s.invariant_of_normalized_gap_basis i ℓ 1).pol_100 s') = q (s.pol_100 s') := by
  classical
  have e : (s.invariant_of_normalized_gap_basis i ℓ 1).pol_100 s' = (s.pol_100 s').invariant_of_normalized_gap_basis (.inl i) ℓ 1 := by
    simp only [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, DerivationEmbeddingInvariance.invariant_of_normalized_gap_basis]
    congr 1
    · ext (j | j) (i' | i') <;> simp <;> rfl
    · ext (i' | i') <;> simp
  rw [e]
  exact hprime _ _ (normalized_gap_basis_sum_1 hs hs') (e ▸ normalized_gap_basis_sum_1 hi hs')

end rel

variable {Δ : PolynomialListBounds I E →+ ℝ} (hΔ : ∀ a b c, Bou_100 (polynomial_list_size q) a b c → Δ a ≤ Δ b + c)

theorem polynomial_matrix_weight_condition (Δ : PolynomialListBounds I E →+ ℝ) : normalized_gap_basis_additivity I E (polynomial_matrix_weight Δ) := fun s s' hs hs' => by
  beta_reduce
  rw [gap_bound_eq_of_normalized_basis _ (normalized_gap_basis_sum_1 hs hs'), gap_bound_eq_of_normalized_basis _ hs, gap_bound_eq_of_normalized_basis _ hs', ← normalized_gap_basis_comparison, map_add]

include hΔ

theorem polynomial_matrix_weight_eq_add_of_gap_bases (hq : integral_matrix_criterion I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s₁ s₂ : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
    (h₁ : s₁.theta_value_entry_nonvanishing (Local_1 I E)) (h₂ : s₂.theta_value_entry_nonvanishing (Local_1 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ₁ κ₁), t.theta_value_entry_nonvanishing (Local_1 I E) →
      q (s₁.pol_100 t) = q (s₂.pol_100 t) + c) : polynomial_matrix_weight Δ s₁ = polynomial_matrix_weight Δ s₂ + c := by
  have h₃ := hΔ _ _ _ (bounded_correspondence_of_normalized_gap_bases hq h₁ h₂ fun t ht => (h t ht).le)
  have h₄ := hΔ _ _ (-c) (bounded_correspondence_of_normalized_gap_bases hq h₂ h₁ fun t ht => by linarith [h t ht])
  rw [gap_bound_eq_of_normalized_basis _ h₁, gap_bound_eq_of_normalized_basis _ h₂]
  linarith

theorem matrix_weight_shift_of_normalized_gap_bases (hq : integral_matrix_criterion I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] {s₁ s₂ : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (h₁ : s₁.theta_value_entry_nonvanishing (Local_1 I E)) (h₂ : s₂.theta_value_entry_nonvanishing (Local_1 I E))
    (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ₁ κ₁), t.theta_value_entry_nonvanishing (Local_1 I E) →
      q (s₁.pol_100 t) = q (s₂.pol_100 t) + c) : polynomial_matrix_weight Δ (s₁.pol_100 s') = polynomial_matrix_weight Δ (s₂.pol_100 s') + c := by
  have e₁ : polynomial_matrix_weight Δ (s₁.pol_100 s') = polynomial_matrix_weight Δ s₁ + polynomial_matrix_weight Δ s' := polynomial_matrix_weight_condition Δ _ _ h₁ hs'
  have e₂ : polynomial_matrix_weight Δ (s₂.pol_100 s') = polynomial_matrix_weight Δ s₂ + polynomial_matrix_weight Δ s' := polynomial_matrix_weight_condition Δ _ _ h₂ hs'
  rw [e₁, e₂, polynomial_matrix_weight_eq_add_of_gap_bases hΔ hq h₁ h₂ h, add_right_comm]

theorem theta_relations_of_integral_matrix (hq : integral_matrix_criterion I E q) (hsub : matrix_integral_condition I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : polynomial_matrix_weight Δ s ≤ q s := by
  have h : Bou_100 (polynomial_list_size q) (exists_multiple_of_eigenvalue_mem hs) 0 (q s) := fun u => u.algebraic_independent_of_adjoin_eq_top fun ht => by
    rw [zero_add, normalized_gap_basis_comparison, basis_reindex_apply hq, basis_reindex_apply hq, add_comm]
    exact hsub _ _ hs ht
  rw [gap_bound_eq_of_normalized_basis _ hs]
  simpa using hΔ _ _ _ h

theorem integral_matrix_bounds_reweight (hq : IntegralMatrixBounds I E q J ℓ) (hsub : matrix_integral_condition I E q) : IntegralMatrixBounds I E (polynomial_matrix_weight Δ) J ℓ where
  mono s s' p p' m hs hs' h₁ h₂ wed_100 hm := by
    beta_reduce
    rw [gap_bound_eq_of_normalized_basis _ hs, gap_bound_eq_of_normalized_basis _ hs']
    simpa using hΔ _ _ _ (integral_criterion_of_unit_scaling hq.mono hs hs' h₁ h₂ wed_100 hm)
  exi_200 s u s' hs hs' hu := by
    beta_reduce
    rw [gap_bound_eq_of_normalized_basis _ (normalized_gap_basis_sum_1 hs hs'), gap_bound_eq_of_normalized_basis _ hu]
    simpa using hΔ _ _ _ (normalized_gap_basis_integrality hq.mono hq.exi_200 hs hs' hu)
  prime s i hs hi := by
    simpa using polynomial_matrix_weight_eq_add_of_gap_bases hΔ hq.mono hi hs (c := 0) fun t ht => by rw [gap_basis_preserves_form hq.prime hs ht hi, add_zero]
  move s s' g hs hs' hg := by
    have wed_100 : (s.transform_theta_relations (configuration_space.move g)).theta_value_entry_nonvanishing (Local_1 I E) := ⟨fun i => locality_of_renaming (hs.1 i) hg, hs.2⟩
    simpa using matrix_weight_shift_of_normalized_gap_bases hΔ hq.mono wed_100 hs hs' (c := 0) fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm
  context s s' I₁ I₂ x' hs hs' hon hx hx' hd h₁ h₂ := by
    have wed_100 : (s.transform_theta_relations fun x => x.add x').theta_value_entry_nonvanishing (Local_1 I E) := ⟨fun i => local_add (hs.1 i) hx, hs.2⟩
    simpa using matrix_weight_shift_of_normalized_gap_bases hΔ hq.mono wed_100 hs hs' (c := 0) fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht hon hx hx' hd h₁ h₂).trans (add_zero _).symm
  raise s s' c hs hs' :=
    matrix_weight_shift_of_normalized_gap_bases hΔ hq.mono (s₁ := s.reweight_theta_relations fun i => s.β i + c) hs hs hs' fun t ht => hq.raise s t c hs ht
  le s hs := (theta_relations_of_integral_matrix hΔ hq.mono hsub hs).trans (hq.le s hs)

end Ari_102.FiniteConfigurations.ThetaRelationMatrices
