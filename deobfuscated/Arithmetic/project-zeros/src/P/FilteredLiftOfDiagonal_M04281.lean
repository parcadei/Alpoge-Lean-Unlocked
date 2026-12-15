module

public import P.AlgebraicIndependentOfAdjoinEqTop_M67777

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.ThetaRelationMatrices

variable {ρ κ ρ' κ' : Type} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {J : prime_measure_space_type indexed_three_by_three_matrix} {W : ℝ}

def rooted_direction_relation [Fintype ρ] [Fintype κ] (J : prime_measure_space_type indexed_three_by_three_matrix) (W : ℝ) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, shifted_theta_relation_condition J s sh → SupportedStochasticMatrix s.v sh w → r + int_real_matrix_pairing s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'}
  {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

private theorem matrix_pairing_block_sum_1 (h : SupportedStochasticMatrix (s.pol_100 s').v sh w) :
    SupportedStochasticMatrix s.v (fun i => sh (.inl i)) w.toBlocks₁₁ ∧
      SupportedStochasticMatrix s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ ∧
      int_real_matrix_pairing (s.pol_100 s').v w = int_real_matrix_pairing s.v w.toBlocks₁₁ + int_real_matrix_pairing s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun _ _ => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun _ _ => h.supp _ _ rfl
  refine ⟨⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inl j) (.inl i), fun j => ?_, fun i => ?_⟩,
    ⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inr j) (.inr i), fun j => ?_, fun i => ?_⟩, ?_⟩
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₁₁] using h.row (.inl j)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₁₁] using h.col (.inl i)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₂₂] using h.row (.inr j)
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₂₂] using h.col (.inr i)
  · simp [int_real_matrix_pairing, Fintype.sum_sum_type, h₁, h₂, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, Matrix.toBlocks₁₁,
      Matrix.toBlocks₂₂, Real.negMulLog_zero]

variable [DecidableEq ρ] [DecidableEq ρ'] (log_height_add_le_of_finrank_le : normalized_gap_basis_additivity I E J) (hs : s.theta_value_entry_nonvanishing (Local_1 I E))
  (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E))
include log_height_add_le_of_finrank_le hs hs'

theorem sum_condition_inl (h : shifted_theta_relation_condition J (s.pol_100 s') sh) : shifted_theta_relation_condition J s fun i => sh (.inl i) := by
  intro β
  have := h (Sum.elim β s'.β)
  rw [log_height_add_le_of_finrank_le s s' hs hs', show (s.pol_100 s').reweight_theta_relations (Sum.elim β s'.β) = (s.reweight_theta_relations β).pol_100 s' from rfl,
    log_height_add_le_of_finrank_le (s.reweight_theta_relations β) s' hs hs'] at this
  simp [Fintype.sum_sum_type, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100] at this
  beta_reduce
  linarith

theorem sum_condition_inr (h : shifted_theta_relation_condition J (s.pol_100 s') sh) : shifted_theta_relation_condition J s' fun i => sh (.inr i) := by
  intro β
  have := h (Sum.elim s.β β)
  rw [log_height_add_le_of_finrank_le s s' hs hs', show (s.pol_100 s').reweight_theta_relations (Sum.elim s.β β) = s.pol_100 (s'.reweight_theta_relations β) from rfl,
    log_height_add_le_of_finrank_le s (s'.reweight_theta_relations β) hs hs'] at this
  simp [Fintype.sum_sum_type, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100] at this
  beta_reduce
  linarith

theorem rooted_direction_relation.pol_100 {r r' : ℝ} (h : rooted_direction_relation J W s r) (h' : rooted_direction_relation J W s' r') :
    rooted_direction_relation J W (s.pol_100 s') (r + r') := by
  intro sh w h_loc_20222 hw
  obtain ⟨h₁, h₂, hc⟩ := matrix_pairing_block_sum_1 hw
  have := h _ _ (sum_condition_inl log_height_add_le_of_finrank_le hs hs' h_loc_20222) h₁
  have := h' _ _ (sum_condition_inr log_height_add_le_of_finrank_le hs hs' h_loc_20222) h₂
  rw [hc, log_height_add_le_of_finrank_le s s' hs hs', mul_add]
  linarith

end sum

theorem identity_pairing_zero [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : SupportedStochasticMatrix (1 : Matrix ρ ρ ℤ) sh w) : int_real_matrix_pairing (1 : Matrix ρ ρ ℤ) w = 0 := by
  have hoff : ∀ j i, j ≠ i → w j i = 0 := fun j i hji => h.supp j i (Matrix.one_apply_ne hji)
  have hdiag : ∀ j, w j j = 1 := fun j =>
    (sum_eq_single j (fun i _ hi => hoff j i (Ne.symm hi)) (absurd (mem_univ j))).symm.trans
      (h.row j)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [hdiag, Real.negMulLog_one]
  · simp [hoff j i hji, Real.negMulLog_zero]

theorem filtered_lift_of_diagonal [Fintype ρ] [DecidableEq ρ] (hdiag : tensor_representation_integral_matrix_condition I E J) {x : ρ → configuration_space indexed_three_by_three_matrix}
    (hx : ∀ j, Local_1 I E (x j)) (β : ρ → ℝ) : rooted_direction_relation J W (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β) (W * ∑ j, β j) := by
  intro sh w _ hw
  have h0 : int_real_matrix_pairing (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β).v w = 0 := identity_pairing_zero hw
  simp [h0, hdiag x β hx]

theorem filtered_lift_rank_le {P : Finset ℕ} {Δ : ℕ → prime_measure_space_type indexed_three_by_three_matrix} : prime_matrix_family_condition I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ),
      s.theta_value_entry_nonvanishing (Local_1 I E) →
      ∀ r, rooted_direction_relation J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  have key : ∀ {ρ κ : Type} (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ), ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) =
      (∑ ℓ ∈ P, Real.log ℓ) * J s - ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := fun _ => by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, h_loc_20222, hw, hc⟩ := h s hs ε hε
    have := hr sh w h_loc_20222 hw
    rw [key] at hc
    linarith
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra eva_108
    push_neg at eva_108
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w h_loc_20222 hw => by
      have := eva_108 sh w h_loc_20222 hw
      rw [key] at this
      linarith
    linarith

def weighted_bound_submonoid (log_height_add_le_of_finrank_le : normalized_gap_basis_additivity I E J) (hdiag : tensor_representation_integral_matrix_condition I E J) (W : ℝ) :
    AddSubmonoid (PolynomialListBounds I E × ℝ) where
  carrier := {x | ∃ a : MatrixIndexTypes I E, x.1 = exists_multiple_of_eigenvalue_mem a.valid ∧ rooted_direction_relation J W a.s x.2}
  zero_mem' := ⟨⟨normalized_gap_basis⟩, rfl, by
    simpa [aeval_zero_of_universal_vanishing] using filtered_lift_of_diagonal (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨normalized_gap_basis_sum_1 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, normalized_gap_basis_comparison],
      h.pol_100 log_height_add_le_of_finrank_le a.valid b.valid h'⟩

end Ari_102.FiniteConfigurations.ThetaRelationMatrices
