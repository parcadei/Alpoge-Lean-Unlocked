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
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

theorem supported_stochastic_upper_left (h : SupportedStochasticMatrix (s.pol_100 s').v sh w) : SupportedStochasticMatrix s.v (fun i => sh (.inl i)) w.toBlocks₁₁ where
  nonneg j i := h.nonneg _ _
  supp j i wed_100 := h.supp (.inl j) (.inl i) wed_100
  row j := by
    have := h.row (.inl j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inl j) (.inr i) rfl, add_zero] at this
  col i := by
    have := h.col (.inl i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inr j) (.inl i) rfl, add_zero] at this

theorem supported_stochastic_lower_right (h : SupportedStochasticMatrix (s.pol_100 s').v sh w) : SupportedStochasticMatrix s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ where
  nonneg j i := h.nonneg _ _
  supp j i wed_100 := h.supp (.inr j) (.inr i) wed_100
  row j := by
    have := h.row (.inr j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inr j) (.inl i) rfl, zero_add] at this
  col i := by
    have := h.col (.inr i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inl j) (.inr i) rfl, zero_add] at this

theorem matrix_pairing_block_sum (h : SupportedStochasticMatrix (s.pol_100 s').v sh w) :
    int_real_matrix_pairing (s.pol_100 s').v w = int_real_matrix_pairing s.v w.toBlocks₁₁ + int_real_matrix_pairing s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ rfl
  simp only [int_real_matrix_pairing, Fintype.sum_sum_type, h₁, h₂, zero_mul, Real.negMulLog_zero, add_zero, sum_const_zero,
    zero_add]
  rfl

variable [DecidableEq ρ] [DecidableEq ρ'] (log_height_add_le_of_finrank_le : normalized_gap_basis_additivity I E J) (hs : s.theta_value_entry_nonvanishing (Local_1 I E))
  (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E))
include log_height_add_le_of_finrank_le hs hs'

theorem sum_condition_inl (h : shifted_theta_relation_condition J (s.pol_100 s') sh) : shifted_theta_relation_condition J s fun i => sh (.inl i) := fun β => by
  have h₁ := h (Sum.elim β s'.β)
  have h₂ : J ((s.pol_100 s').reweight_theta_relations (Sum.elim β s'.β)) = J (s.reweight_theta_relations β) + J s' := log_height_add_le_of_finrank_le (s.reweight_theta_relations β) s' hs hs'
  have h₃ : J (s.pol_100 s') = J s + J s' := log_height_add_le_of_finrank_le s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem sum_condition_inr (h : shifted_theta_relation_condition J (s.pol_100 s') sh) : shifted_theta_relation_condition J s' fun i => sh (.inr i) := fun β => by
  have h₁ := h (Sum.elim s.β β)
  have h₂ : J ((s.pol_100 s').reweight_theta_relations (Sum.elim s.β β)) = J s + J (s'.reweight_theta_relations β) := log_height_add_le_of_finrank_le s (s'.reweight_theta_relations β) hs hs'
  have h₃ : J (s.pol_100 s') = J s + J s' := log_height_add_le_of_finrank_le s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem rooted_direction_relation.pol_100 {r r' : ℝ} (h : rooted_direction_relation J W s r) (h' : rooted_direction_relation J W s' r') : rooted_direction_relation J W (s.pol_100 s') (r + r') := by
  intro sh w h_loc_20222 hw
  have h₁ := h _ _ (sum_condition_inl log_height_add_le_of_finrank_le hs hs' h_loc_20222) (supported_stochastic_upper_left hw)
  have h₂ := h' _ _ (sum_condition_inr log_height_add_le_of_finrank_le hs hs' h_loc_20222) (supported_stochastic_lower_right hw)
  rw [matrix_pairing_block_sum hw, log_height_add_le_of_finrank_le s s' hs hs']
  linarith

end sum

theorem identity_pairing_zero [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : SupportedStochasticMatrix (1 : Matrix ρ ρ ℤ) sh w) : int_real_matrix_pairing (1 : Matrix ρ ρ ℤ) w = 0 := by
  have off : ∀ j i, i ≠ j → w j i = 0 := fun j i eva_108 => h.supp j i (Matrix.one_apply_ne eva_108.symm)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    have := h.row i
    rw [sum_eq_single i (fun i' _ eva_108 => off i i' eva_108) (by simp)] at this
    simp [this]
  · simp [off j i hij]

theorem filtered_lift_of_diagonal [Fintype ρ] [DecidableEq ρ] (hdiag : tensor_representation_integral_matrix_condition I E J) {x : ρ → configuration_space indexed_three_by_three_matrix}
    (hx : ∀ j, Local_1 I E (x j)) (β : ρ → ℝ) : rooted_direction_relation J W (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β) (W * ∑ j, β j) := fun sh w _ hw => by
  have : int_real_matrix_pairing (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β).v w = 0 := identity_pairing_zero hw
  rw [this, hdiag x β hx, add_zero]

theorem filtered_lift_rank_le {P : Finset ℕ} {Δ : ℕ → prime_measure_space_type indexed_three_by_three_matrix} : prime_matrix_family_condition I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ), s.theta_value_entry_nonvanishing (Local_1 I E) →
      ∀ r, rooted_direction_relation J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, h_loc_20222, hw, hle⟩ := h s hs ε hε
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
    linarith [hr sh w h_loc_20222 hw]
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra eva_108
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w h_loc_20222 hw => by
      have hlt := not_le.1 fun hle => eva_108 ⟨sh, w, h_loc_20222, hw, hle⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hlt
      linarith
    linarith

def weighted_bound_submonoid (log_height_add_le_of_finrank_le : normalized_gap_basis_additivity I E J) (hdiag : tensor_representation_integral_matrix_condition I E J) (W : ℝ) : AddSubmonoid (PolynomialListBounds I E × ℝ) where
  carrier := {x | ∃ a : MatrixIndexTypes I E, x.1 = exists_multiple_of_eigenvalue_mem a.valid ∧ rooted_direction_relation J W a.s x.2}
  zero_mem' := ⟨⟨normalized_gap_basis⟩, rfl, by
    simpa [aeval_zero_of_universal_vanishing] using filtered_lift_of_diagonal (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨normalized_gap_basis_sum_1 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, normalized_gap_basis_comparison], h.pol_100 log_height_add_le_of_finrank_le a.valid b.valid h'⟩

end Ari_102.FiniteConfigurations.ThetaRelationMatrices
