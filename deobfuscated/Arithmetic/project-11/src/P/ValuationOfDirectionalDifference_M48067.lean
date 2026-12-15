module

public import P.ExistsGroupFactorization_M00243

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace Ari_102

variable {N : Type} [SizedAtLeastTwo N] {Q : configuration_space N → Prop} {J f : prime_measure_space_type N} {Δ : ℕ → prime_measure_space_type N} {ρ κ ρ' κ' : Type}

structure WeightedWitness (Q : configuration_space N → Prop) where
  x : configuration_space N
  mem : Q x
  β : ℝ

namespace WeightedWitness
instance : Preorder (WeightedWitness Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def valuation_of_directional_difference (ϑ : ℝ) (l : WeightedWitness Q) : WeightedWitness Q := ⟨l.x, l.mem, l.β + ϑ⟩
def exists_bounded_rational_witness (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) : DerivationEmbeddingInvariance N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def finrank_add_one_of_cyclic_ker (f : prime_measure_space_type N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) : ℝ :=
  f ((exists_bounded_rational_witness v l).exists_group_factorization φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem weighted_witness_expansion [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) :
    finrank_add_one_of_cyclic_ker f φ v l = f ((exists_bounded_rational_witness v l).exists_group_factorization φ) + Fintype.card ρ * φ := by
  unfold finrank_add_one_of_cyclic_ker
  congr!

variable (hz : Q configuration_space.exists_bounded_local_ideal_expansion) (h : EquivariantRadialContraction Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem normalized_gap_basis_of_theta_relations [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) : ((exists_bounded_rational_witness v l).exists_group_factorization φ).theta_value_entry_nonvanishing Q :=
  DerivationEmbeddingInvariance.normalized_gap_basis_of_theta_relations hz (fun i => (l i).mem) φ
include h

theorem sum_const_neg_eq_neg_card_mul [DecidableEq ρ] (φ : ℝ) :
    f (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ : ρ => configuration_space.exists_bounded_local_ideal_expansion) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  simp [h.diag _ _ fun _ => hz]

theorem rank_eq_zero_of_is_empty (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) : finrank_add_one_of_cyclic_ker f φ v l = 0 := by
  classical
  have hd : (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ : ρ => configuration_space.exists_bounded_local_ideal_expansion) fun _ => -φ).theta_value_entry_nonvanishing Q := DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => hz) _
  rw [weighted_witness_expansion, ← h.reindex_coordinate_data (normalized_gap_basis_of_theta_relations hz φ v l) hd (.refl _)
    (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, sum_const_neg_eq_neg_card_mul hz h, neg_add_cancel]

theorem rank_from_cols_identity {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) :
    finrank_add_one_of_cyclic_ker f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => valuation_of_directional_difference (-φ) ⟨configuration_space.exists_bounded_local_ideal_expansion, hz, 0⟩) =
      finrank_add_one_of_cyclic_ker f φ v l + Fintype.card ρ * (φ' - φ) := by
  rw [weighted_witness_expansion, weighted_witness_expansion, le_antisymm
    (h.normalized_gap_basis_reindex_1 (normalized_gap_basis_of_theta_relations hz φ v l) (normalized_gap_basis_of_theta_relations hz φ' _ _) (.refl _) (Sum.elim id .inr) ?_ ?_ ?_)
    (h.normalized_gap_basis_reindex_1 (normalized_gap_basis_of_theta_relations hz φ' _ _) (normalized_gap_basis_of_theta_relations hz φ v l) (.refl _) .inl ?_ ?_ ?_)]
  · ring
  · rintro j ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> simp [DerivationEmbeddingInvariance.exists_group_factorization, exists_bounded_rational_witness, valuation_of_directional_difference, hφ]
  · rintro j (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> simp [DerivationEmbeddingInvariance.exists_group_factorization, exists_bounded_rational_witness, valuation_of_directional_difference]

theorem rank_shift_eq (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) :
    finrank_add_one_of_cyclic_ker f (φ - ϑ) v (fun i => valuation_of_directional_difference ϑ (l i)) = finrank_add_one_of_cyclic_ker f φ v l := by
  classical
  have e : (exists_bounded_rational_witness v fun i => valuation_of_directional_difference ϑ (l i)).exists_group_factorization (φ - ϑ) =
      ((exists_bounded_rational_witness v l).exists_group_factorization φ).reweight_theta_relations fun i => ((exists_bounded_rational_witness v l).exists_group_factorization φ).β i + ϑ := by
    simp only [DerivationEmbeddingInvariance.exists_group_factorization, DerivationEmbeddingInvariance.reweight_theta_relations, exists_bounded_rational_witness, valuation_of_directional_difference]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · simp [neg_add_eq_sub]
  rw [weighted_witness_expansion, weighted_witness_expansion, e, h.raise _ _ (normalized_gap_basis_of_theta_relations hz φ v l)]
  ring

theorem weighted_witness_matrix_comparison [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → WeightedWitness Q) :
    (((exists_bounded_rational_witness v l).exists_group_factorization φ).bal_100 (fromCols w 0) ((exists_bounded_rational_witness v' l').exists_group_factorization φ)).theta_value_entry_nonvanishing Q ∧
    f ((exists_bounded_rational_witness (fromBlocks v w 0 v') (Sum.elim l l')).exists_group_factorization φ) =
      f (((exists_bounded_rational_witness v l).exists_group_factorization φ).bal_100 (fromCols w 0) ((exists_bounded_rational_witness v' l').exists_group_factorization φ)) := by
  have hb : (((exists_bounded_rational_witness v l).exists_group_factorization φ).bal_100 (fromCols w 0) ((exists_bounded_rational_witness v' l').exists_group_factorization φ)).theta_value_entry_nonvanishing Q :=
    (normalized_gap_basis_of_theta_relations hz φ v l).bal_100 (normalized_gap_basis_of_theta_relations hz φ v' l').1 fun j =>
      ⟨.inr j, fun j' => by simp [DerivationEmbeddingInvariance.exists_group_factorization, one_apply], fun _ => rfl⟩
  refine ⟨hb, h.reindex_coordinate_data hb (normalized_gap_basis_of_theta_relations hz φ _ _) (.refl _) (Equiv.sumSumSumComm _ _ _ _) ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | (i | i)) <;> simp [DerivationEmbeddingInvariance.exists_group_factorization, DerivationEmbeddingInvariance.bal_100, exists_bounded_rational_witness, one_apply]
  · rintro ((i | i) | (i | i)) <;> rfl
  · rintro ((i | i) | (i | i)) <;> rfl

theorem rank_block_diagonal_1 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → WeightedWitness Q) :
    finrank_add_one_of_cyclic_ker f φ (fromBlocks v 0 0 v') (Sum.elim l l') = finrank_add_one_of_cyclic_ker f φ v l + finrank_add_one_of_cyclic_ker f φ v' l' := by
  classical
  have e := h.add _ _ (normalized_gap_basis_of_theta_relations hz φ v l) (normalized_gap_basis_of_theta_relations hz φ v' l')
  rw [weighted_witness_expansion, weighted_witness_expansion, weighted_witness_expansion, (weighted_witness_matrix_comparison hz h φ v l 0 v' l').2, fromCols_zero, ← DerivationEmbeddingInvariance.pol_100, e]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

theorem add_rank_le_block_triangular (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → WeightedWitness Q) : finrank_add_one_of_cyclic_ker f φ v l + finrank_add_one_of_cyclic_ker f φ v' l' ≤ finrank_add_one_of_cyclic_ker f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, e⟩ := weighted_witness_matrix_comparison hz h φ v l w v' l'
  have := h.exi_200 _ _ _ (normalized_gap_basis_of_theta_relations hz φ v l) (normalized_gap_basis_of_theta_relations hz φ v' l') hb
  rw [h.add _ _ (normalized_gap_basis_of_theta_relations hz φ v l) (normalized_gap_basis_of_theta_relations hz φ v' l')] at this
  rw [weighted_witness_expansion, weighted_witness_expansion, weighted_witness_expansion, e, Fintype.card_sum, Nat.cast_add]
  linarith

theorem rank_mul_le_of_support (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) (q : Matrix κ κ' ℤ) (l' : κ' → WeightedWitness Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : finrank_add_one_of_cyclic_ker f φ (v * q) l' ≤ finrank_add_one_of_cyclic_ker f φ v l := by
  classical
  rw [weighted_witness_expansion, weighted_witness_expansion, add_le_add_iff_right]
  refine h.mono _ _ 1 1 (fromBlocks q 0 0 1) (normalized_gap_basis_of_theta_relations hz φ v l) (normalized_gap_basis_of_theta_relations hz φ _ l') (by simp) (by simp) ?_ ?_
  · simp [DerivationEmbeddingInvariance.exists_group_factorization, exists_bounded_rational_witness, fromCols_mul_fromBlocks]
  · rintro (i | i) (i' | i') hi
    · exact ⟨(hq i i' hi).1.symm, (hq i i' hi).2⟩
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact ⟨rfl, le_rfl⟩

theorem rank_mul_le_1 (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) :
    finrank_add_one_of_cyclic_ker f φ (p * v) l ≤ finrank_add_one_of_cyclic_ker f φ v l := by
  classical
  have hd : (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ : ρ => configuration_space.exists_bounded_local_ideal_expansion) fun _ => -φ).theta_value_entry_nonvanishing Q := DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => hz) _
  have hd' : (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ : ρ' => configuration_space.exists_bounded_local_ideal_expansion) fun _ => -φ).theta_value_entry_nonvanishing Q := DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => hz) _
  have hb := hd.bal_100 (u := fromCols v 0) (normalized_gap_basis_of_theta_relations hz φ (p * v) l).1 fun j =>
    ⟨.inr j, fun j' => by simp [DerivationEmbeddingInvariance.exists_group_factorization, one_apply], fun _ => rfl⟩
  have h₁ := h.exi_200 _ _ _ hd (normalized_gap_basis_of_theta_relations hz φ (p * v) l) hb
  have h₂ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (-p) (fromCols 0 1)) ((normalized_gap_basis_of_theta_relations hz φ v l).pol_100 hd') hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
    (by
      simp only [DerivationEmbeddingInvariance.bal_100, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.exists_rational_shift_diagonal, DerivationEmbeddingInvariance.exists_group_factorization, exists_bounded_rational_witness, fromBlocks_multiply, mul_fromCols, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      ext (j | j) (i | i | i) <;> simp)
    (by rintro ((i | i) | i) (i' | i' | i') <;>
      simp +contextual [DerivationEmbeddingInvariance.bal_100, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.exists_rational_shift_diagonal, DerivationEmbeddingInvariance.exists_group_factorization, exists_bounded_rational_witness, one_apply])
  rw [h.add _ _ hd (normalized_gap_basis_of_theta_relations hz φ _ l), sum_const_neg_eq_neg_card_mul hz h] at h₁
  rw [h.add _ _ (normalized_gap_basis_of_theta_relations hz φ v l) hd', sum_const_neg_eq_neg_card_mul hz h] at h₂
  rw [weighted_witness_expansion, weighted_witness_expansion]
  linarith

theorem rank_of_smooth_localization (φ : ℝ) (l : WeightedWitness Q) :
    finrank_add_one_of_cyclic_ker f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (DerivationEmbeddingInvariance.exi_114 l.x configuration_space.exists_bounded_local_ideal_expansion (-φ - l.β)) - (-φ - l.β) := by
  rw [weighted_witness_expansion, ← h.reindex_coordinate_data (normalized_gap_basis_of_theta_relations hz φ _ fun _ => l) (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations l.mem hz l.β (-φ)) (.refl _)
    Equiv.boolEquivPUnitSumPUnit, h.translate_difference_eq l.mem hz]
  · simp; ring
  · rintro _ (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
end WeightedWitness

theorem EquivariantRadialContraction.le_uniform_trace_value (h : EquivariantRadialContraction Q f) {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) := by
  have e := h.diag (fun _ : Unit => x') (fun _ => ϑ) fun _ => hx'
  rw [Fintype.sum_unique] at e
  exact e.ge.trans (h.normalized_gap_basis_reindex_1 (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' 0 ϑ) (DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => hx') _) (.refl _)
    (fun _ => true) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

variable [DecidableEq N]
theorem DominatedFunctional.weighted_witness_tendsto_zero (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) (hf : DominatedFunctional Q J f) (l : WeightedWitness Q) :
    Tendsto (fun φ => WeightedWitness.finrank_add_one_of_cyclic_ker f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  refine Tendsto.congr (fun φ => (WeightedWitness.rank_of_smooth_localization hQ.zero hf.exists_bihomogeneous_coordinates φ l).symm) ?_
  refine squeeze_zero (fun φ => sub_nonneg.2 (hf.exists_bihomogeneous_coordinates.le_uniform_trace_value l.mem hQ.zero _))
    (fun φ => (hf.bound_of_finite_agreement hQ h l.mem _).1) ((tendsto_scale_threshold _).comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop

def DominatedFunctional.weighted_witness_shift_action (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) (hf : DominatedFunctional Q J f) : OrderedShiftAction (WeightedWitness Q) where
  o := ⟨configuration_space.exists_bounded_local_ideal_expansion, hQ.zero, 0⟩
  sh := WeightedWitness.valuation_of_directional_difference
  directional_difference_le_succ _ _ _ h := ⟨h.1, add_le_add_left h.2 _⟩
  homogeneous_circuit_transfer _ _ _ := ⟨⟨rfl, (add_assoc _ _ _).le⟩, rfl, (add_assoc _ _ _).ge⟩
  eq_zero_of_disjoint_supports _ := ⟨rfl, (add_zero _).le⟩
  le_directional_difference _ h _ := ⟨rfl, le_add_of_nonneg_right h⟩
  r := WeightedWitness.finrank_add_one_of_cyclic_ker f
  rank_eq_zero_of_is_empty φ := WeightedWitness.rank_eq_zero_of_is_empty hQ.zero hf.exists_bihomogeneous_coordinates φ
  rank_from_cols_identity _ _ hφ := WeightedWitness.rank_from_cols_identity hQ.zero hf.exists_bihomogeneous_coordinates hφ
  rank_shift_eq φ ϑ := WeightedWitness.rank_shift_eq hQ.zero hf.exists_bihomogeneous_coordinates φ ϑ
  rank_block_diagonal_1 φ := WeightedWitness.rank_block_diagonal_1 hQ.zero hf.exists_bihomogeneous_coordinates φ
  rank_mul_le_of_support φ := WeightedWitness.rank_mul_le_of_support hQ.zero hf.exists_bihomogeneous_coordinates φ
  rank_mul_le_1 φ := WeightedWitness.rank_mul_le_1 hQ.zero hf.exists_bihomogeneous_coordinates φ
  add_rank_le_block_triangular φ := WeightedWitness.add_rank_le_block_triangular hQ.zero hf.exists_bihomogeneous_coordinates φ
  weighted_witness_tendsto_zero := hf.weighted_witness_tendsto_zero hQ h

end Ari_102
