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
  unfold finrank_add_one_of_cyclic_ker; congr!

variable (hz : Q configuration_space.exists_bounded_local_ideal_expansion) (h : EquivariantRadialContraction Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem normalized_gap_basis_of_theta_relations [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) : ((exists_bounded_rational_witness v l).exists_group_factorization φ).theta_value_entry_nonvanishing Q :=
  DerivationEmbeddingInvariance.normalized_gap_basis_of_theta_relations hz (fun i => (l i).mem) φ
include h

theorem sum_const_neg_eq_neg_card_mul [DecidableEq ρ] (φ : ℝ) :
    f (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ : ρ => configuration_space.exists_bounded_local_ideal_expansion) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  rw [h.diag _ _ fun _ => hz]; simp

theorem rank_eq_zero_of_is_empty (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) : finrank_add_one_of_cyclic_ker f φ v l = 0 := by
  classical
  rw [weighted_witness_expansion, ← h.reindex_coordinate_data (normalized_gap_basis_of_theta_relations hz φ v l) (DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => hz) fun _ : ρ => -φ)
    (Equiv.refl ρ) (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl),
    sum_const_neg_eq_neg_card_mul hz h]
  ring

theorem rank_from_cols_identity {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) :
    finrank_add_one_of_cyclic_ker f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => valuation_of_directional_difference (-φ) ⟨configuration_space.exists_bounded_local_ideal_expansion, hz, 0⟩) =
      finrank_add_one_of_cyclic_ker f φ v l + Fintype.card ρ * (φ' - φ) := by
  have hs := normalized_gap_basis_of_theta_relations hz φ v l
  have hs' := normalized_gap_basis_of_theta_relations hz φ' (fromCols v (1 : Matrix ρ ρ ℤ))
    (Sum.elim l fun _ => valuation_of_directional_difference (-φ) ⟨configuration_space.exists_bounded_local_ideal_expansion, hz, 0⟩)
  have h₁ := h.normalized_gap_basis_reindex_1 hs' hs (Equiv.refl ρ) Sum.inl (fun _ i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> simp [DerivationEmbeddingInvariance.exists_group_factorization, exists_bounded_rational_witness, valuation_of_directional_difference])
  have h₂ := h.normalized_gap_basis_reindex_1 hs hs' (Equiv.refl ρ) (Sum.elim id Sum.inr)
    (fun _ i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> simp [DerivationEmbeddingInvariance.exists_group_factorization, exists_bounded_rational_witness, valuation_of_directional_difference, hφ])
  rw [weighted_witness_expansion, weighted_witness_expansion, le_antisymm h₂ h₁]; ring

theorem rank_shift_eq (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) :
    finrank_add_one_of_cyclic_ker f (φ - ϑ) v (fun i => valuation_of_directional_difference ϑ (l i)) = finrank_add_one_of_cyclic_ker f φ v l := by
  classical
  have e : (exists_bounded_rational_witness v fun i => valuation_of_directional_difference ϑ (l i)).exists_group_factorization (φ - ϑ) =
      ((exists_bounded_rational_witness v l).exists_group_factorization φ).reweight_theta_relations fun i => ((exists_bounded_rational_witness v l).exists_group_factorization φ).β i + ϑ := by
    simp only [DerivationEmbeddingInvariance.exists_group_factorization, exists_bounded_rational_witness, valuation_of_directional_difference, DerivationEmbeddingInvariance.reweight_theta_relations, DerivationEmbeddingInvariance.mk.injEq, true_and]
    funext i
    rcases i with i | i <;> simp
    ring
  rw [weighted_witness_expansion, weighted_witness_expansion, e, h.raise _ ϑ (normalized_gap_basis_of_theta_relations hz φ v l)]; ring

theorem weighted_witness_matrix_comparison [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → WeightedWitness Q) :
    (((exists_bounded_rational_witness v l).exists_group_factorization φ).bal_100 (fromCols w 0) ((exists_bounded_rational_witness v' l').exists_group_factorization φ)).theta_value_entry_nonvanishing Q ∧
    f ((exists_bounded_rational_witness (fromBlocks v w 0 v') (Sum.elim l l')).exists_group_factorization φ) =
      f (((exists_bounded_rational_witness v l).exists_group_factorization φ).bal_100 (fromCols w 0) ((exists_bounded_rational_witness v' l').exists_group_factorization φ)) := by
  have hb : (((exists_bounded_rational_witness v l).exists_group_factorization φ).bal_100 (fromCols w 0) ((exists_bounded_rational_witness v' l').exists_group_factorization φ)).theta_value_entry_nonvanishing Q :=
    (normalized_gap_basis_of_theta_relations hz φ v l).bal_100 (normalized_gap_basis_of_theta_relations hz φ v' l').1
      fun j => ⟨Sum.inr j, fun j' => by simp [DerivationEmbeddingInvariance.exists_group_factorization, one_apply], fun k => by simp⟩
  refine ⟨hb, h.reindex_coordinate_data hb (normalized_gap_basis_of_theta_relations hz φ _ _) (Equiv.refl _)
    (Equiv.sumSumSumComm κ κ' ρ ρ') ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | i | i) <;> simp [DerivationEmbeddingInvariance.exists_group_factorization, DerivationEmbeddingInvariance.bal_100, exists_bounded_rational_witness, one_apply]
  · rintro ((i | i) | i | i) <;> rfl
  · rintro ((i | i) | i | i) <;> rfl

theorem rank_block_diagonal_1 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → WeightedWitness Q) :
    finrank_add_one_of_cyclic_ker f φ (fromBlocks v 0 0 v') (Sum.elim l l') = finrank_add_one_of_cyclic_ker f φ v l + finrank_add_one_of_cyclic_ker f φ v' l' := by
  classical
  have ha := h.add _ _ (normalized_gap_basis_of_theta_relations hz φ v l) (normalized_gap_basis_of_theta_relations hz φ v' l')
  rw [DerivationEmbeddingInvariance.pol_100, ← fromCols_zero] at ha
  rw [weighted_witness_expansion, weighted_witness_expansion, weighted_witness_expansion, (weighted_witness_matrix_comparison hz h φ v l 0 v' l').2, ha, Fintype.card_sum]
  push_cast
  ring

theorem add_rank_le_block_triangular (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → WeightedWitness Q) : finrank_add_one_of_cyclic_ker f φ v l + finrank_add_one_of_cyclic_ker f φ v' l' ≤ finrank_add_one_of_cyclic_ker f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, hw⟩ := weighted_witness_matrix_comparison hz h φ v l w v' l'
  have ht := (h.add _ _ (normalized_gap_basis_of_theta_relations hz φ v l) (normalized_gap_basis_of_theta_relations hz φ v' l')).symm.trans_le
    (h.exi_200 _ (fromCols w 0) _ (normalized_gap_basis_of_theta_relations hz φ v l) (normalized_gap_basis_of_theta_relations hz φ v' l') hb)
  rw [weighted_witness_expansion, weighted_witness_expansion, weighted_witness_expansion, hw, Fintype.card_sum]
  push_cast
  linarith

theorem rank_mul_le_of_support (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) (q : Matrix κ κ' ℤ) (l' : κ' → WeightedWitness Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : finrank_add_one_of_cyclic_ker f φ (v * q) l' ≤ finrank_add_one_of_cyclic_ker f φ v l := by
  classical
  have := h.mono ((exists_bounded_rational_witness v l).exists_group_factorization φ) ((exists_bounded_rational_witness (v * q) l').exists_group_factorization φ) 1 1 (fromBlocks q 0 0 1)
    (normalized_gap_basis_of_theta_relations hz φ v l) (normalized_gap_basis_of_theta_relations hz φ _ _) (one_mul 1) (one_mul 1)
    (by simp [DerivationEmbeddingInvariance.exists_group_factorization, exists_bounded_rational_witness, fromCols_mul_fromBlocks]) ?_
  · rw [weighted_witness_expansion, weighted_witness_expansion]; linarith
  rintro (i | i) (i' | i') eva_108
  · obtain ⟨hx, hβ⟩ := hq i i' eva_108; exact ⟨hx.symm, hβ⟩
  · exact (eva_108 rfl).elim
  · exact (eva_108 rfl).elim
  · exact ⟨rfl, le_rfl⟩

theorem rank_mul_le_1 (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → WeightedWitness Q) :
    finrank_add_one_of_cyclic_ker f φ (p * v) l ≤ finrank_add_one_of_cyclic_ker f φ v l := by
  classical
  have hd := DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (Q := Q) (fun _ : ρ' => hz) fun _ => -φ
  have hd₀ := DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (Q := Q) (fun _ : ρ => hz) fun _ => -φ
  have hs := normalized_gap_basis_of_theta_relations hz φ v l
  have hs' := normalized_gap_basis_of_theta_relations hz φ (p * v) l
  have hb : ((DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ : ρ => configuration_space.exists_bounded_local_ideal_expansion) fun _ => -φ).bal_100 (fromCols v 0)
      ((exists_bounded_rational_witness (p * v) l).exists_group_factorization φ)).theta_value_entry_nonvanishing Q :=
    hd₀.bal_100 hs'.1 fun j => ⟨Sum.inr j, fun j' => by simp [DerivationEmbeddingInvariance.exists_group_factorization, one_apply], fun k => by simp⟩
  have h₁ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromRows (fromCols 1 0) 0) (-p) (fromCols 0 1)) (hs.pol_100 hd) hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
  · have h₂ := h.exi_200 _ (fromCols v 0) _ hd₀ hs' hb
    rw [DerivationEmbeddingInvariance.pol_100] at h₁ h₂
    rw [← DerivationEmbeddingInvariance.pol_100, h.add _ _ hs hd, sum_const_neg_eq_neg_card_mul hz h] at h₁
    rw [← DerivationEmbeddingInvariance.pol_100, h.add _ _ hd₀ hs', sum_const_neg_eq_neg_card_mul hz h] at h₂
    rw [weighted_witness_expansion, weighted_witness_expansion]; linarith
  · simp only [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, DerivationEmbeddingInvariance.exists_group_factorization, DerivationEmbeddingInvariance.exists_rational_shift_diagonal, exists_bounded_rational_witness, fromBlocks_multiply]
    ext (j | j) (j' | j' | j') <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
  · rintro ((k | j) | k) (j' | k' | k') eva_108
    all_goals first | exact ⟨rfl, le_rfl⟩ | exact (eva_108 rfl).elim | skip
    rcases eq_or_ne k k' with rfl | hk
    · exact ⟨rfl, le_rfl⟩
    · simp [one_apply_ne hk] at eva_108

theorem rank_of_smooth_localization (φ : ℝ) (l : WeightedWitness Q) :
    finrank_add_one_of_cyclic_ker f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (DerivationEmbeddingInvariance.exi_114 l.x configuration_space.exists_bounded_local_ideal_expansion (-φ - l.β)) - (-φ - l.β) := by
  have e := h.reindex_coordinate_data (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations l.mem hz l.β (-φ))
    (normalized_gap_basis_of_theta_relations hz φ (of fun _ _ : Unit => 1) fun _ => l) (Equiv.refl Unit)
    Equiv.boolEquivPUnitSumPUnit.symm (fun _ i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl) (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
  rw [weighted_witness_expansion, e, h.translate_difference_eq l.mem hz]
  simp
  ring
end WeightedWitness

theorem EquivariantRadialContraction.le_uniform_trace_value (h : EquivariantRadialContraction Q f) {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) := by
  have hp : (DerivationEmbeddingInvariance.exi_114 x x' ϑ).theta_value_entry_nonvanishing Q :=
    ⟨fun b => by cases b <;> simpa [DerivationEmbeddingInvariance.exi_114], fun _ => ⟨true, fun _ => by simp [DerivationEmbeddingInvariance.exi_114]⟩⟩
  have := h.normalized_gap_basis_reindex_1 hp (DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ : Unit => hx') fun _ => ϑ) (Equiv.refl Unit)
    (fun _ => true)
    (fun _ _ => by simp [DerivationEmbeddingInvariance.exi_114, DerivationEmbeddingInvariance.exists_rational_shift_diagonal]) (fun _ => by simp [DerivationEmbeddingInvariance.exi_114, DerivationEmbeddingInvariance.exists_rational_shift_diagonal])
    (fun _ => by simp [DerivationEmbeddingInvariance.exi_114, DerivationEmbeddingInvariance.exists_rational_shift_diagonal])
  simpa [h.diag _ _ fun _ => hx'] using this

variable [DecidableEq N]
theorem DominatedFunctional.weighted_witness_tendsto_zero (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) (hf : DominatedFunctional Q J f) (l : WeightedWitness Q) :
    Tendsto (fun φ => WeightedWitness.finrank_add_one_of_cyclic_ker f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  have hg : Tendsto (fun φ : ℝ => -φ - l.β) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-l.β) tendsto_neg_atBot_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_scale_threshold l.x.norm).comp hg) (fun φ => ?_) (fun φ => ?_) <;>
    simp only [Function.comp_apply]
  · exact (sub_nonneg.2 (hf.exists_bihomogeneous_coordinates.le_uniform_trace_value l.mem hQ.zero _)).trans_eq
      (WeightedWitness.rank_of_smooth_localization hQ.zero hf.exists_bihomogeneous_coordinates φ l).symm
  · exact (WeightedWitness.rank_of_smooth_localization hQ.zero hf.exists_bihomogeneous_coordinates φ l).trans_le (DominatedFunctional.bound_of_finite_agreement hQ h hf l.mem _).1

def DominatedFunctional.weighted_witness_shift_action (hQ : ConfigurationCone Q) (h : IntegralProjectiveFamily Q J Δ) (hf : DominatedFunctional Q J f) : OrderedShiftAction (WeightedWitness Q) where
  o := ⟨configuration_space.exists_bounded_local_ideal_expansion, hQ.zero, 0⟩
  sh := WeightedWitness.valuation_of_directional_difference
  directional_difference_le_succ _ _ _ h := by
    obtain ⟨h₁, h₂⟩ := h
    exact And.intro h₁ (by simp only [WeightedWitness.valuation_of_directional_difference]; linarith)
  homogeneous_circuit_transfer _ _ _ := ⟨And.intro rfl (add_assoc _ _ _).le, And.intro rfl (add_assoc _ _ _).ge⟩
  eq_zero_of_disjoint_supports _ := And.intro rfl (add_zero _).le
  le_directional_difference _ h _ := And.intro rfl (le_add_of_nonneg_right h)
  r := WeightedWitness.finrank_add_one_of_cyclic_ker f
  rank_eq_zero_of_is_empty φ := WeightedWitness.rank_eq_zero_of_is_empty hQ.zero hf.exists_bihomogeneous_coordinates φ
  rank_from_cols_identity _ _ hφ := WeightedWitness.rank_from_cols_identity hQ.zero hf.exists_bihomogeneous_coordinates hφ
  rank_shift_eq φ ϑ := WeightedWitness.rank_shift_eq hQ.zero hf.exists_bihomogeneous_coordinates φ ϑ
  rank_block_diagonal_1 φ := WeightedWitness.rank_block_diagonal_1 hQ.zero hf.exists_bihomogeneous_coordinates φ
  rank_mul_le_of_support φ := WeightedWitness.rank_mul_le_of_support hQ.zero hf.exists_bihomogeneous_coordinates φ
  rank_mul_le_1 φ := WeightedWitness.rank_mul_le_1 hQ.zero hf.exists_bihomogeneous_coordinates φ
  add_rank_le_block_triangular φ := WeightedWitness.add_rank_le_block_triangular hQ.zero hf.exists_bihomogeneous_coordinates φ
  weighted_witness_tendsto_zero := DominatedFunctional.weighted_witness_tendsto_zero hQ h hf

end Ari_102
