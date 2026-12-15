module

public import P.ResidueBasisLiftsOfInjectiveMatrix_M65889
public import P.MemCoordinateProductIff_M17767

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace DenseRationalPlaceSystem
open HasComplexityBound
variable {A : DenseRationalPlaceSystem} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem LogBoundInduction.exists_integral_reindexing {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y}
    (h : A.LogBoundInduction ι S a 0 X y)
    (e : ι ≃ κ) (hT : DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes e S = T) (hb : ∀ i, b (e i) = a i) : A.LogBoundInduction κ T b 0 X y := by
  obtain rfl : b = fun k => a (e.symm k) := funext fun k => by simpa using hb (e.symm k)
  exact hT ▸ h.exists_perm_iff_constant_on_classes e

theorem direct_sum_reindex_interchange (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.matrix_subspace_measure (left_projection_matrix ι κ) S ≤
      A.matrix_subspace_measure (left_projection_matrix (ι ⊕ μ) (κ ⊕ ν)) (exists_perm_iff_constant_on_classes (Equiv.sumSumSumComm ι κ μ ν) (is_big_o_finset_sum S (is_big_o_finset_sum T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  rw [HasComplexityBound.projection_matrix_reindex_interchange, local_matrix_error_reindex, local_matrix_error_block_add]
  exact le_self_add

theorem LogBoundInduction.log_bound_induction_step {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ}
    {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'}
    (h' : A.LogBoundInduction (κ ⊕ ν) (is_big_o_finset_sum (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.LogBoundInduction (ι ⊕ μ) (is_big_o_finset_sum (height_bound_of_log_estimate S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.matrix_subspace_measure (left_projection_matrix ι κ) S + X ≤ X'' ∧
      A.LogBoundInduction ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (is_big_o_finset_sum S (is_big_o_finset_sum T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← HasComplexityBound.exists_pairing_cone_of_dual_family (V := T)] at h'
  rw [← HasComplexityBound.direct_sum_height_bound (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := LogBoundInduction.exists_log_bound_of_flat h' h
  rw [Sum.elim_zero_zero] at hc
  refine ⟨X'', le_trans (by gcongr; exact direct_sum_reindex_interchange S T T') hX,
    hc.exists_integral_reindexing _ (HasComplexityBound.reindex_symm_of_eq rfl) ?_⟩
  rintro ((_ | _) | _ | _) <;> rfl

variable (A) in
def ResidueBasisLifts (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.LogBoundInduction ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.LogBoundInduction κ T b 0 X' y'

namespace ResidueBasisLifts
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ}
  {d d' : ℝ}

theorem mono (h : A.ResidueBasisLifts S a T b d) (hd : d' ≤ d) : A.ResidueBasisLifts S a T b d' := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  exact ⟨X', y', h1, by linarith, h3⟩

theorem trans (h : A.ResidueBasisLifts S a T b d) (h' : A.ResidueBasisLifts T b V c d') : A.ResidueBasisLifts S a V c (d + d') := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  obtain ⟨X'', y'', h_loc_21736, h2', h_loc_24669⟩ := h' X' y' h3
  exact ⟨X'', y'', h1.trans h_loc_21736, by linarith, h_loc_24669⟩

theorem exists_integral_reindexing (e : ι ≃ κ) (hT : exists_perm_iff_constant_on_classes e S = T) (hb : ∀ i, b (e i) = a i) : A.ResidueBasisLifts S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.exists_integral_reindexing e hT hb⟩

theorem indep_pair_reassoc : A.ResidueBasisLifts (is_big_o_finset_sum (is_big_o_finset_sum S T) V) (Sum.elim (Sum.elim a b) c)
    (is_big_o_finset_sum S (is_big_o_finset_sum T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  exists_integral_reindexing _ HasComplexityBound.finset_sum_assoc (by rintro ((_ | _) | _) <;> rfl)

theorem weighted_sum_assoc : A.ResidueBasisLifts (is_big_o_finset_sum S (is_big_o_finset_sum T V)) (Sum.elim a (Sum.elim b c))
    (is_big_o_finset_sum (is_big_o_finset_sum S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  exists_integral_reindexing _ (HasComplexityBound.reindex_symm_of_eq HasComplexityBound.finset_sum_assoc) (by rintro (_ | _ | _) <;> rfl)

theorem swap : A.ResidueBasisLifts (is_big_o_finset_sum S (is_big_o_finset_sum T V)) (Sum.elim a (Sum.elim b c))
    (is_big_o_finset_sum T (is_big_o_finset_sum S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  exists_integral_reindexing _ HasComplexityBound.direct_sum_left_comm (by rintro (_ | _ | _) <;> rfl)

theorem left (e : ι ≃ κ) (hT : exists_perm_iff_constant_on_classes e S = T) (hb : ∀ i, b (e i) = a i) :
    A.ResidueBasisLifts (is_big_o_finset_sum S V) (Sum.elim a c) (is_big_o_finset_sum T V) (Sum.elim b c) 0 :=
  exists_integral_reindexing (e.sumCongr (Equiv.refl μ)) (by rw [HasComplexityBound.reindex_direct_sum, hT, HasComplexityBound.reindex_refl_1])
    (by rintro (i | _); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : exists_perm_iff_constant_on_classes e S = T) (hb : ∀ i, b (e i) = a i) :
    A.ResidueBasisLifts (is_big_o_finset_sum V S) (Sum.elim c a) (is_big_o_finset_sum V T) (Sum.elim c b) 0 :=
  exists_integral_reindexing ((Equiv.refl μ).sumCongr e) (by rw [HasComplexityBound.reindex_direct_sum, hT, HasComplexityBound.reindex_refl_1])
    (by rintro (_ | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.ResidueBasisLifts S a S a' (α * Fin_101.eta_100 S) := by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact fun X y hc => ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem residue_basis_lifts_of_injective_matrix {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.ResidueBasisLifts (is_big_o_finset_sum (prime_degree_bounds_map_cast_int_matrix g S) V) (Sum.elim b c) (is_big_o_finset_sum (is_big_o_finset_sum S ⊥) V) (Sum.elim (Sum.elim a b) c)
      (-integer_matrix_height g) := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := LogBoundInduction.residue_basis_lifts_of_injective_matrix hg hab hc
  exact ⟨X', y', le_self_add.trans h1, by linarith, h3⟩

private theorem exists_log_bound_induction_zero {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)) :
    ∃ X, A.LogBoundInduction (ι ⊕ κ) S (Sum.elim 0 0) 0 X 0 := by
  obtain ⟨X, h⟩ := LogBoundInduction.constant_weight_log_bound S 0
  rw [zero_mul] at h
  exact ⟨X, by rw [Sum.elim_zero_zero]; exact h⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) :
    A.ResidueBasisLifts (is_big_o_finset_sum (flat Q) V) (Sum.elim 0 c) (is_big_o_finset_sum Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨first_variable_not_mem_ideal, h0⟩ := exists_log_bound_induction_zero (is_big_o_finset_sum (height_bound_of_log_estimate Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := hc.log_bound_induction_step h0
  refine ⟨X'', _, le_self_add.trans (le_self_add.trans hX), by simp, hn.exists_integral_reindexing
    ((Equiv.refl _).sumCongr ((Equiv.sumComm Empty μ).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [HasComplexityBound.reindex_direct_sum, HasComplexityBound.reindex_refl_1, HasComplexityBound.reindex_submodule_comp, HasComplexityBound.direct_sum_reindex_swap, HasComplexityBound.reindex_sum_empty]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

theorem height_bound_of_log_estimate (Q : A.M.Sub (ι ⊕ κ)) :
    A.ResidueBasisLifts (is_big_o_finset_sum (height_bound_of_log_estimate Q) V) (Sum.elim 0 c) (is_big_o_finset_sum Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨first_variable_not_mem_ideal, h0⟩ := exists_log_bound_induction_zero (is_big_o_finset_sum (DenseRationalPlaceSystem.flat Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := h0.log_bound_induction_step hc
  refine ⟨X'', _, le_add_self.trans hX, le_rfl, hn.exists_integral_reindexing
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [HasComplexityBound.reindex_direct_sum, HasComplexityBound.reindex_refl_1, HasComplexityBound.reindex_sum_empty]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

end ResidueBasisLifts

theorem weighted_subspace_sum_sum (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.weighted_subspace_sum (Sum.elim U U') (Sum.elim a a') = A.weighted_subspace_sum U a + A.weighted_subspace_sum U' a' := by
  simp [weighted_subspace_sum, Fintype.sum_sum_type]

theorem weighted_subspace_sum_reindex (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.weighted_subspace_sum (U ∘ e) (a ∘ e) = A.weighted_subspace_sum U a :=
  e.sum_comp fun i => a i * Fin_101.eta_100 (U i) + Real.binEntropy (Fin_101.eta_100 (U i))

theorem weighted_subspace_sum_bot (a : ι → ℝ) : A.weighted_subspace_sum (fun _ => ⊥) a = 0 := by
  simp [weighted_subspace_sum, Fin_101.bottom_weight_eq_zero]

theorem weighted_subspace_sum_empty [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.weighted_subspace_sum U a = 0 := by
  simp [weighted_subspace_sum]

end DenseRationalPlaceSystem
end Ari_102
