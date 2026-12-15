module

public import P.FieldRangeLeOfRatiosGenerate_M65961
public import P.ExistsBoundAfterMatrixMap_M00506

@[expose] public section

open Finset

namespace Ari_102.finite_index_family_2.FiniteEnumeration_6

theorem sum_block_differences {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) = ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have height_ratio_le : ∀ k : Fin h, (finProdFinEquiv (a, k)).divNat = a := fun k =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, k))
  have := sum_range_sub' (fun k => φ a (k + h * a)) h
  rw [sum_range, zero_add] at this
  simp only [height_ratio_le, finProdFinEquiv_apply_val, add_right_comm _ (h * a) 1, this]
  congr 2 <;> ring

variable {P : Type} (F : MonotoneTensorFunctional P) {g m h : ℕ} {κ : ℝ} (ι : FiniteSetWithZeroAndFinset m → P) (Φ : double_block_equiv → P)

def bounded_embedding_set : Prop :=
  ∀ a a' : double_block_equiv, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def SquareCornerBounds (κ : ℝ) : Prop := ∀ a : double_block_equiv, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (ball_block_equiv p)| ≤ κ

noncomputable def etale_solution_of_coarsening (s : EquivariantResidueModel (2 * m * h)) (l : MarkedLabel) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (residue_block_equiv_1 s)) (ι (target (one_le_valuation_of_integral_ratios s) l)) - F.d (Φ (block_equiv_of_measure (marked_residue_condition s l))) (ι (target (one_le_valuation_of_integral_ratios s) l)))

variable {F Φ}

theorem bounded_embedding_set.residue_block_dist_le (hΦ : bounded_embedding_set F Φ) (s : EquivariantResidueModel g) (l : MarkedLabel) :
    F.d (Φ (residue_block_equiv_1 s)) (Φ (block_equiv_of_measure (marked_residue_condition s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (abs_residue_block_le_two s) (abs_frame_block_le_two _)).trans_eq ?_
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  rw [residue_block_equiv_eq_mid s i, residue_block_face_eq, abs_coordinate_sub_eq]
  cases b
  · simp only [Bool.false_eq_true, ite_false, mid_sub_left, abs_of_nonneg hg]
  · simp only [ite_true, mid_sub_right, abs_neg, abs_of_nonneg hg]

theorem bounded_embedding_set.midpoint_representative_identity (hΦ : bounded_embedding_set F Φ) (s : EquivariantResidueModel (2 * m * h)) (i : Fin 2) (b : Bool) :
    etale_solution_of_coarsening F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (field_range_le_of_ratios_generate i (exists_mul_representative (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev)))) (ι (target (one_le_valuation_of_integral_ratios s) (i, b))) -
        F.d (Φ (field_range_le_of_ratios_generate i (exists_mul_representative (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev)))) (ι (target (one_le_valuation_of_integral_ratios s) (i, b)))) := by
  have h₁ := F.dist_triangle_1 (Φ (block_equiv_of_measure (marked_residue_condition s (i, !b)))) (Φ (residue_block_equiv_1 s)) (ι (target (one_le_valuation_of_integral_ratios s) (i, b)))
  have h₂ := hΦ.residue_block_dist_le s (i, !b)
  have h₃ : (2 : ℝ) / (2 * m * h : ℕ) = 1 / (2 * m * h : ℕ) + 1 / (2 * m * h : ℕ) := by ring
  rw [F.dist_comm_1] at h₂
  rw [etale_solution_of_coarsening]
  rw [residue_block_face_eq] at h₁ h₂ ⊢
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at h₁ h₂ ⊢ <;> linarith

variable {ι}

theorem bounded_embedding_set.local_block_contribution_le (hΦ : bounded_embedding_set F Φ) (hι : SquareCornerBounds F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2) (b : Bool)
    (r : Fin (2 * m * h)) : ∑ x, etale_solution_of_coarsening F ι Φ (differential_height_of_lattice_pairs i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set φ : Fin (2 * m) → ℕ → ℝ := fun a n =>
    F.d (Φ (field_range_le_of_ratios_generate i (exists_mul_representative (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (differential_height_of_lattice_pairs i a r.divNat) (i, b))) with hφ
  have hcell : ∀ a : Fin (2 * m),
      1 / m - 1 / m ^ 2 - 2 * κ ≤ (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := fun a => by
    have hE := mid_block_equiv_formula hm i b a r
    have h₁ := abs_le.1 (hι _ (abs_pair_coordinate_le_two i (abs_representative_le_two (Nat.mul_le_mul_right h a.2.le)) (abs_mid_le_two r))
      (target (differential_height_of_lattice_pairs i a r.divNat) (i, b)))
    have h₂ := abs_le.1 (hι _ (abs_pair_coordinate_le_two i (abs_representative_le_two (Nat.mul_le_mul_right h (Nat.succ_le_of_lt a.2)))
      (abs_mid_le_two r)) (target (differential_height_of_lattice_pairs i a r.divNat) (i, b)))
    simp only [hφ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hE ⊢ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  calc ∑ x, etale_solution_of_coarsening F ι Φ (differential_height_of_lattice_pairs i x r) (i, b)
      ≤ ∑ x : Fin (2 * m * h), (2 / (2 * m * h : ℕ) - (if b then 1 else -1 : ℝ) *
          (φ x.divNat x - φ x.divNat (x + 1))) := sum_le_sum fun x _ => by
        simpa only [pair_apply_self, pair_apply_rev, coarsen_lattice_pair] using hΦ.midpoint_representative_identity ι (differential_height_of_lattice_pairs i x r) i b
    _ = 2 - ∑ a : Fin (2 * m), (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_block_differences, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hg]
    _ ≤ 2 - ∑ _a : Fin (2 * m), (1 / m - 1 / m ^ 2 - 2 * κ) := sub_le_sub_left (sum_le_sum fun a _ => hcell a) _
    _ = 2 * m * (1 / m ^ 2 + 2 * κ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

theorem bounded_embedding_set.coarsening_contribution_le (hΦ : bounded_embedding_set F Φ) (hι : SquareCornerBounds F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : EquivariantResidueModel (2 * m * h), ∑ l, etale_solution_of_coarsening F ι Φ s l ≤ 4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) fun l _ => ?_).trans_eq
    (by simp)
  rw [sum_residue_model_eq_double_sum l.1]
  exact (sum_le_card_nsmul _ _ _ fun r _ => hΦ.local_block_contribution_le hι hm l.1 l.2 r).trans_eq (by simp)

theorem SquareCornerBounds.target_pairing_error_le (hι : SquareCornerBounds F ι Φ κ) (s : EquivariantResidueModel (2 * m * h)) (l : MarkedLabel) :
    |F.d (Φ (residue_block_equiv_1 s)) (ι (target (one_le_valuation_of_integral_ratios s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le ..).trans (add_le_add (hι _ (abs_residue_block_le_two s) _) (target_block_distance_le s l))

theorem SquareCornerBounds.transfer_pairing_error_le (hι : SquareCornerBounds F ι Φ κ) (e : Moc_101 (2 * m * h)) :
    F.d (Φ (block_equiv_of_measure (measure_condition_of_local_transfer e))) (ι (split_weight_coordinates (rescale_ultrascale e))) ≤ κ + 1 / m := by
  have := (abs_le.1 (hι _ (abs_frame_block_le_two (measure_condition_of_local_transfer e)) (split_weight_coordinates (rescale_ultrascale e)))).2
  linarith [transfer_block_distance_le e]

end Ari_102.finite_index_family_2.FiniteEnumeration_6
