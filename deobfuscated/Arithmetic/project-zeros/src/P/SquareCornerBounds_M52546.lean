module

public import P.FieldRangeLeOfRatiosGenerate_M65961
public import P.ExistsBoundAfterMatrixMap_M00506

@[expose] public section

open Finset

namespace Ari_102.finite_index_family_2.FiniteEnumeration_6

theorem sum_block_differences {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) =
      ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e (b : Fin h) : (finProdFinEquiv (a, b)).divNat = a :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
  simp only [e, finProdFinEquiv_apply_val, add_right_comm _ (h * (a : ℕ)) 1]
  refine (Fin.sum_univ_eq_sum_range (fun b => φ a (b + h * a) - φ a (b + 1 + h * a)) h).trans ?_
  rw [sum_range_sub' (fun i => φ a (i + h * a)), show 0 + h * (a : ℕ) = a * h by ring,
    show h + h * (a : ℕ) = (a + 1) * h by ring]

variable {P : Type} (F : MonotoneTensorFunctional P) {g m h : ℕ} {κ : ℝ} (ι : FiniteSetWithZeroAndFinset m → P) (Φ : double_block_equiv → P)

def bounded_embedding_set : Prop :=
  ∀ a a' : double_block_equiv, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def SquareCornerBounds (κ : ℝ) : Prop :=
  ∀ a : double_block_equiv, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (ball_block_equiv p)| ≤ κ

noncomputable def etale_solution_of_coarsening (s : EquivariantResidueModel (2 * m * h)) (l : MarkedLabel) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (residue_block_equiv_1 s)) (ι (target (one_le_valuation_of_integral_ratios s) l)) -
      F.d (Φ (block_equiv_of_measure (marked_residue_condition s l))) (ι (target (one_le_valuation_of_integral_ratios s) l)))

variable {F Φ}

theorem bounded_embedding_set.residue_block_dist_le (hΦ : bounded_embedding_set F Φ) (s : EquivariantResidueModel g) (l : MarkedLabel) :
    F.d (Φ (residue_block_equiv_1 s)) (Φ (block_equiv_of_measure (marked_residue_condition s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (abs_residue_block_le_two s) (abs_frame_block_le_two _)).trans_eq ?_
  rw [residue_block_equiv_eq_mid s i, residue_block_face_eq, abs_coordinate_sub_eq]
  cases b <;> simp [mid_sub_left, mid_sub_right]

theorem bounded_embedding_set.midpoint_representative_identity (hΦ : bounded_embedding_set F Φ) (s : EquivariantResidueModel (2 * m * h)) (i : Fin 2) (b : Bool) :
    etale_solution_of_coarsening F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (field_range_le_of_ratios_generate i (exists_mul_representative (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev))))
          (ι (target (one_le_valuation_of_integral_ratios s) (i, b))) -
        F.d (Φ (field_range_le_of_ratios_generate i (exists_mul_representative (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev))))
          (ι (target (one_le_valuation_of_integral_ratios s) (i, b)))) := by
  have k (b' : Bool) := (F.dist_triangle_1 _ (Φ (residue_block_equiv_1 s)) (ι (target (one_le_valuation_of_integral_ratios s) (i, b)))).trans
    (add_le_add ((F.dist_comm_1 _ _).trans_le (hΦ.residue_block_dist_le s (i, b'))) le_rfl)
  have com_109 := k false
  have shifted_commutator_sandwich_eq_zero := k true
  unfold etale_solution_of_coarsening
  cases b <;> simp only [residue_block_face_eq, Bool.false_eq_true, ite_false, ite_true,
    div_eq_mul_one_div (2 : ℝ)] at com_109 shifted_commutator_sandwich_eq_zero ⊢ <;>
    linarith

variable {ι}

theorem bounded_embedding_set.local_block_contribution_le (hΦ : bounded_embedding_set F Φ) (hι : SquareCornerBounds F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2)
    (b : Bool) (r : Fin (2 * m * h)) :
    ∑ x, etale_solution_of_coarsening F ι Φ (differential_height_of_lattice_pairs i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hh : h ≠ 0 := by rintro rfl; exact r.elim0
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  set σ : ℝ := if b then 1 else -1
  let φ (a : Fin (2 * m)) (n : ℕ) : ℝ :=
    F.d (Φ (field_range_le_of_ratios_generate i (exists_mul_representative (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (differential_height_of_lattice_pairs i a r.divNat) (i, b)))
  have step (x : Fin (2 * m * h)) : etale_solution_of_coarsening F ι Φ (differential_height_of_lattice_pairs i x r) (i, b) ≤
      2 / (2 * m * h : ℕ) - σ * (φ x.divNat x - φ x.divNat (x + 1)) := by
    simpa only [pair_apply_self, pair_apply_rev, coarsen_lattice_pair] using hΦ.midpoint_representative_identity ι (differential_height_of_lattice_pairs i x r) i b
  have h_loc_9564 (a : Fin (2 * m)) :
      1 / m - 1 / m ^ 2 - 2 * κ ≤ σ * (φ a (a * h) - φ a ((a + 1) * h)) := by
    have hd := mid_block_equiv_formula hm i b a r
    have galois_valuation_estimate {n : ℕ} (hn : n ≤ 2 * m * h) := abs_le.mp <| hι _
      (abs_pair_coordinate_le_two i (abs_representative_le_two hn) (abs_mid_le_two r)) (target (differential_height_of_lattice_pairs i a r.divNat) (i, b))
    have n0 := galois_valuation_estimate (Nat.mul_le_mul_right h a.isLt.le)
    have n1 := galois_valuation_estimate (Nat.mul_le_mul_right h a.isLt)
    simp only [σ, φ] at hd ⊢
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hd ⊢ <;>
      linarith [n0.1, n0.2, n1.1, n1.2]
  refine (sum_le_sum fun x _ => step x).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_block_differences, mul_sum]
  have low := sum_le_sum fun a (_ : a ∈ univ) => h_loc_9564 a
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low ⊢
  have e2 : ((2 * m * h : ℕ) : ℝ) * (2 / (2 * m * h : ℕ)) = 2 := by field_simp
  have spe_100 : ((2 * m : ℕ) : ℝ) * (1 / m - 1 / m ^ 2 - 2 * κ) = 2 - 2 * m * (1 / m ^ 2 + 2 * κ) := by
    push_cast; field_simp; ring
  linarith

theorem bounded_embedding_set.coarsening_contribution_le (hΦ : bounded_embedding_set F Φ) (hι : SquareCornerBounds F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : EquivariantResidueModel (2 * m * h), ∑ l, etale_solution_of_coarsening F ι Φ s l ≤
      4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ)))
    fun l _ => ?_).trans_eq (by norm_num)
  obtain ⟨i, b⟩ := l
  rw [sum_residue_model_eq_double_sum i]
  exact (sum_le_card_nsmul univ _ _ fun r _ => hΦ.local_block_contribution_le hι hm i b r).trans_eq (by simp)

theorem SquareCornerBounds.target_pairing_error_le (hι : SquareCornerBounds F ι Φ κ) (s : EquivariantResidueModel (2 * m * h)) (l : MarkedLabel) :
    |F.d (Φ (residue_block_equiv_1 s)) (ι (target (one_le_valuation_of_integral_ratios s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le _ _ _).trans (add_le_add (hι _ (abs_residue_block_le_two s) _) (target_block_distance_le s l))

theorem SquareCornerBounds.transfer_pairing_error_le (hι : SquareCornerBounds F ι Φ κ) (e : Moc_101 (2 * m * h)) :
    F.d (Φ (block_equiv_of_measure (measure_condition_of_local_transfer e))) (ι (split_weight_coordinates (rescale_ultrascale e))) ≤ κ + 1 / m := by
  have := (abs_sub_le_iff.mp (hι _ (abs_frame_block_le_two (measure_condition_of_local_transfer e)) (split_weight_coordinates (rescale_ultrascale e)))).1
  linarith [transfer_block_distance_le e]

end Ari_102.finite_index_family_2.FiniteEnumeration_6
