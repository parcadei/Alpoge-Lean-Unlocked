module
public import P.ShiftedIndexAdd_M69257
public import P.ExistsUniformIntegerObservable_M14601
public import P.EventFunctionalMono_M01722

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {p n H N' : ℕ} {v : ℤ}

theorem integer_representative_nonneg (x : residue_index_type_1 H N') : 0 ≤ integer_representative x := by
  unfold integer_representative residue_index_value residue_index_value_1
  positivity

theorem combined_representative_nonneg (x : residue_index_type_1 H N') : 0 ≤ integer_representative x + H * integer_representative_1 x := by
  have e : integer_representative x + H * integer_representative_1 x = residue_index_value x + H * residue_index_value_2 x := by unfold integer_representative integer_representative_1; ring
  rw [e]
  unfold residue_index_value residue_index_value_2
  positivity

theorem abs_mul_representative_le (hN : 2 ≤ N') {w : ℤ} {K : ℕ} (hw : |w| ≤ K) (x : residue_index_type_1 H N') :
    |w * integer_representative_1 x| ≤ ((K * N' : ℕ) : ℤ) := by
  obtain ⟨a0, a1⟩ := second_digit_bounds (H := H) hN x
  obtain ⟨exi_122, evr_100⟩ := third_digit_bounds (H := H) hN x
  have hY : |integer_representative_1 x| ≤ N' := by
    unfold integer_representative_1
    rw [abs_le]
    constructor <;> omega
  rw [abs_mul]
  push_cast
  exact mul_le_mul hw hY (abs_nonneg _) (by positivity)

theorem integer_observable_tail_le (hH : 2 ≤ H) (hN : 2 ≤ N') (K M : ℕ) :
    thi_100 (fun o => integer_observable H N' o < K ∨ (M : ℤ) ≤ integer_observable H N' o) ≤
      ((K + (H * N' - M) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) := by
  classical
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨X, hX, h_le_5808⟩ := exists_uniform_integer_observable hH hN
  have e : (fun o => integer_observable H N' o < K ∨ (M : ℤ) ≤ integer_observable H N' o) =
      fun o => (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val) (X o) := by
    funext o
    rw [← h_le_5808]
    simp only [exists_uniform_adjoint_residual_bound]
    apply propext
    omega
  rw [e, FiniteMeasureModels.uniform_event_pullback_eq hX (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val)]
  unfold complex_function_condition_2.thi_100
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (by convert card_outer_residues_le (N := H * N') K M)

theorem periodic_event_measure_eq (hH : 2 ≤ H) (hN : 2 ≤ N') (P : ℤ → Prop) :
    thi_100 (fun o => P (integer_observable H N' o + H * integer_coordinate_1 N' o)) = thi_100 (fun o => P (integer_observable H N' o)) := by
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨g, hg, -⟩ := reindex_integer_coordinate_eq_neg hH hN
  obtain ⟨X, hX, h_le_5808⟩ := exists_uniform_integer_observable hH hN
  have hloc : Loc (fun o => P (integer_observable H N' o)) := by
    rw [← h_le_5808]
    exact hX.1.comp (fun x : ZMod (H * N') => P ((x.val : ℕ) : ℤ))
  rw [← frame_matrix_reindex_eq g hloc]
  have e : ∀ o, integer_observable H N' o + H * integer_coordinate_1 N' o = integer_observable H N' (g.1.symm o) := fun o => (congrFun hg o).symm
  simp only [e]
  rfl

theorem prime_window_discrepancy_le [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') {H' : ℕ} (wed_100 : |v| ≤ H')
    (hv' : |v + p - H| ≤ 2 * H') :
    thi_100 (fun o => ¬ residue_index_condition_2 p n H N' v (fin_110 (prime_index_window_2 H N') o)) ≤
      6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
  have hQ : 0 < p ^ (n + 1) := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _
  have h_loc_1709 : H * N' < H * N' / p ^ (n + 1) * p ^ (n + 1) + p ^ (n + 1) := Nat.lt_div_mul_add hQ
  have polynomial_span_condition_holds : |v + p - H| ≤ ((2 * H' : ℕ) : ℤ) := by push_cast; exact hv'
  have evr_100 : thi_100 (fun o => ¬ (0 ≤ shifted_index v (fin_110 (prime_index_window_2 H N') o) ∧
      shifted_index v (fin_110 (prime_index_window_2 H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    refine le_trans (ResidueSums.event_functional_mono ?_)
      (integer_observable_tail_le hH hN (H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))
    intro o ho
    rw [integer_observable_eq_repr hH hN o]
    have hw := abs_le.mp (abs_mul_representative_le hN wed_100 (fin_110 (prime_index_window_2 H N') o))
    have hU := integer_representative_nonneg (fin_110 (prime_index_window_2 H N') o)
    unfold shifted_index at ho
    generalize v * integer_representative_1 (fin_110 (prime_index_window_2 H N') o) = w at ho hw
    generalize integer_representative (fin_110 (prime_index_window_2 H N') o) = U at ho hw hU ⊢
    generalize H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  have blm_100 : thi_100 (fun o => ¬ (0 ≤ shifted_index (v + p) (fin_110 (prime_index_window_2 H N') o) ∧
      shifted_index (v + p) (fin_110 (prime_index_window_2 H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    have hs := periodic_event_measure_eq hH hN (fun u : ℤ => u < ((2 * H' * N' : ℕ) : ℤ) ∨
      ((H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N' : ℕ) : ℤ) ≤ u)
    refine le_trans (ResidueSums.event_functional_mono ?_) (hs.trans_le
      (integer_observable_tail_le hH hN (2 * H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')))
    intro o ho
    rw [integer_observable_eq_repr hH hN o, coordinate_eq_integer_representative (H := H) hN o]
    have e : shifted_index (v + p) (fin_110 (prime_index_window_2 H N') o) = (integer_representative (fin_110 (prime_index_window_2 H N') o) +
        H * integer_representative_1 (fin_110 (prime_index_window_2 H N') o)) + (v + p - H) * integer_representative_1 (fin_110 (prime_index_window_2 H N') o) := by
      unfold shifted_index
      ring
    rw [e] at ho
    have hw := abs_le.mp (abs_mul_representative_le hN polynomial_span_condition_holds (fin_110 (prime_index_window_2 H N') o))
    have hU := combined_representative_nonneg (fin_110 (prime_index_window_2 H N') o)
    generalize (v + p - H) * integer_representative_1 (fin_110 (prime_index_window_2 H N') o) = w at ho hw
    generalize integer_representative (fin_110 (prime_index_window_2 H N') o) + H * integer_representative_1 (fin_110 (prime_index_window_2 H N') o) = U at ho hw hU ⊢
    generalize 2 * H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  refine le_trans (ResidueSums.measure_le_add_of_cover ?_) ((add_le_add evr_100 blm_100).trans ?_)
  · intro o h1 h2 h3
    exact h3 ⟨(not_not.mp h1).1, (not_not.mp h1).2, (not_not.mp h2).1, (not_not.mp h2).2⟩
  have lie_103 : (0 : ℝ) < ((H * N' : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have ha : (H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) ≤
      6 * (H' * N') + 2 * p ^ (n + 1) := by
    rw [show 2 * H' * N' = 2 * (H' * N') by ring]
    generalize H' * N' = K
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at h_loc_1709 ⊢
    generalize H * N' = N at h_loc_1709 ⊢
    generalize p ^ (n + 1) = Q at h_loc_1709 ⊢
    omega
  have h_ne_zero_173 : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have h_loc_20506 : (N' : ℝ) ≠ 0 := by exact_mod_cast (show N' ≠ 0 by omega)
  calc _ = (((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by rw [← add_div, ← Nat.cast_add]
    _ ≤ ((6 * (H' * N') + 2 * p ^ (n + 1) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha) lie_103.le
    _ = 6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
        push_cast
        field_simp

end com_125
