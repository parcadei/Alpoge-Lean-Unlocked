module
public import P.ExistsMultipleOfEigenvalueMem_M18644

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.NaturalMatrixIndices
open Matrix

variable {R : Type*} [CommRing R] (r : ℕ)

private def power_coefficient_matrix (x : R) (m : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if (i : ℕ) ≤ l then ((Nat.multichoose (min m ((i : ℕ) + 1)) ((l : ℕ) - i) : ℕ) : R) *
    x ^ ((l : ℕ) - i) else 0

private def indexed_square_matrix_1 (x : R) (m j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if j ≤ (i : ℕ) then power_coefficient_matrix r x (m + 1) i l else power_coefficient_matrix r x m i l

private lemma partial_step_zero (x : R) : power_coefficient_matrix r x 0 = 1 := by
  ext i l
  simp only [power_coefficient_matrix, Matrix.one_apply, Nat.zero_min]
  by_cases intermediate_valuation_condition_holds_2 : (i : ℕ) ≤ l
  · rw [if_pos intermediate_valuation_condition_holds_2]
    rcases Nat.eq_or_lt_of_le intermediate_valuation_condition_holds_2 with h | h
    · have : i = l := Fin.ext h
      subst this
      simp
    · obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - i = k + 1 := ⟨(l : ℕ) - i - 1, by omega⟩
      have eva_108 : i ≠ l := fun h' => by subst h'; omega
      rw [hk, Nat.multichoose_zero_succ, if_neg eva_108]
      simp
  · rw [if_neg intermediate_valuation_condition_holds_2]
    have eva_108 : i ≠ l := fun h' => by subst h'; omega
    rw [if_neg eva_108]

private lemma partial_step_full (x : R) : power_coefficient_matrix r x (r + 1) = scalar_step_matrix r x := by
  ext i l
  simp only [power_coefficient_matrix, scalar_step_matrix]
  have hi : min (r + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := Nat.min_eq_right (by have := i.isLt; omega)
  rw [hi]
  by_cases intermediate_valuation_condition_holds_2 : (i : ℕ) ≤ l
  · rw [if_pos intermediate_valuation_condition_holds_2, Nat.multichoose_eq]
    have h1 : (i : ℕ) + 1 + ((l : ℕ) - i) - 1 = l := by omega
    rw [h1, Nat.choose_symm intermediate_valuation_condition_holds_2]
  · rw [if_neg intermediate_valuation_condition_holds_2, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma transvection_product_end (x : R) (m : ℕ) : indexed_square_matrix_1 r x m r = power_coefficient_matrix r x m := by
  ext i l
  simp only [indexed_square_matrix_1]
  split_ifs with h
  · have hi : (i : ℕ) = r := by have := i.isLt; omega
    simp only [power_coefficient_matrix]
    by_cases intermediate_valuation_condition_holds_2 : (i : ℕ) ≤ l
    · have hl : (l : ℕ) - i = 0 := by have := l.isLt; omega
      simp [intermediate_valuation_condition_holds_2, hl]
    · simp [intermediate_valuation_condition_holds_2]
  · rfl

private lemma transvection_product_start (x : R) (m : ℕ) : indexed_square_matrix_1 r x m m = power_coefficient_matrix r x (m + 1) := by
  ext i l
  simp only [indexed_square_matrix_1]
  split_ifs with h
  · rfl
  · simp only [power_coefficient_matrix]
    have h1 : min m ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    have h2 : min (m + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    rw [h1, h2]

private lemma transvection_product_succ (x : R) (m : ℕ) (j : Fin r) (h_le_2117 : m ≤ (j : ℕ)) :
    indexed_square_matrix_1 r x m j = transvection j.castSucc j.succ x * indexed_square_matrix_1 r x m ((j : ℕ) + 1) := by
  ext i l
  by_cases hij : i = j.castSucc
  · subst hij
    rw [Matrix.transvection_mul_apply_same]
    simp only [indexed_square_matrix_1, Fin.val_castSucc, Fin.val_succ, le_refl, ↓reduceIte,
      show ¬ ((j : ℕ) + 1 ≤ j) from by omega, ↓reduceIte]
    simp only [power_coefficient_matrix, Fin.val_castSucc, Fin.val_succ]
    have e1 : min m ((j : ℕ) + 1) = m := by omega
    have e2 : min (m + 1) ((j : ℕ) + 1) = m + 1 := by omega
    have spe_100 : min (m + 1) ((j : ℕ) + 1 + 1) = m + 1 := by omega
    rw [e1, e2, spe_100]
    by_cases hjl : (j : ℕ) ≤ l
    · rcases Nat.eq_or_lt_of_le hjl with h | h
      · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
        simp [← h]
      · have hn : (j : ℕ) + 1 ≤ l := by omega
        obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - j = k + 1 := ⟨(l : ℕ) - j - 1, by omega⟩
        have hk' : (l : ℕ) - ((j : ℕ) + 1) = k := by omega
        rw [if_pos hjl, if_pos hjl, if_pos hn, hk, hk', Nat.multichoose_succ_succ]
        push_cast
        ring
    · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
      simp [hjl, hn]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hij]
    simp only [indexed_square_matrix_1]
    have : ((j : ℕ) ≤ i) ↔ ((j : ℕ) + 1 ≤ i) := by
      constructor
      · intro h
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · exact absurd (Fin.ext (by simp [h'])) hij
        · omega
      · intro h; omega
    by_cases h : (j : ℕ) + 1 ≤ i
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

theorem scalar_step_matrix_induction (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R → Prop) (h1 : Q 1)
    (homogeneous_component_mem_move : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i : Fin r) (x : R),
      Q M → Q (transvection i.castSucc i.succ x * M)) (x : R) : Q (scalar_step_matrix r x) := by
  have h_le_8014 : ∀ m, m ≤ r → Q (power_coefficient_matrix r x m) → Q (power_coefficient_matrix r x (m + 1)) := by
    intro m h_loc_16964 hm
    have key : ∀ d, m + d ≤ r → Q (indexed_square_matrix_1 r x m (r - d)) := by
      intro d
      induction d with
      | zero => intro _; simpa [transvection_product_end] using hm
      | succ d ih =>
        intro hd
        have hlt : r - (d + 1) < r := by omega
        have exists_square_parameter_configuration := transvection_product_succ r x m ⟨r - (d + 1), hlt⟩ (by simp; omega)
        have e : r - (d + 1) + 1 = r - d := by omega
        simp only at exists_square_parameter_configuration
        rw [e] at exists_square_parameter_configuration
        rw [exists_square_parameter_configuration]
        exact homogeneous_component_mem_move _ _ x (ih (by omega))
    have := key (r - m) (by omega)
    rwa [show r - (r - m) = m by omega, transvection_product_start] at this
  have szp_100 : ∀ m, m ≤ r + 1 → Q (power_coefficient_matrix r x m) := by
    intro m
    induction m with
    | zero => intro _; rw [partial_step_zero]; exact h1
    | succ m ih => intro hm; exact h_le_8014 m (by omega) (ih (by omega))
  rw [← partial_step_full]
  exact szp_100 (r + 1) le_rfl

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.NaturalMatrixIndices
