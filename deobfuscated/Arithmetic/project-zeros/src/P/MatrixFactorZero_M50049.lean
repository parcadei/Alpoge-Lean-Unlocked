module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.ScalarStepMatrixInduction_M24280
public import P.ValuationComparisonOfLinearForms_M36297

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Matrix

variable {R : Type*} [CommRing R] (r : ℕ)

private theorem sum_choose_mul_choose_pow (s v : R) (a b n : ℕ) (hb : b < n) :
    ∑ k ∈ Finset.range n, ((k.choose a : ℕ) : R) * s ^ (k - a) * (((b.choose k : ℕ) : R) * v ^ (b - k)) =
      ((b.choose a : ℕ) : R) * (s + v) ^ (b - a) := by
  rcases lt_or_ge b a with hab | hab
  · rw [Nat.choose_eq_zero_of_lt hab, Nat.cast_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k a with hk | hk
    · rw [Nat.choose_eq_zero_of_lt hk]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : b < k)]
      simp
  · have h_loc_5629 : ∀ k ∈ Finset.range n,
        ((k.choose a : ℕ) : R) * s ^ (k - a) * (((b.choose k : ℕ) : R) * v ^ (b - k)) =
          if a ≤ k then ((b.choose a : ℕ) : R) *
            ((((b - a).choose (k - a) : ℕ) : R) * s ^ (k - a) * v ^ ((b - a) - (k - a))) else 0 := by
      intro k _
      split_ifs with hk
      · rcases le_or_gt k b with residue_matrix_finset_property | residue_matrix_finset_property
        · have hc := Nat.choose_mul (n := b) hk
          have hc' : ((k.choose a : ℕ) : R) * ((b.choose k : ℕ) : R) =
              ((b.choose a : ℕ) : R) * (((b - a).choose (k - a) : ℕ) : R) := by
            have e := congrArg (Nat.cast : ℕ → R) hc
            push_cast at e
            linear_combination e
          have wed_100 : b - k = (b - a) - (k - a) := by omega
          rw [wed_100]
          linear_combination (s ^ (k - a) * v ^ ((b - a) - (k - a))) * hc'
        · rw [Nat.choose_eq_zero_of_lt residue_matrix_finset_property, Nat.choose_eq_zero_of_lt (by omega : b - a < k - a)]
          simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < a)]
        simp
    rw [Finset.sum_congr rfl h_loc_5629, ← Finset.sum_range_add_sum_Ico _ (by omega : a ≤ n)]
    rw [Finset.sum_eq_zero (fun k hk => if_neg (by simp at hk; omega)), zero_add,
      Finset.sum_Ico_eq_sum_range]
    have h_gt_6 : ∀ m ∈ Finset.range (n - a),
        (if a ≤ a + m then ((b.choose a : ℕ) : R) *
          ((((b - a).choose (a + m - a) : ℕ) : R) * s ^ (a + m - a) * v ^ ((b - a) - (a + m - a))) else 0) =
          ((b.choose a : ℕ) : R) * ((((b - a).choose m : ℕ) : R) * s ^ m * v ^ ((b - a) - m)) := by
      intro m _
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl h_gt_6, ← Finset.mul_sum, add_pow]
    congr 1
    symm
    calc ∑ m ∈ Finset.range (b - a + 1), s ^ m * v ^ (b - a - m) * (((b - a).choose m : ℕ) : R)
        = ∑ m ∈ Finset.range (b - a + 1), (((b - a).choose m : ℕ) : R) * s ^ m * v ^ ((b - a) - m) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          apply Finset.sum_subset
          · intro m hm
            simp only [Finset.mem_range] at hm ⊢
            omega
          · intro m _ hm
            simp only [Finset.mem_range, not_lt] at hm
            rw [Nat.choose_eq_zero_of_lt (by omega)]
            simp

theorem matrix_family_mul (s v : R) : scalar_step_matrix r s * scalar_step_matrix r v = scalar_step_matrix r (s + v) := by
  ext i l
  rw [Matrix.mul_apply]
  simp only [scalar_step_matrix]
  rw [Fin.sum_univ_eq_sum_range (fun k => (((k.choose (i : ℕ)) : ℕ) : R) * s ^ (k - (i : ℕ)) *
    ((((l : ℕ).choose k : ℕ) : R) * v ^ ((l : ℕ) - k))) (r + 1)]
  exact sum_choose_mul_choose_pow s v i l (r + 1) l.isLt

theorem matrix_factor_zero : scalar_step_matrix r (0 : R) = 1 := by
  ext i l
  simp only [scalar_step_matrix, Matrix.one_apply]
  rcases lt_trichotomy (l : ℕ) i with h | h | h
  · rw [Nat.choose_eq_zero_of_lt h, if_neg (by intro e; subst e; omega)]
    simp
  · have e : i = l := Fin.ext h.symm
    subst e
    simp
  · rw [if_neg (by intro e; subst e; omega), zero_pow (Nat.sub_ne_zero_of_lt h)]
    simp

theorem step_matrix_unitriangular (s : R) : (scalar_step_matrix r s).BlockTriangular id ∧ ∀ i, scalar_step_matrix r s i i = 1 := by
  constructor
  · intro i j hij
    simp only [scalar_step_matrix]
    rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]
    simp
  · intro i
    simp [scalar_step_matrix]

theorem det_elementary_matrix_1 (s : R) : (scalar_step_matrix r s).det = 1 := by
  obtain ⟨h1, h2⟩ := step_matrix_unitriangular r s
  rw [Matrix.det_of_upperTriangular h1]
  simp [h2]

theorem scalar_step_induction (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R → Prop) (h1 : Q 1)
    (homogeneous_component_mem_move : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i : Fin r) (x : R),
      Q M → Q (transvection i.castSucc i.succ x * M)) (x : R) : Q (scalar_step_matrix r x) :=
  NaturalMatrixIndices.scalar_step_matrix_induction r Q h1 homogeneous_component_mem_move x

theorem diagonal_mul_step_matrix (s : R) :
    scalar_step_matrix r 1 * diagonal (fun l : Fin (r + 1) => s ^ (l : ℕ)) =
      diagonal (fun i : Fin (r + 1) => s ^ (i : ℕ)) * scalar_step_matrix r s := by
  ext i l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [scalar_step_matrix, one_pow, mul_one]
  rcases le_or_gt (i : ℕ) l with h | h
  · rw [show s ^ (l : ℕ) = s ^ (i : ℕ) * s ^ ((l : ℕ) - i) by rw [← pow_add, Nat.add_sub_cancel' h]]
    ring
  · rw [Nat.choose_eq_zero_of_lt h]
    simp

theorem exists_reversed_triangular_factors (u v : R) (huv : IsUnit (u - v)) :
    ∃ C T₁ T₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R, IsUnit C.det ∧
      scalar_step_matrix r v = T₁ * C ∧ (scalar_step_matrix r u).submatrix Fin.rev id = T₂ * C ∧
      T₁.BlockTriangular OrderDual.toDual ∧ (∀ i, IsUnit (T₁ i i)) ∧
      T₂.BlockTriangular id ∧ ∀ i, IsUnit (T₂ i i) :=
  TaylorMatrix.exists_triangular_factorization r u v huv

theorem exists_upper_triangular_step_factor (v : R) :
    ∃ T₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R, (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = T₂ * scalar_step_matrix r v ∧
      T₂.BlockTriangular id ∧ ∀ i, IsUnit (T₂ i i) := by
  refine ⟨scalar_step_matrix r (-v), ?_, (step_matrix_unitriangular r (-v)).1, fun i => ?_⟩
  · rw [matrix_family_mul, neg_add_cancel, matrix_factor_zero]
  · rw [(step_matrix_unitriangular r (-v)).2 i]
    exact isUnit_one

theorem binomial_translation_tail_sum (s : R) (Z : Fin (r + 1) → R) (i : Fin (r + 1)) :
    exists_unique_power_series_lift s Z i = ∑ l : Fin (r + 1), ((l : ℕ).choose i : R) * s ^ ((l : ℕ) - i) * Z l := by
  simp only [exists_unique_power_series_lift, Matrix.mulVec, dotProduct, scalar_step_matrix]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
