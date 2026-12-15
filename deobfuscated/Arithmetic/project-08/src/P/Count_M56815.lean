module

public import P.ImageTopEqPower_M50779
import P.AevalZeroOfUniversalVanishing_M89427

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace DenseRationalPlaceSystem
variable (A : DenseRationalPlaceSystem)

open Classical in
def augmented_row_matrix {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive LogBoundInduction : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : LogBoundInduction ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι) (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      LogBoundInduction ι' (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      LogBoundInduction ι S a c (A.matrix_subspace_measure (augmented_row_matrix e v) S + X)
        (y + a (e none) * (Fin_101.eta_100 S - Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix e v) S)) - Real.log (1 + c (e none)))

def weighted_subspace_sum {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * Fin_101.eta_100 (U j) + Real.binEntropy (Fin_101.eta_100 (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞} {y : ℝ}

private theorem specialization_factorization [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    specialization_growth_condition_1.MatrixSplittingConditions (augmented_row_matrix e v) (specialization_growth_condition_1.integral_transition_matrix_1 e) (specialization_growth_condition_1.transform_exponents e v) (specialization_growth_condition_1.matrix_boundary_coordinates e) where
  exists_etale_factorization_1 := by
    ext j j'
    simp [Matrix.mul_apply, specialization_growth_condition_1.integral_transition_matrix_1, augmented_row_matrix, Matrix.one_apply]
  scalar_mul_matrix_eq_zero := by
    ext j _
    simp [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_option, specialization_growth_condition_1.degree_doubling_matrix, specialization_growth_condition_1.transform_exponents, augmented_row_matrix]
  exists_int_of_linear_tests := by
    ext k k'
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨k', rfl⟩ := e.surjective k'
    cases k <;> cases k' <;>
      simp [Matrix.mul_apply, specialization_growth_condition_1.integral_transition_matrix_1, specialization_growth_condition_1.degree_doubling_matrix, specialization_growth_condition_1.transform_exponents, specialization_growth_condition_1.matrix_boundary_coordinates, augmented_row_matrix, Matrix.one_apply]

private theorem LogBoundInduction.unfold (h : A.LogBoundInduction ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ), specialization_growth_condition_1.SuccessiveJoinChain S a c X y v T lam := by
  induction h with
  | nil ι S a c => exact ⟨0, _, _, _, specialization_growth_condition_1.SuccessiveJoinChain.aeval_zero_of_universal_vanishing S a c⟩
  | step e v S a c X y wed_100 _ ih =>
    classical
    obtain ⟨n, w, T, lam, h⟩ := ih
    exact ⟨n + 1, _, _, _, specialization_growth_condition_1.SuccessiveJoinChain.bound_of_adjoint_spectral_condition e (specialization_factorization e v) wed_100 h⟩

theorem LogBoundInduction.evaluation_sum_bound {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.arithmetic_bounds_of_common_scale) (h : A.LogBoundInduction ι (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.weighted_subspace_sum U a := by
  obtain ⟨n, v, T, lam, h⟩ := h.unfold
  exact h.evaluation_sum_bound hU

omit [Fintype ι] in
private theorem mul_reindexing_matrix {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * reindexing_matrix R e = t.submatrix id e := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i) (fun k _ hk => by simp [reindexing_matrix, hk.symm]) (by simp)]
  simp [reindexing_matrix]

private theorem rank_reindex_1 (e : ι ≃ κ) (S : A.M.Sub ι) : Fin_101.eta_100 (exists_perm_iff_constant_on_classes e S) = Fin_101.eta_100 S := by
  have le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      Fin_101.eta_100 (exists_perm_iff_constant_on_classes e S) ≤ Fin_101.eta_100 S := fun e S => by
    rw [Fin_101.weight_eq_map_add_inf_ker (reindexing_matrix ℚ e) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine le_antisymm (le e S) ?_
  have back : exists_perm_iff_constant_on_classes e.symm (exists_perm_iff_constant_on_classes e S) = S := by
    classical
    have one : reindexing_matrix ℚ e.symm * reindexing_matrix ℚ e = 1 := by
      rw [mul_reindexing_matrix]
      ext i j
      simp [reindexing_matrix, Matrix.one_apply, eq_comm]
    rw [exists_perm_iff_constant_on_classes, exists_perm_iff_constant_on_classes, specialization_growth_condition_1.ring_map_comp_compatible, one, specialization_growth_condition_1.map_one_1]
  simpa only [back] using le e.symm (exists_perm_iff_constant_on_classes e S)

theorem LogBoundInduction.exists_perm_iff_constant_on_classes (h : A.LogBoundInduction ι S a c X y) (e : ι ≃ κ) :
    A.LogBoundInduction κ (exists_perm_iff_constant_on_classes e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  induction h generalizing κ with
  | nil ι S a c =>
    have : IsEmpty κ := e.symm.isEmpty
    exact LogBoundInduction.nil κ _ _ _
  | @step ι ι' _ _ p v S a c X y wed_100 h _ =>
    have h_loc_2541 : prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (p.trans e) v) (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes e S) = prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix p v) S := by
      rw [prime_degree_bounds_map_cast_int_matrix, DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes, specialization_growth_condition_1.ring_map_comp_compatible, mul_reindexing_matrix]
      congr 1
      ext j k
      simp [augmented_row_matrix]
    have h_loc_6126 : A.matrix_subspace_measure (augmented_row_matrix (p.trans e) v) (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes e S) = A.matrix_subspace_measure (augmented_row_matrix p v) S :=
      tsum_congr fun ℓ => congrArg _ (local_matrix_error_reindex ℓ e (Equiv.refl ι') (augmented_row_matrix p v) S)
    have := LogBoundInduction.step (p.trans e) v (DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using wed_100) (by simpa [h_loc_2541] using h)
    simpa [h_loc_2541, h_loc_6126, rank_reindex_1] using this

theorem LogBoundInduction.shift (h : A.LogBoundInduction ι S a c X y) (α : ℝ) :
    A.LogBoundInduction ι S (fun j => a j + α) c X (y + α * Fin_101.eta_100 S) := by
  induction h with
  | nil ι S a c =>
    rw [specialization_growth_condition_1.subspace_eq_of_is_empty S ⊥, Fin_101.bottom_weight_eq_zero, mul_zero, add_zero]
    exact LogBoundInduction.nil ι _ _ _
  | step e v S a c X y wed_100 _ ih =>
    have := LogBoundInduction.step e v S (fun j => a j + α) c X _ (by simpa using wed_100) ih
    convert this using 1
    ring

private theorem log_one_add_le_sq_3 (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  linarith

theorem LogBoundInduction.count_1 (h : A.LogBoundInduction ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.LogBoundInduction ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, LogBoundInduction.nil ι _ _ _⟩
  | step e v S a c X y wed_100 _ ih =>
    obtain ⟨y', hy, h⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, LogBoundInduction.step e v S a (fun j => c j + c' j) X y' wed_100 (by simpa only [add_right_comm] using h)⟩
    have := log_one_add_le_sq_3 (c (e none)) (c' (e none))
    rw [specialization_growth_condition_1.sum_partial_sums_eq_weighted_sum_2 e]
    linarith

end DenseRationalPlaceSystem
end Ari_102
