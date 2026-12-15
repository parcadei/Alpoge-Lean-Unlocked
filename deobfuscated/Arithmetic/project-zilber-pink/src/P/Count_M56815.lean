module

public import P.ImageTopEqPower_M50779
import P.AevalZeroOfUniversalVanishing_M89427
import P.MemCoordinateProductIff_M17767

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
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι)
      (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      LogBoundInduction ι' (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      LogBoundInduction ι S a c (A.matrix_subspace_measure (augmented_row_matrix e v) S + X)
        (y + a (e none) * (Fin_101.eta_100 S - Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix e v) S)) - Real.log (1 + c (e none)))

def weighted_subspace_sum {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * Fin_101.eta_100 (U j) + Real.binEntropy (Fin_101.eta_100 (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
  {X : ℝ≥0∞} {y : ℝ}

private theorem specialization_factorization [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    specialization_growth_condition_1.MatrixSplittingConditions (augmented_row_matrix e v) (specialization_growth_condition_1.integral_transition_matrix_1 e) (specialization_growth_condition_1.transform_exponents e v) (specialization_growth_condition_1.matrix_boundary_coordinates e) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i k
  · simp [Matrix.mul_apply, augmented_row_matrix, specialization_growth_condition_1.integral_transition_matrix_1, Matrix.one_apply, ← e.sum_comp,
      Fintype.sum_option]
  · simp [Matrix.mul_apply, augmented_row_matrix, specialization_growth_condition_1.degree_doubling_matrix, specialization_growth_condition_1.transform_exponents, ← e.sum_comp, Fintype.sum_option]
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨k, rfl⟩ := e.surjective k
    cases i <;> cases k <;>
      simp [Matrix.mul_apply, augmented_row_matrix, specialization_growth_condition_1.integral_transition_matrix_1, specialization_growth_condition_1.degree_doubling_matrix, specialization_growth_condition_1.transform_exponents, specialization_growth_condition_1.matrix_boundary_coordinates,
        Matrix.one_apply]

private theorem LogBoundInduction.unfold (h : A.LogBoundInduction ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ),
      specialization_growth_condition_1.SuccessiveJoinChain S a c X y v T lam := by
  classical
  induction h with
  | nil ι S a c => exact ⟨0, 0, fun _ => S, 0, specialization_growth_condition_1.SuccessiveJoinChain.aeval_zero_of_universal_vanishing S a c⟩
  | step e v S a c X y wed_100 _ ih =>
    obtain ⟨n, w, T, lam, hT⟩ := ih
    exact ⟨_, _, _, _, specialization_growth_condition_1.SuccessiveJoinChain.bound_of_adjoint_spectral_condition e (specialization_factorization e v) wed_100 hT⟩

theorem LogBoundInduction.evaluation_sum_bound {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.arithmetic_bounds_of_common_scale)
    (h : A.LogBoundInduction ι (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.weighted_subspace_sum U a := by
  obtain ⟨n, v, T, lam, hT⟩ := h.unfold
  exact hT.evaluation_sum_bound hU

omit [Fintype ι] in
private theorem mul_reindexing_matrix {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * reindexing_matrix R e = t.submatrix id e := by
  classical
  ext i j
  simp [Matrix.mul_apply, reindexing_matrix]

private theorem rank_reindex_1 (e : ι ≃ κ) (S : A.M.Sub ι) : Fin_101.eta_100 (exists_perm_iff_constant_on_classes e S) = Fin_101.eta_100 S := by
  refine le_antisymm (Fin_101.map_size_le _ _) ?_
  simpa only [HasComplexityBound.reindex_symm_of_eq rfl] using Fin_101.map_size_le (reindexing_matrix ℚ e.symm) (exists_perm_iff_constant_on_classes e S)

theorem LogBoundInduction.exists_perm_iff_constant_on_classes (h : A.LogBoundInduction ι S a c X y) (e : ι ≃ κ) :
    A.LogBoundInduction κ (exists_perm_iff_constant_on_classes e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  cases h with
  | nil => haveI := e.symm.isEmpty; exact LogBoundInduction.nil κ _ _ _
  | step p v S a c X y wed_100 hX =>
    have h₁ : prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix (p.trans e) v) (exists_perm_iff_constant_on_classes e S) = prime_degree_bounds_map_cast_int_matrix (augmented_row_matrix p v) S := by
      simp only [prime_degree_bounds_map_cast_int_matrix, exists_perm_iff_constant_on_classes, int_102.Sub.ring_map_comp_compatible]
      congr 1
      rw [mul_reindexing_matrix]
      ext j k
      simp [cast_int_matrix, augmented_row_matrix]
    have h₂ : A.matrix_subspace_measure (augmented_row_matrix (p.trans e) v) (exists_perm_iff_constant_on_classes e S) = A.matrix_subspace_measure (augmented_row_matrix p v) S := by
      simp only [matrix_subspace_measure]
      congr 1
      funext ℓ
      rw [← A.local_matrix_error_reindex ℓ e (Equiv.refl _) (augmented_row_matrix p v) S]
      rfl
    have := LogBoundInduction.step (p.trans e) v (exists_perm_iff_constant_on_classes e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using wed_100) (by rw [h₁]; simpa using hX)
    rw [h₁, h₂, rank_reindex_1] at this
    simpa using this

theorem LogBoundInduction.shift (h : A.LogBoundInduction ι S a c X y) (α : ℝ) :
    A.LogBoundInduction ι S (fun j => a j + α) c X (y + α * Fin_101.eta_100 S) := by
  induction h with
  | nil ι S a c =>
    rw [HasComplexityBound.sub_eq_of_is_empty S ⊥, Fin_101.bottom_weight_eq_zero, mul_zero, add_zero]
    exact LogBoundInduction.nil ι _ _ _
  | step e v S a c X y wed_100 _ ih =>
    convert LogBoundInduction.step e v S (fun j => a j + α) c X _ (fun j hj => by linarith [wed_100 j hj]) ih
      using 1
    ring

private theorem log_one_add_le_sq_3 (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (by push_cast; nlinarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)])

theorem LogBoundInduction.count_1 (h : A.LogBoundInduction ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.LogBoundInduction ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, LogBoundInduction.nil ι _ _ _⟩
  | step e v S a c X y wed_100 _ ih =>
    obtain ⟨y', hy', hC⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, LogBoundInduction.step e v S a (fun j => c j + c' j) X y' wed_100 ?_⟩
    · have := log_one_add_le_sq_3 (c (e none)) (c' (e none))
      rw [specialization_growth_condition_1.sum_partial_sums_eq_weighted_sum_2 e]
      linarith
    · convert hC using 2
      dsimp only
      ring

end DenseRationalPlaceSystem
end Ari_102
