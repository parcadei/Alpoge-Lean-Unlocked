module
public import P.UnitDetResidueTransform_M51909
public import P.InvariantPairEstimate_M07945

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

open Matrix Ari_102.Pri_101

private theorem scalar_step_det_eq_one (r : ℕ) (u : ℤ) : (scalar_step_matrix r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [scalar_step_matrix]
  · intro i l hli
    simp [scalar_step_matrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

private def block_step_matrix (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => scalar_step_matrix r u).submatrix Prod.swap Prod.swap

private theorem shear_matrix_det (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) :
    (block_step_matrix Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => scalar_step_matrix r u)
  rw [block_step_matrix, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [scalar_step_det_eq_one]

private theorem scalar_step_action {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ} (u : ℤ)
    (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((block_step_matrix Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = exists_unique_power_series_lift (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, block_step_matrix, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

private theorem uniformization_mul_vec {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} [NeZero N]
    {E : characteristic_locus → σ → ZMod N} (hE : siegel_uniformization_1 E) (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) :
    siegel_uniformization_1 fun ω => M *ᵥ E ω :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv hE
    { toFun := fun z => M *ᵥ z
      invFun := fun z => M⁻¹ *ᵥ z
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

private theorem scalar_step_cast_det_eq_one (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((block_step_matrix Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (block_step_matrix Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (block_step_matrix Φ r u)
    from rfl, ← RingHom.map_det, shear_matrix_det, map_one]

private theorem indexed_shift_estimate {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
    {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (a : Φ → SignOrderData r) (ha : ∀ φ i, nonnegative_function_family_bound n (a φ i))
    {E : characteristic_locus → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (u : ℤ) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun φ => Cone.homogeneous_mem_span_of_degree_gt S n (a φ) fun ω => exists_unique_power_series_lift (u : ZMod (p ^ n)) fun l => E ω (φ, l)) =
      Cone.homogeneous_mem_span_of_degree_gt S n (fun q => a q.1 q.2) fun ω => (block_step_matrix Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω := by
  have hF : siegel_uniformization_1 fun ω => (block_step_matrix Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω :=
    uniformization_mul_vec hE _ (by rw [scalar_step_cast_det_eq_one]; exact isUnit_one)
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ :=
    S.exists_additive_pairing_cone_2 (E := fun q ω => ((block_step_matrix Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) hF
  have hu : ∀ q : Φ × Fin (r + 1), sum_filtration_increments S n (a q.1 q.2)
      (fun ω => ((block_step_matrix Φ r u).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ E ω) q) ∈ ℒ :=
    fun q => hmem q _ (com_125.Cone.cone_of_nonnegative_family S (ha q.1 q.2))
  rw [Cone.homogeneous_mem_span_of_degree_gt, h_arg_13434.sum_character_prod_type hu]
  refine finset_sum_character_congr_1 fun φ _ => ?_
  rw [Cone.homogeneous_mem_span_of_degree_gt]
  refine finset_sum_character_congr_1 fun i _ => ?_
  simp only [scalar_step_action]

theorem dominated_family_estimate {w : com_125.FlatUltrafilterModel} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (n : ℕ) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {r : ℕ} (a : Φ → SignOrderData r) (ha : ∀ φ i, nonnegative_function_family_bound n (a φ i)) {s : ℕ → ℝ → ℝ≥0} (hs : nonnegative_function_family_bound n s)
    (hle : ∀ φ i m μ, a φ i m μ ≤ s m μ) {E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) (u : ℤ)
    {Γ : Type} {V : characteristic_locus → Γ} (hV : Loc V) :
    matrix_family_bilinear_form (complex_period_condition.marked_fiber_observable (w := w) P n a E (some u)) (witt_lift_matrix_condition (w.core P).W' V) ≤
      matrix_family_bilinear_form (Cone.homogeneous_mem_span_of_degree_gt (w.sys P hP) n (fun _ => s) E) (witt_lift_matrix_condition (w.core P).W' V) := by
  have h_loc_11017 : complex_period_condition.marked_fiber_observable (w := w) P n a E (some u) = Cone.homogeneous_mem_span_of_degree_gt (w.sys P hP) n (fun q => a q.1 q.2)
      fun ω => (block_step_matrix Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) *ᵥ E ω := by
    simp only [complex_period_condition.marked_fiber_observable, hP, ↓reduceDIte]
    exact indexed_shift_estimate (w.sys P hP) a ha hE u
  rw [h_loc_11017]
  have key := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.unit_det_residue_transform (w.sys P hP) (fun q => ha q.1 q.2) hs (fun q => hle q.1 q.2) (block_step_matrix Φ r u)
    (by rw [shear_matrix_det, Int.cast_one]; exact isUnit_one) hE hV
  exact key

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4
