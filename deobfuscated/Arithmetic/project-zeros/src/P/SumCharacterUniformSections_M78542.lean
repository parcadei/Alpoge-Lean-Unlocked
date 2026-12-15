module
public import P.PairedUniformization_M01731
public import P.InvariantPairEstimate_M07945

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures.PrimeMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

open Matrix

section Frame

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem det_scalar_step (r : ℕ) (u : ℤ) : (scalar_step_matrix r u).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [scalar_step_matrix]
  · intro i l hli
    simp [scalar_step_matrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

def integer_level_matrix (Φ : Type) [DecidableEq Φ] (r : ℕ) (u : ℤ) : Matrix (Φ × Fin (r + 1)) (Φ × Fin (r + 1)) ℤ :=
  (Matrix.blockDiagonal fun _ : Φ => scalar_step_matrix r u).submatrix Prod.swap Prod.swap

theorem det_block_step (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) : (integer_level_matrix Φ r u).det = 1 := by
  have h := Matrix.det_submatrix_equiv_self (Equiv.prodComm Φ (Fin (r + 1)))
    (Matrix.blockDiagonal fun _ : Φ => scalar_step_matrix r u)
  rw [integer_level_matrix, show (Prod.swap : Φ × Fin (r + 1) → Fin (r + 1) × Φ) = Equiv.prodComm Φ (Fin (r + 1)) from rfl, h,
    Matrix.det_blockDiagonal]
  simp [det_scalar_step]

theorem block_step_mul_vec {N : ℕ} (u : ℤ) (Z : Φ × Fin (r + 1) → ZMod N) (φ : Φ) (i : Fin (r + 1)) :
    ((integer_level_matrix Φ r u).map (Int.cast : ℤ → ZMod N) *ᵥ Z) (φ, i) = exists_unique_power_series_lift (u : ZMod N) (fun l => Z (φ, l)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, integer_level_matrix, Matrix.map_apply,
    Matrix.submatrix_apply, Prod.swap, Matrix.blockDiagonal_apply]
  rw [Finset.sum_eq_single φ]
  · simp [exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct]
  · intro φ' _ h
    simp [Ne.symm h]
  · simp

theorem det_block_step_mod (Φ : Type) [Fintype Φ] [DecidableEq Φ] (r : ℕ) (u : ℤ) (N : ℕ) :
    ((integer_level_matrix Φ r u).map (Int.cast : ℤ → ZMod N)).det = 1 := by
  rw [show (integer_level_matrix Φ r u).map (Int.cast : ℤ → ZMod N) = (Int.castRingHom (ZMod N)).mapMatrix (integer_level_matrix Φ r u)
    from rfl, ← RingHom.map_det, det_block_step, map_one]

end Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem uniform_pair_mul_vec {N : ℕ} [NeZero N] {E₁ E₂ : characteristic_locus → σ → ZMod N} (h : siegel_uniformization_1 fun o => (E₁ o, E₂ o))
    (M : Matrix σ σ (ZMod N)) (hM : IsUnit M.det) : siegel_uniformization_1 fun o => (M *ᵥ E₁ o, M *ᵥ E₂ o) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h
    { toFun := fun z => (M *ᵥ z.1, M *ᵥ z.2)
      invFun := fun z => (M⁻¹ *ᵥ z.1, M⁻¹ *ᵥ z.2)
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }

theorem uniform_pair_add_right_1 {N : ℕ} [NeZero N] {E₁ E₂ : characteristic_locus → σ → ZMod N} (h : siegel_uniformization_1 fun o => (E₁ o, E₂ o)) :
    siegel_uniformization_1 fun o => (E₁ o, E₁ o + E₂ o) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h
    { toFun := fun x => (x.1, x.1 + x.2)
      invFun := fun x => (x.1, x.2 - x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem sum_character_uniform_sections (S : DerivationEmbeddingInvariance D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → SignOrderData r)
    (hb : ∀ φ i, nonnegative_function_family_bound n (b φ i)) {E : characteristic_locus → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    (prime_power_fiber_scaling_finset_sum Finset.univ fun φ => Cone.homogeneous_mem_span_of_degree_gt S n (b φ) fun o l => E o (φ, l)) =
      Cone.homogeneous_mem_span_of_degree_gt S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), sum_filtration_increments S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (com_125.Cone.cone_of_nonnegative_family S (hb q.1 q.2))
  rw [Cone.homogeneous_mem_span_of_degree_gt, h_arg_13434.sum_character_prod_type hu]
  rfl

theorem uniform_pair_cone_bound (S : DerivationEmbeddingInvariance D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, nonnegative_function_family_bound n (A α))
    (M : Matrix σ σ (ZMod (p ^ n))) (hM : IsUnit M.det) {F₁ F₂ : characteristic_locus → σ → ZMod (p ^ n)}
    (h : siegel_uniformization_1 fun o => (F₁ o, F₂ o)) :
    Cone.homogeneous_mem_span_of_degree_gt S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.homogeneous_mem_span_of_degree_gt S n A (fun o => M *ᵥ F₂ o) =
      Cone.homogeneous_mem_span_of_degree_gt S n A (fun o => M *ᵥ F₁ o) ⊞₂ Cone.homogeneous_mem_span_of_degree_gt S n A (fun o => M *ᵥ (F₁ o + F₂ o)) := by
  rw [homogeneous_span_eq S hA (uniform_pair_mul_vec h M hM)]
  simp only [Matrix.mulVec_add]

theorem sign_order_uniform_pair_bound {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)
    (a : Φ → SignOrderData r) (ha : ∀ φ, sign_order_condition_1 n (a φ)) {E₁ E₂ : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}
    (h : siegel_uniformization_1 fun o => (E₁ o, E₂ o)) (v : marked_geometric_fiber) :
    complex_period_condition.marked_fiber_observable (w := w) P n a E₁ v ⊞₂ complex_period_condition.marked_fiber_observable (w := w) P n a E₂ v =
      complex_period_condition.marked_fiber_observable (w := w) P n a E₁ v ⊞₂ complex_period_condition.marked_fiber_observable (w := w) P n a (fun o => E₁ o + E₂ o) v := by
  unfold complex_period_condition.marked_fiber_observable
  split_ifs with h7
  · have h₁ : siegel_uniformization_1 E₁ := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h
    have h₂ : siegel_uniformization_1 E₂ := FiniteMeasureModels.uniformization_right h
    have h₃ : siegel_uniformization_1 fun o => E₁ o + E₂ o := FiniteMeasureModels.uniformization_right (uniform_pair_add_right_1 h)
    cases v with
    | none =>
      simp only [optional_residue_weight, signed_theta_value]
      rw [sum_character_uniform_sections _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₁,
        sum_character_uniform_sections _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₂,
        sum_character_uniform_sections _ (fun φ => a φ ∘ Fin.rev) (fun φ i => ha φ _) h₃]
      have hA : ∀ q : Φ × Fin (r + 1), nonnegative_function_family_bound n ((a q.1 ∘ Fin.rev) q.2) := fun q => ha q.1 _
      have t1 := homogeneous_span_eq (w.sys P h7) hA h
      exact t1
    | some u =>
      simp only [optional_residue_weight, theta_signed_value]
      set M := (integer_level_matrix Φ r u).map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) with h_arg_5284
      have hM : IsUnit M.det := by rw [h_arg_5284, det_block_step_mod]; exact isUnit_one
      have key : ∀ E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n),
          (fun φ => Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (a φ) fun o => exists_unique_power_series_lift (u : ZMod ((P : ℕ) ^ n)) fun l => E o (φ, l)) =
            fun φ => Cone.homogeneous_mem_span_of_degree_gt (w.sys P h7) n (a φ) fun o l => (M *ᵥ E o) (φ, l) := by
        intro E
        funext φ
        congr 1
        funext o l
        rw [h_arg_5284, block_step_mul_vec]
      have hu : ∀ {E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, siegel_uniformization_1 E → siegel_uniformization_1 fun o => M *ᵥ E o :=
        fun hE => FiniteMeasureModels.siegel_uniformization_comp_equiv hE
          { toFun := fun z => M *ᵥ z
            invFun := fun z => M⁻¹ *ᵥ z
            left_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
            right_inv := fun z => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM] }
      have hb : ∀ φ i, nonnegative_function_family_bound n (a φ i) := fun φ i => ha φ i
      rw [key, key, key, sum_character_uniform_sections _ a hb (hu h₁), sum_character_uniform_sections _ a hb (hu h₂), sum_character_uniform_sections _ a hb (hu h₃)]
      have hA : ∀ q : Φ × Fin (r + 1), nonnegative_function_family_bound n (a q.1 q.2) := fun q => ha q.1 q.2
      have t1 := uniform_pair_cone_bound (w.sys P h7) hA M hM h
      exact t1
  · rfl

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4.LocalPrimeMeasures.PrimeMeasure_1
