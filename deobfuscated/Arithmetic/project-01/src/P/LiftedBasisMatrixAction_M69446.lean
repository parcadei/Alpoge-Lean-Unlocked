import P.ResidueDistLeSqrt_M44601

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace binary_sum_of_unit_difference

variable {p : ℕ} [Fact p.Prime]

def witt_matrix_action {A : Type} (a b c d : witt_vector_ring p) (w : Matrix Bool A (witt_vector_ring p)) : Matrix Bool A (witt_vector_ring p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem witt_row_transform_eq_matrix_action {A : Type} (t : witt_vector_ring p) (w : Matrix Bool A (witt_vector_ring p)) :
    witt_row_transform t w = witt_matrix_action 1 t 0 1 w := by
  funext α l
  cases α <;> simp [witt_row_transform, paired_row_transform, witt_matrix_action]

theorem lifted_basis_matrix_action {A : Type} {w : Matrix Bool A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) {a b c d : witt_vector_ring p}
    (h : IsUnit (a * d - b * c)) : IntegralDifferentialBasis (witt_matrix_action a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold IntegralDifferentialBasis at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, witt_matrix_action, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have shifted_commutator_sandwich_eq_zero := key true
  have mul_106 := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at shifted_commutator_sandwich_eq_zero mul_106
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * mul_106 - c.coeff 0 * shifted_commutator_sandwich_eq_zero
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * shifted_commutator_sandwich_eq_zero - b.coeff 0 * mul_106
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → characteristic_locus → ZMod (p ^ n)}

theorem sum_pullback_orthogonality (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) {M M' : Matrix Bool A (witt_vector_ring p)}
    (hM : IntegralDifferentialBasis M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : witt_vector_ring p) (hαγ : α ≠ γ)
    (h_loc_9611 : ∀ m, norm_kronecker_eq_mul (fun i => a (α, i)) m ≤ norm_kronecker_eq_mul (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.finite_polynomial_system_estimate Z M a α γ 0 χ hαγ int_109 hM (fun m => by simpa using h_loc_9611 m)
  simpa only [pow_zero, one_mul] using this.symm

theorem siegel_row_unit_scaling (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) {M M' : Matrix Bool A (witt_vector_ring p)}
    (hM : IntegralDifferentialBasis M) (a : Bool × Fin n → ℝ≥0) (u : Bool → witt_vector_ring p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u int_109 hM hu

theorem signed_weight_norm_le (j : Fin n) (m : ℕ) :
    norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (true, i)) m ≤ norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (false, i)) m := by
  have hr : norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold norm_kronecker_eq_mul signed_coordinate_weight_1
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold norm_kronecker_eq_mul signed_coordinate_weight_1
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem witt_row_weight_eq_matrix_action (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) {w : Matrix Bool A (witt_vector_ring p)}
    (hw : IntegralDifferentialBasis w) (j : Fin n) {N N' : witt_vector_ring p} (h : IsUnit (N' - N)) :
    ξ Z (witt_row_transform N w) (signed_coordinate_weight_1 j) = ξ Z (witt_matrix_action 1 N 1 N' w) (signed_coordinate_weight_1 j) := by
  set χ : witt_vector_ring p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have h_loc_1778 : IsUnit χ := h.unit⁻¹.isUnit
  rw [witt_row_transform_eq_matrix_action]
  calc ξ Z (witt_matrix_action 1 N 0 1 w) (signed_coordinate_weight_1 j) = ξ Z (witt_matrix_action 1 N χ (χ * N') w) (signed_coordinate_weight_1 j) :=
        sum_pullback_orthogonality (M := witt_matrix_action 1 N 0 1 w) hξ int_109 (lifted_basis_matrix_action hw (by simp)) _ true false χ (by decide)
          (signed_weight_norm_le j) (by
            funext α l
            cases α
            · simp [witt_matrix_action, Matrix.updateRow_apply]
            · simp [witt_matrix_action, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (witt_matrix_action 1 N 1 N' w) (signed_coordinate_weight_1 j) :=
        siegel_row_unit_scaling (M := witt_matrix_action 1 N 1 N' w) hξ int_109 (lifted_basis_matrix_action hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [h_loc_1778])
          (by
            funext α l
            cases α
            · simp [witt_matrix_action]
            · simp [witt_matrix_action]
              ring)

theorem coordinate_weight_swap (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) {w : Matrix Bool A (witt_vector_ring p)}
    {N N' : witt_vector_ring p} (hM : IntegralDifferentialBasis (witt_matrix_action 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (witt_matrix_action 1 N' 1 N w) a = ξ Z (witt_matrix_action 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (witt_matrix_action 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩ (fun q => a (!q.1, q.2)) int_109 hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (witt_matrix_action 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id = witt_matrix_action 1 N' 1 N w := by
    funext α l
    cases α <;> simp [witt_matrix_action]
  rw [hsub]
  congr 1
  funext q
  simp

theorem signed_weight_add_flip (j : Fin n) :
    (signed_coordinate_weight_1 j + fun q => signed_coordinate_weight_1 j (!q.1, q.2)) = pair_weight j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [signed_coordinate_weight_1, pair_weight, add_comm]

theorem pair_weight_invariant (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) {w : Matrix Bool A (witt_vector_ring p)}
    (hw : IntegralDifferentialBasis w) (j : Fin n) {N N' : witt_vector_ring p} (h : IsUnit (N' - N)) (s : witt_vector_ring p) :
    ξ Z (witt_matrix_action 1 N 1 N' w) (pair_weight j) = ξ Z (witt_row_transform s w) (pair_weight j) := by
  rw [witt_row_transform_eq_matrix_action]
  calc ξ Z (witt_matrix_action 1 N 1 N' w) (pair_weight j) = ξ Z (witt_matrix_action 1 N 0 (N' - N) w) (pair_weight j) :=
        sum_pullback_orthogonality (M := witt_matrix_action 1 N 1 N' w) hξ int_109 (lifted_basis_matrix_action hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [witt_matrix_action, Matrix.updateRow_apply]
            · simp [witt_matrix_action, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (witt_matrix_action 1 N 0 1 w) (pair_weight j) :=
        siegel_row_unit_scaling (M := witt_matrix_action 1 N 0 1 w) hξ int_109 (lifted_basis_matrix_action hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [witt_matrix_action]
            · simp [witt_matrix_action])
    _ = ξ Z (witt_matrix_action 1 s 0 1 w) (pair_weight j) :=
        sum_pullback_orthogonality (M := witt_matrix_action 1 N 0 1 w) hξ int_109 (lifted_basis_matrix_action hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [witt_matrix_action, Matrix.updateRow_apply]
              ring
            · simp [witt_matrix_action, Matrix.updateRow_apply])

end binary_sum_of_unit_difference

open binary_sum_of_unit_difference in
theorem binary_sum_of_unit_difference_1 : binary_sum_of_unit_difference := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s int_109 hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : IntegralDifferentialBasis (witt_matrix_action 1 N 1 N' w) := lifted_basis_matrix_action hw (by convert h' using 1; ring)
  rw [witt_row_weight_eq_matrix_action hξ int_109 hw j h', witt_row_weight_eq_matrix_action hξ int_109 hw j h, coordinate_weight_swap hξ int_109 hM, ← hξ.add Z _ _ _ int_109 hM,
    signed_weight_add_flip, pair_weight_invariant hξ int_109 hw j h' s]

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
