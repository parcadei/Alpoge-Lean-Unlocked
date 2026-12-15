module

public import P.TriangularizableCartanProperty_M67329

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace FiniteMatrixOperators.DisjointConjugateSupports

open Matrix

theorem quadratic_form_lower_bound {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (C : ℝ)
    (hsym : ∀ i j, Y j i = Y i j) (hnn : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ Y *ᵥ m) (hdiag : ∀ i, 0 < Y i i)
    (dif_105 : 0 < Y.det) (hP : ∏ i, Y i i ≤ C * Y.det) (m : Fin g → ℝ) :
    1 / (C * ((g : ℝ) + 1) ^ g) * ∑ i, Y i i * m i ^ 2 ≤ m ⬝ᵥ Y *ᵥ m := by
  set s : Fin g → ℝ := fun i => Real.sqrt (Y i i) with hs
  have h_lt_710 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hdiag i)
  have hss : ∀ i, s i * s i = Y i i := fun i => Real.mul_self_sqrt (hdiag i).le
  set Z : Matrix (Fin g) (Fin g) ℝ := of fun i j => Y i j / (s i * s j) with int_109
  have h_loc_23255 : ∀ x : Fin g → ℝ, x ⬝ᵥ Z *ᵥ x = (fun i => x i / s i) ⬝ᵥ Y *ᵥ (fun i => x i / s i) := by
    intro x
    simp only [dotProduct, mulVec, int_109, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := (h_lt_710 i).ne'
    have hj := (h_lt_710 j).ne'
    field_simp
  have h_loc_2215 : Z.IsHermitian := by
    refine IsHermitian.ext fun i j => ?_
    simp only [int_109, of_apply, star_trivial]
    rw [hsym, mul_comm (s j)]
  have h_loc_18948 : Z.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg h_loc_2215 fun x => by rw [star_trivial, h_loc_23255]; exact hnn _
  have h_loc_11578 : ∀ i, Z i i = 1 := fun i => by
    simp only [int_109, of_apply, hss]; exact div_self (hdiag i).ne'
  have h_loc_625 : Z = diagonal (fun i => (s i)⁻¹) * Y * diagonal (fun i => (s i)⁻¹) := by
    ext i j
    simp only [int_109, of_apply, mul_diagonal, diagonal_mul]
    have hi := (h_lt_710 i).ne'
    have hj := (h_lt_710 j).ne'
    field_simp
  have h_loc_23132 : (∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← hss i]
    have hi := (h_lt_710 i).ne'
    field_simp
  have h_ne_zero_1139 : Z.det * ∏ i, Y i i = Y.det := by
    rw [h_loc_625, det_mul, det_mul, det_diagonal]
    calc (∏ i, (s i)⁻¹) * Y.det * (∏ i, (s i)⁻¹) * ∏ i, Y i i
        = ((∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i) * Y.det := by ring
      _ = Y.det := by rw [h_loc_23132, one_mul]
  have h_le_5101 : 0 ≤ Z.det := h_loc_18948.det_nonneg
  have h_loc_21661 : 1 ≤ C * Z.det := by
    have h1 : Y.det ≤ Z.det * (C * Y.det) := by
      calc Y.det = Z.det * ∏ i, Y i i := h_ne_zero_1139.symm
        _ ≤ Z.det * (C * Y.det) := mul_le_mul_of_nonneg_left hP h_le_5101
    have h2 : Y.det * 1 ≤ Y.det * (C * Z.det) := by nlinarith
    exact le_of_mul_le_mul_left h2 dif_105
  set μ := h_loc_2215.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => h_loc_18948.eigenvalues_nonneg i
  have h_loc_18473 : Z.det = ∏ i, μ i := by
    have := h_loc_2215.det_eq_prod_eigenvalues
    simpa using this
  have h_loc_24281 : ∑ i, μ i = g := by
    have trace_bound_of_entry_bounds : Z.trace = ∑ i, μ i := by simpa using h_loc_2215.trace_eq_sum_eigenvalues
    rw [← trace_bound_of_entry_bounds, trace]
    simp [h_loc_11578]
  have h_le_122 : ∀ j, μ j ≤ (g : ℝ) + 1 := by
    intro j
    have := Finset.single_le_sum (f := μ) (fun k _ => hμ0 k) (Finset.mem_univ j)
    linarith
  have h_lt_213 : 0 < C := by
    have hp : 0 < ∏ i, Y i i := Finset.prod_pos fun i _ => hdiag i
    by_contra hc
    push_neg at hc
    nlinarith
  have h_loc_2065 : ∀ i, 1 / (C * ((g : ℝ) + 1) ^ g) ≤ μ i := by
    intro i
    have h_mem_588 : ∏ j ∈ Finset.univ.erase i, μ j ≤ ((g : ℝ) + 1) ^ g := by
      calc ∏ j ∈ Finset.univ.erase i, μ j ≤ ∏ _j ∈ Finset.univ.erase i, ((g : ℝ) + 1) :=
            Finset.prod_le_prod₀ (fun j _ => hμ0 j) (fun j _ => h_le_122 j)
        _ = ((g : ℝ) + 1) ^ (Finset.univ.erase i).card := Finset.prod_const _
        _ ≤ ((g : ℝ) + 1) ^ g := by
            apply pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
            calc (Finset.univ.erase i).card ≤ Finset.univ.card := Finset.card_erase_le
              _ = g := by simp
    have hsplit : ∏ j, μ j = μ i * ∏ j ∈ Finset.univ.erase i, μ j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have h_lt_593 : 0 < ((g : ℝ) + 1) ^ g := by positivity
    rw [div_le_iff₀ (mul_pos h_lt_213 h_lt_593)]
    have h1 : 1 ≤ C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) := by rw [← hsplit, ← h_loc_18473]; exact h_loc_21661
    have h2 : C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) ≤ C * (μ i * ((g : ℝ) + 1) ^ g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_mem_588 (hμ0 i)) h_lt_213.le
    linarith
  have key := eigenvalue_lower_bound_quadratic_form h_loc_2215 _ h_loc_2065 (fun i => s i * m i)
  rw [h_loc_23255] at key
  have e1 : (fun i => s i * m i / s i) = m := by
    funext i; have := (h_lt_710 i).ne'; field_simp
  have e2 : (fun i => s i * m i) ⬝ᵥ (fun i => s i * m i) = ∑ i, Y i i * m i ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hss i]; ring
  rw [e1, e2] at key
  exact key

theorem symplectic_positivity_of_matrix (h : pos_def_congruence_reduction) : symplectic_positivity_condition := by
  intro g
  set C : ℝ := (((g : ℝ) + 1) * 2 ^ g) ^ g with hC
  refine ⟨1 / (C * ((g : ℝ) + 1) ^ g), by positivity, fun Y hY => ?_⟩
  obtain ⟨threshold_subspace_1, h_loc_10578, h_ne_zero_680⟩ := exists_integral_derivation_witness hY
  set σ := Tuple.sort (fun i => congr threshold_subspace_1 Y i i) with hσ
  set U := threshold_subspace_1.submatrix id σ with h_arg_1752
  have hU : IsUnit U.det := is_unit_det_permute_columns h_loc_10578 σ
  have stable_subspace_of_commuting_span : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → integral_matrix_weight U Y ≤ integral_matrix_weight V Y := by
    intro V hV; rw [h_arg_1752, matrix_weight_permute_columns]; exact h_ne_zero_680 V hV
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · intro i j hij
    rw [h_arg_1752, congr_submatrix_apply, congr_submatrix_apply]
    exact Tuple.monotone_sort (fun i => congr threshold_subspace_1 Y i i) hij
  · intro i j hij
    exact minimal_weight_pair_bound hY hU stable_subspace_of_commuting_span i j (ne_of_lt hij)
  · intro m
    obtain ⟨V, hV, h_loc_13353⟩ := exists_unimodular_weight_le_det h hY
    have hP : ∏ i, congr U Y i i ≤ C * (congr U Y).det := by
      rw [det_congr_eq_det hU]
      exact (stable_subspace_of_commuting_span V hV).trans h_loc_13353
    have hsym : ∀ i j, congr U Y j i = congr U Y i j := by
      intro i j; rw [congruence_entry_eq_dot_product, congruence_entry_eq_dot_product, hermitian_dot_mul_vec_comm hY.1]
    have hnn : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ congr U Y *ᵥ x := by
      intro x
      have hcast : congr U Y = (U.map ((↑) : ℤ → ℝ))ᴴ * Y * U.map ((↑) : ℤ → ℝ) := by
        rw [congr, conjTranspose_eq_transpose_of_trivial]
      have := (hY.posSemidef.conjTranspose_mul_mul_same (U.map ((↑) : ℤ → ℝ))).dotProduct_mulVec_nonneg x
      rw [← hcast, star_trivial] at this
      exact this
    have dif_105 : 0 < (congr U Y).det := by rw [det_congr_eq_det hU]; exact hY.det_pos
    exact quadratic_form_lower_bound C hsym hnn (congr_diag_pos hY hU) dif_105 hP m

end FiniteMatrixOperators.DisjointConjugateSupports
