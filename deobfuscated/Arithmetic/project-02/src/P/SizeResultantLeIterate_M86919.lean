module
public import P.SizeModByMonicLe_M31713
public import P.AnalyticGroupCoordinatesAtOne_M09964

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace WeightedRingFiltration

section Level
variable {R : Type} [CommRing R] (ν : WeightedRingFiltration R) {G : ℕ → ℕ} (hG : Num_100 G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem sylvester_entry_size_le_iterate (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b)
    (k l : Fin (m + n)) : ν.size (sylvester p q m n k l) ≤ G^[i + 1] b := by
  induction l using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    exact ν.size_ite_le hG (ν.exp_bound_of_scale_separation hG hq _) (ν.nonneg_of_filtration_level hG)
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    exact ν.size_ite_le hG (ν.exp_bound_of_scale_separation hG hp _) (ν.nonneg_of_filtration_level hG)

private theorem bounded_degree_polynomial_size_le_iterate {N j : ℕ} (f : R[X]_N) (hN : N ≤ G^[j] b)
    (hf : ∀ k, ν.size ((degreeLT.basis R N).repr f k) ≤ G^[j] b) : ν.map_pow_and_aeval_of_map_mul_right.size (f : R[X]) ≤ G^[j + 1] b := by
  have exists_weighted_homogeneous_monic_relation : (f : R[X]).degree < N := mem_degreeLT.1 f.2
  refine ν.size_le_of_degree_coeff_le hG ?_ fun k => ?_
  · exact (natDegree_le_of_degree_le exists_weighted_homogeneous_monic_relation.le).trans hN
  · by_cases hk : k < N
    · simpa using hf ⟨k, hk⟩
    · rw [coeff_eq_zero_of_degree_lt (exists_weighted_homogeneous_monic_relation.trans_le (by exact_mod_cast not_lt.1 hk))]
      exact ν.nonneg_of_filtration_level hG

theorem size_resultant_le_iterate (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) : ν.size (resultant p q m n) ≤ G^[i + 5] b := by
  have h := ν.valuation_det_le_mul_prod hG (hG.card_fin_le_iterate (hG.lev_100 hm hn)) (ν.sylvester_entry_size_le_iterate hG hp hq)
  exact hG.up h (by omega)

theorem exists_polynomials_of_degree_lt (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) (hq : ν.map_pow_and_aeval_of_map_mul_right.size q ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) (projection_intertwines_matrix : p.natDegree ≤ m) (module_condition_of_extension : q.natDegree ≤ n) (h : m ≠ 0 ∨ n ≠ 0) :
    ∃ u v : R[X], u.degree < n ∧ v.degree < m ∧ p * u + q * v = C (resultant p q m n) ∧
      ν.map_pow_and_aeval_of_map_mul_right.size u ≤ G^[i + 9] b ∧ ν.map_pow_and_aeval_of_map_mul_right.size v ≤ G^[i + 9] b := by
  have h1 : (1 : R[X]) ∈ degreeLT R (m + n) := by
    rw [mem_degreeLT]
    refine degree_one_le.trans_lt ?_
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  set w := adjSylvester (m := m) (n := n) p q ⟨1, h1⟩ with hw
  have heq : ((sylvesterMap p q projection_intertwines_matrix module_condition_of_extension w)).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester p q projection_intertwines_matrix module_condition_of_extension) ⟨1, h1⟩).1)
  have hsum : p * (w.2 : R[X]) + q * (w.1 : R[X]) = C (resultant p q m n) := by
    simpa [Algebra.smul_def] using heq
  have hcard : Nat.card (Fin (m + n)) ≤ G^[i + 4] b :=
    hG.card_fin_le_iterate (hG.up (hG.lev_100 hm hn) (by omega))
  have hrep : ∀ j, ν.size ((((degreeLT.basis R m).prod (degreeLT.basis R n)).reindex finSumFinEquiv).repr w j)
      ≤ G^[i + 6] b := by
    intro j
    rw [hw, adjSylvester, Matrix.repr_toLin]
    refine ν.size_mul_vec_le hG hcard (fun k l => ?_) (fun l => ?_) j
    · exact ν.adjugate_entry_bound hG (hG.card_fin_le_iterate (hG.lev_100 hm hn)) (ν.sylvester_entry_size_le_iterate hG hp hq) k l
    · rw [degreeLT.basis_repr, coeff_one]
      exact ν.size_ite_le hG (ν.one_le_log_norm_discr_sum hG) (ν.nonneg_of_filtration_level hG)
  refine ⟨w.2, w.1, mem_degreeLT.1 w.2.2, mem_degreeLT.1 w.1.2, hsum, ?_, ?_⟩
  · refine hG.up (ν.bounded_degree_polynomial_size_le_iterate hG w.2 (hG.up (j := i + 6) hn (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inr k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr] at this
  · refine hG.up (ν.bounded_degree_polynomial_size_le_iterate hG w.1 (hG.up (j := i + 6) hm (by omega)) fun k => ?_) (by omega)
    have := hrep (finSumFinEquiv (Sum.inl k))
    rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl] at this

theorem charpoly_size_bound {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α R} (hα : Nat.card α ≤ G^[i] b)
    (hM : ∀ k l, ν.size (M k l) ≤ G^[i] b) : ν.map_pow_and_aeval_of_map_mul_right.size M.charpoly ≤ G^[i + 6] b := by
  have h_loc_576 : ∀ k l, ν.map_pow_and_aeval_of_map_mul_right.size (M.charmatrix k l) ≤ G^[i + 2] b := by
    intro k l
    rw [Matrix.charmatrix_apply]
    refine ν.map_pow_and_aeval_of_map_mul_right.functional_sub_le_of_replacement hG ?_ (hG.up (ν.size_const_le_iterate hG (hM k l)) (by omega))
    rw [Matrix.diagonal_apply]
    exact ν.map_pow_and_aeval_of_map_mul_right.size_ite_le hG (ν.cubic_coordinate_le hG) (ν.map_pow_and_aeval_of_map_mul_right.nonneg_of_filtration_level hG)
  exact hG.up (ν.map_pow_and_aeval_of_map_mul_right.valuation_det_le_mul_prod hG (hG.up hα (by omega)) h_loc_576) (by omega)

theorem outer_coeff_size_le {E : R[X][Y]} (hn : n ≤ G^[i] b) (hE : ν.energy_gap_le_perturbed_norm_sq.size E ≤ G^[i] b) :
    ν.map_pow_and_aeval_of_map_mul_right.size (outer_coeff n E) ≤ G^[i + 9] b := by
  have hd : ν.map_pow_and_aeval_of_map_mul_right.map_pow_and_aeval_of_map_mul_right.size (derivative E) ≤ G^[i + 4] b := ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG hE
  have h := ν.map_pow_and_aeval_of_map_mul_right.size_resultant_le_iterate hG (hG.up hE (by omega)) hd (hG.up hn (by omega))
    (hG.functional_sub_le_of_replacement (y := 1) (hG.up hn (by omega)))
  simpa [outer_coeff] using h

theorem polynomial_matrix_size_bound_1 [Algebra ℚ R] (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (hn : n ≤ G^[i] b)
    (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b) : ν.map_pow_and_aeval_of_map_mul_right.size (polynomial_transform_over_rat_algebra n p) ≤ G^[i + 22] b := by
  have hc : ν.size (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) ≤ G^[i + 1] b := by
    have := hν (n + 1)
    push_cast at this
    exact this.trans (hG.step_succ_le_step hn)
  have height_ratio_le : ν.map_pow_and_aeval_of_map_mul_right.size (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p) ≤ G^[i + 5] b :=
    ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up (ν.size_const_le_iterate hG hc) (by omega)) (ν.derivative_size_le_iterate hG hp)
  have h_loc_576 : ∀ k l : Fin n, ν.size (((p * X ^ (l : ℕ)) %ₘ
      (C (algebraMap ℚ R ((n + 1 : ℚ)⁻¹)) * derivative p)).coeff k) ≤ G^[i + 14] b := by
    intro k l
    have hX : ν.map_pow_and_aeval_of_map_mul_right.size ((X : R[X]) ^ (l : ℕ)) ≤ G^[i + 2] b :=
      ν.map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hG (ν.cubic_coordinate_le hG) (hG.up (l.2.le.trans hn) (by omega))
    have hmul : ν.map_pow_and_aeval_of_map_mul_right.size (p * X ^ (l : ℕ)) ≤ G^[i + 3] b :=
      ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up hp (by omega)) hX
    exact ν.exp_bound_of_scale_separation hG (ν.size_mod_by_monic_le hG (hG.up hmul (by omega)) height_ratio_le) k
  have h := ν.charpoly_size_bound hG (hG.card_fin_le_iterate (hG.up hn (by omega))) h_loc_576
  exact hG.up h (by omega)

end Level

private theorem filtered_polynomial_size_estimate {R : Type} [CommRing R] [Algebra ℚ R] (ν : WeightedRingFiltration R) {G : ℕ → ℕ} (hG : Num_100 G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) (r : ℕ) :
    ∀ (i b : ℕ) (p : R[X]), r ≤ G^[i] b → ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[i] b →
      ν.map_pow_and_aeval_of_map_mul_right.size (recursive_polynomial_comp r p) ≤ G^[26 * r + i + 1] b ∧
        ∀ a, ν.size (recursive_matrix_polynomial_data r p a) ≤ G^[26 * r + i + 1] b := by
  induction r with
  | zero =>
    intro i b p _ _
    refine ⟨?_, fun a => a.elim0⟩
    simpa [recursive_polynomial_comp] using ν.cubic_coordinate_le hG (i := i) (b := b)
  | succ r ih =>
    intro i b p hr hp
    have hs := ν.polynomial_matrix_size_bound_1 hG hν ((Nat.le_succ r).trans hr) hp
    obtain ⟨h₁, h₂⟩ := ih (i + 22) b (polynomial_transform_over_rat_algebra r p) (hG.up ((Nat.le_succ r).trans hr) (by omega)) hs
    have h_loc_9611 : 26 * r + (i + 22) + 1 ≤ 26 * (r + 1) + i + 1 - 4 := by omega
    have hp' : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ G^[26 * (r + 1) + i + 1 - 4] b := hG.up hp (by omega)
    have h₁' := hG.up h₁ h_loc_9611
    refine ⟨?_, fun a => ?_⟩
    · have := ν.integral_structure_iteration_bound hG h₁' hp'
      simp only [recursive_polynomial_comp]
      exact hG.up this (by omega)
    · refine Fin.cases ?_ (fun a => ?_) a
      · have := ν.valuation_evaluation_bounded_by_coefficients hG h₁' (ν.nonneg_of_filtration_level hG)
        simp only [recursive_matrix_polynomial_data, Fin.cons_zero]
        exact hG.up this (by omega)
      · simp only [recursive_matrix_polynomial_data, Fin.cons_succ]
        exact hG.up (h₂ a) (by omega)

theorem polynomial_size_estimate_1 {R : Type} [CommRing R] [Algebra ℚ R] (ν : WeightedRingFiltration R) {G : ℕ → ℕ} (hG : Num_100 G)
    (hν : ∀ j : ℕ, ν.size (algebraMap ℚ R (j : ℚ)⁻¹) ≤ j) {b r : ℕ} {p : R[X]} (hr : r ≤ b)
    (hp : ν.map_pow_and_aeval_of_map_mul_right.size p ≤ b) :
    ν.map_pow_and_aeval_of_map_mul_right.size (recursive_polynomial_comp r p) ≤ jump_1 G b ∧ ∀ a, ν.size (recursive_matrix_polynomial_data r p a) ≤ jump_1 G b := by
  obtain ⟨h₁, h₂⟩ := filtered_polynomial_size_estimate ν hG hν r 0 b p hr hp
  have hle : 26 * r + 0 + 1 ≤ G^[99] b :=
    hG.up (hG.step_succ_le_step (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := 0) (x := 26) (by norm_num)) (hG.hei_100 2 hr))) (by norm_num)
  exact ⟨h₁.trans (hG.iterate_le_jump_2 hle), fun a => (h₂ a).trans (hG.iterate_le_jump_2 hle)⟩

end WeightedRingFiltration

end w_arith.scalar_extension_condition_1
