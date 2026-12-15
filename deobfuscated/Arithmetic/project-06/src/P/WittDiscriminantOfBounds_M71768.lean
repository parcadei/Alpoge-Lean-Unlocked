module
public import P.ExistsSurjectiveResidueMap_M55904
public import P.MdiffCompSpecialLinearAction_M58737
public import P.ModularDualRelation_M71809
public import P.DeterminantPairingSymmetry_M75039
public import P.ExistsIntegralDiscriminantExpansion_M88250
public import P.DedekindArithmeticCondition_M52387

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Classes

variable {p : ℕ} [Fact p.Prime] {h_mem_248 h_loc_8077 : ℕ → ℝ} {q : ℚ}

private lemma matrix_residue_neg_iff (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrix_residue_condition ψ i (-X) ↔ matrix_residue_condition ψ i X := by
  have dif_105 : (-X).det = X.det := by simp [Matrix.det_neg]
  have h_loc_7251 : zmod_two_by_two_matrix_pairing (-X) ψ = -zmod_two_by_two_matrix_pairing X ψ := by simp [zmod_two_by_two_matrix_pairing, Matrix.trace_neg]
  have h_loc_17868 : (∃ k : ZMod p, -X = k • ψ) ↔ ∃ k : ZMod p, X = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, hk]⟩
  simp only [matrix_residue_condition, dif_105, h_loc_7251, neg_eq_zero, ne_eq, h_loc_17868]

open Classical in
private lemma residue_indicator_apply (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    modular_matrix_relation ψ i (m, X) = if residue_index_3 i = m ∧ matrix_residue_condition ψ i X then 1 else 0 := by
  simp [modular_matrix_relation, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma matrix_zero_indicator_sum (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    residue_matrix_coefficients q ψ (m, X) = (if 0 = m ∧ X.det = 0 ∧ zmod_two_by_two_matrix_pairing X ψ = 0 then 1 else 0) +
      (if 0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X then q else 0) := by
  simp [residue_matrix_coefficients, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma residue_coeff_neg (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : residue_matrix_coefficients q ψ (m, -X) = residue_matrix_coefficients q ψ (m, X) := by
  have hd : (-X).det = X.det := by simp [Matrix.det_neg]
  have hq : zmod_two_by_two_matrix_pairing (-X) ψ = 0 ↔ zmod_two_by_two_matrix_pairing X ψ = 0 := by simp [zmod_two_by_two_matrix_pairing, Matrix.trace_neg]
  rw [matrix_zero_indicator_sum, matrix_zero_indicator_sum, hd]
  simp only [hq, zero_eq_neg, @eq_comm _ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) X]

private lemma matrix_component_neg (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : modular_matrix_relation ψ i (m, -X) = modular_matrix_relation ψ i (m, X) := by
  classical
  simp only [residue_indicator_apply, matrix_residue_neg_iff]

theorem modular_matrix_bound_of_local_conditions
    (hL : matrix_fourier_inversion_and_hyperplane_sum) (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action)
    (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) (hR : modular_torsion_square_and_cube) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) (hO : valuation_bound_condition_7)
    (hT : modular_subring_condition) {t : ZMod p} (hp : 37 ≤ p) (ht : t ≠ 0)
    (hw : matrix_local_bound (valuation_transfer_product t) h_mem_248 h_loc_8077) (h1 : h_mem_248 0 = 1) (hq : h_loc_8077 0 = q)
    (h_loc_8144 : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ h_mem_248 n ∧ h_mem_248 n ≤ 39 * exp (-(n : ℝ) / √p))
    (h_le_1649 : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ h_loc_8077 n ∧ h_loc_8077 n ≤ 39 * exp (-(n : ℝ) / (p * √p))) :
    ∃ N₀ m₀ c F, modular_expansion_condition_1 t N₀ m₀ c F ∧ matrix_weight_condition h_mem_248 h_loc_8077 t N₀ m₀ c := by
  have hpos : ∀ i, 0 < combined_sequence_term h_mem_248 h_loc_8077 i := fun i => by
    have h2 : 0 < h_mem_248 (residue_index_3 i) := lt_of_lt_of_le (by positivity) (h_loc_8144 _ (Nat.succ_pos _)).1
    have h3 : 0 < h_loc_8077 (residue_index_3 i) := lt_of_lt_of_le (by positivity) (h_le_1649 _ (Nat.succ_pos _)).1
    unfold combined_sequence_term
    split_ifs <;> first | omega | linarith
  obtain ⟨a, ha0, ha⟩ := exists_integral_discriminant_expansion
  have : FiniteDimensional ℚ (bivariate_coefficient_ring p) :=
    finite_dimensional_modular_span hW hE hG hS blo_104 h_mem_1851 ha ha0
  have hp2 : p ≠ 2 := by omega
  have hsum := modular_dual_relation hp2
    (fun lam homogeneous_pred => discriminant_fourier_large_prime hL hW hE hG hS blo_104 hR h_mem_1851 hO hp ha ha0 lam homogeneous_pred) ht hw h1 hq
  obtain ⟨m₀, hm₀, hk, w', hw', hrel⟩ := hT (bivariate_coefficient_ring p)
    (Submodule.Quotient.mk (residue_matrix_coefficients q (valuation_transfer_product t)))
    (fun i => Submodule.Quotient.mk (modular_matrix_relation (valuation_transfer_product t) i)) (combined_sequence_term h_mem_248 h_loc_8077)
    hpos hsum (3 * p ^ 2) 3 (by norm_num)
  obtain ⟨M₀, h_loc_3537⟩ := hk
  have hM : p ^ 2 ≤ M₀ := by
    generalize p ^ 2 = x at hm₀ ⊢
    omega
  have hw'' : ∀ i < 3 * M₀, 9999 / 10000 * combined_sequence_term h_mem_248 h_loc_8077 i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * combined_sequence_term h_mem_248 h_loc_8077 i := fun i hi => hw' i (by omega)
  have hmem : matrix_weight_vector q (valuation_transfer_product t) (3 * M₀) w' ∈ matrix_relation_space p ⊔ modular_relation_submodule p := by
    rw [← Submodule.Quotient.mk_eq_zero, ← h_loc_3537, ← hrel, matrix_weight_vector, Submodule.Quotient.mk_add]
    congr 1
    exact (map_sum (matrix_relation_space p ⊔ modular_relation_submodule p).mkQ _ _).trans (by simp)
  have heven : ∀ m X, matrix_weight_vector q (valuation_transfer_product t) (3 * M₀) w' (m, -X) = matrix_weight_vector q (valuation_transfer_product t) (3 * M₀) w' (m, X) := by
    intro m X
    classical
    simp only [matrix_weight_vector, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      matrix_component_neg, residue_coeff_neg]
  have h_loc_24305 : ∀ m X, matrix_weight_vector q (valuation_transfer_product t) (3 * M₀) w' (m, X) ≠ 0 → (m : ZMod p) = X.det := by
    intro m X eva_108
    by_contra hc
    apply eva_108
    classical
    simp only [matrix_weight_vector, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      residue_indicator_apply, matrix_zero_indicator_sum]
    have hz : ∀ i, ¬(residue_index_3 i = m ∧ matrix_residue_condition (valuation_transfer_product t) i X) := by
      rintro i ⟨rfl, h, -⟩
      exact hc h.symm
    have h1 : ¬(0 = m ∧ X.det = 0 ∧ zmod_two_by_two_matrix_pairing X (valuation_transfer_product t) = 0) := by
      rintro ⟨rfl, h, -⟩
      exact hc (by simp [h])
    have h2 : ¬(0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X) := by
      rintro ⟨rfl, rfl⟩
      exact hc (by simp)
    simp only [hz, h1, h2, ↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero]
  obtain ⟨F, hF, hP⟩ := exists_modular_family_of_mem_sup hL heven h_loc_24305 hmem
  obtain ⟨N₀, c, F', h⟩ := modular_weight_estimate_1 ht hp hM hw'' h_loc_8144 h_le_1649 hF hP
  exact ⟨N₀, M₀, c, F', h⟩

end Classes

theorem exponential_decay_two_sided {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : exp (-2 * π * n / b) / 1000 ≤ exp (-2 * π * n / b) ∧
    exp (-2 * π * n / b) ≤ 39 * exp (-(n : ℝ) / b) := by
  have h : exp (-2 * π * n / b) ≤ exp (-(n : ℝ) / b) := exp_le_exp.2
    (div_le_div_of_nonneg_right (by nlinarith [pi_gt_three, n.cast_nonneg (α := ℝ)]) hb)
  exact ⟨by linarith [exp_pos (-2 * π * n / b)], by linarith [exp_pos (-(n : ℝ) / b)]⟩

theorem witt_discriminant_of_bounds (hL : matrix_fourier_inversion_and_hyperplane_sum) (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action)
    (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) (hR : modular_torsion_square_and_cube) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) (hO : valuation_bound_condition_7)
    (hT : modular_subring_condition) : witt_discriminant_condition := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h, -⟩ := modular_matrix_bound_of_local_conditions (q := 1)
    (h_mem_248 := fun n => exp (-2 * π * n / √p)) (h_loc_8077 := fun n => exp (-2 * π * n / (p * √p)))
    hL hW hE hG hS blo_104 hR h_mem_1851 hO hT hp ht
    (fun _ _ hG => (hG.summable_matrix_residue_terms hL (transfer_matrix_ne_zero t)).2) (by simp) (by simp)
    (fun n _ => exponential_decay_two_sided (by positivity) n) (fun n _ => exponential_decay_two_sided (by positivity) n)
  exact ⟨N₀, m₀, c, F, h⟩

end Corollaries_1
