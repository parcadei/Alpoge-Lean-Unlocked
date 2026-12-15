module
public import P.NormalizedWeightCoordinates_M93375
public import P.DerivationFinsetProd_M71879

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Finset Real Module
open scoped MatrixGroups Classical

namespace PrimeValuations.I
open H
noncomputable section
variable {p : ℕ} [Fact p.Prime] {φ A B : residue_ring_mod_nat p}

theorem factorial_exp_bound_prod (a : NormalizedWeightCoordinates φ A) (b : NormalizedWeightCoordinates φ B) : NormalizedWeightCoordinates φ (A * B) := by
  obtain ⟨c, a⟩ := a
  obtain ⟨d, b⟩ := b
  exact ⟨d * c, by rw [Matrix.mul_assoc, b, Matrix.mul_smul, ← Matrix.mul_assoc, a, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]⟩
theorem normalized_weight_coordinates_inv (n : φ ≠ 0) (d : IsUnit A.det) (a : NormalizedWeightCoordinates φ A) : NormalizedWeightCoordinates φ A⁻¹ := by
  obtain ⟨c, a⟩ := a
  have e : φ * A⁻¹ = c • (A⁻¹ * φ) := by
    rw [← nonsing_inv_mul_cancel_left A φ d, a, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ d, ← Matrix.mul_smul _ c (φ * A), ← a, nonsing_inv_mul_cancel_left _ _ d]
  have c0 : c ≠ 0 := fun z => n (by rw [← nonsing_inv_mul_cancel_left A φ d, a, z]; simp)
  exact ⟨c⁻¹, by rw [e, inv_smul_smul₀ c0]⟩
theorem coefficient_complexity_neg (a : NormalizedWeightCoordinates φ A) : NormalizedWeightCoordinates φ (-A) := a.imp fun c h => by simp [h]
theorem normalized_weights_of_eigenvector (t : φ.trace = 0) (d : A.det ≠ 0) {k : ZMod p} (h : A * φ = k • φ) : NormalizedWeightCoordinates φ A := by
  have e : φ.adjugate = -φ := by
    rw [trace_fin_two] at t
    simp [adjugate_fin_two, exists_uniform_residue_bound, eq_neg_of_add_eq_zero_left t]
  have := congrArg (fun X => adjugate X * A) h
  simp only [adjugate_mul_distrib, adjugate_smul, e, Matrix.mul_assoc, adjugate_mul, Fintype.card_fin, Matrix.neg_mul,
    smul_neg, neg_inj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Nat.add_one_sub_one, pow_one] at this
  exact ⟨k / A.det * k, by rw [h, mul_smul, ← this, smul_smul, div_mul_cancel₀ _ d]⟩

theorem sum_inv_sqrt_le (s : Finset ℕ) : ∑ m ∈ s, 1 / √m ≤ 1 + 2 * √s.card := by
  suffices h : ∀ s : Finset ℕ, 0 ∉ s → ∑ m ∈ s, 1 / √m ≤ 2 * √s.card by
    rw [← sum_erase s (a := 0) (by simp)]
    refine (h _ (by simp)).trans (le_add_of_nonneg_of_le zero_le_one ?_)
    gcongr; exact erase_subset _ _
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    intro z
    have n : a ∉ s := fun c => (h a c).false
    have c : (insert a s).card ≤ a := (card_le_card fun x hx => mem_Icc.2 ⟨Nat.pos_of_ne_zero fun e => z (e ▸ hx),
      (mem_insert.1 hx).elim le_of_eq fun e => (h x e).le⟩).trans (by simp)
    have := ih fun e => z (mem_insert_of_mem e)
    rw [card_insert_of_notMem n] at c ⊢
    rw [sum_insert n]
    have r : 0 < √(s.card + 1 : ℕ) := by positivity
    have k : 1 / √a ≤ 1 / √(s.card + 1 : ℕ) := by gcongr
    refine (add_le_add (k.trans ((div_le_iff₀ r).2 ?_)) this).trans_eq (sub_add_cancel _ _)
    have e1 : √(s.card + 1 : ℕ) ^ 2 = s.card + 1 := by rw [sq_sqrt (by positivity)]; simp
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) s.card), sq_nonneg (√(s.card + 1 : ℕ) - √s.card)]

def GermExpressionBound (φ M : residue_ring_mod_nat p) (b : Bool) (X : matrix_degree_condition_1) (m : ℕ) : Prop := ¬p ∣ m ∧
  if b then X.det = m ∧ NormalizedWeightCoordinates φ (M⁻¹ * dist_le_of_rare_residue_error p X) else X.det = p * m ∧ φ.det = 0 ∧ ∃ c : ZMod p, M⁻¹ * dist_le_of_rare_residue_error p X = c • φ

theorem regular_representation_power (φ : residue_ring_mod_nat p) : 1 ≤ exists_integral_regular_representation φ ∧ √(p ^ (4 - if φ.det = 0 then 3 else 2) : ℕ) = exists_integral_regular_representation φ ^ 2 ∧
    (p : ℝ) = exists_integral_regular_representation φ ^ (if φ.det = 0 then 4 else 2) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have e : (p : ℝ) = exists_integral_regular_representation φ ^ (if φ.det = 0 then 4 else 2) := by
    rw [exists_integral_regular_representation, ← rpow_natCast, ← rpow_mul (by positivity)]
    split_ifs <;> norm_num
  refine ⟨one_le_rpow p1 (by split_ifs <;> norm_num), ?_, e⟩
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), Nat.cast_pow, e]
  split_ifs <;> ring

theorem exists_index_of_tensor_line {M : residue_ring_mod_nat p} (hM : IsUnit M.det) {U : Sub p} (h1 : ∀ A, A.det ≠ 0 → A ∈ U ∨ tensor_subspace_condition U A → NormalizedWeightCoordinates φ A)
    (h2 : φ.det = 0 → ∀ A, tensor_subspace_condition U A → ∃ c : ZMod p, A = c • φ) {τ τ' : ℍ} (c : WithoutComplexMultiplication_1 τ) : ∃ (b : Bool) (m : ℕ),
    encard_ge_of_short_vector (if φ.det = 0 then 3 else 2) (p ^ (4 - if φ.det = 0 then 3 else 2)) (aeval_preserves_congruence M 1 U) τ τ' ≤ 24 + 12 * exists_integral_regular_representation φ * (1 / √m) ∧
      (m ≠ 0 → ∃ X, satisfies_hypersurface_equations X ∧ PrescribedLocalFactors X τ τ' ∧ GermExpressionBound φ M b X m) := by
  by_cases ex : ∃ X, PrescribedLocalFactors X τ τ'
  swap
  · exact ⟨true, 0, (local_count_zero_of_no_factors (not_exists.1 ex)).trans_le (by simp), fun z => absurd rfl z⟩
  obtain ⟨X, pr, h⟩ := D.exists_hypersurface_with_local_factors ex.choose_spec
  have p0 := (Fact.out : p.Prime).pos
  have k := tensor_subspace_measure_bound (i := if φ.det = 0 then 3 else 2) (U := aeval_preserves_congruence M 1 U) c pr h (Nat.one_le_pow _ _ p0) le_rfl
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := regular_representation_power φ
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h.1.le
  have n0 : 0 < n := by have := h.1; omega
  have r : 0 < √n := by positivity
  have e : dist_le_of_rare_residue_error p X = M * (M⁻¹ * dist_le_of_rare_residue_error p X) * 1 := by rw [Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ hM]
  have dt : (M⁻¹ * dist_le_of_rare_residue_error p X).det = 0 ↔ p ∣ n := by
    rw [det_mul, mul_eq_zero_iff_left (isUnit_nonsing_inv_det M hM).ne_zero, det_approx_eq, hn, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff]
  rw [definable_formula_exists_arrays, Nat.cast_pow, div_self (by positivity), one_mul, e, hn, Int.cast_natCast, sqrt_div' _ (by positivity),
    sqrt_div' _ (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity), sqrt_sq (by positivity)] at k
  simp only [mem_transport_iff_symm_mem (U := U) hM.ne_zero (show (1 : residue_ring_mod_nat p).det ≠ 0 by simp),
    tensor_subspace_change_basis_iff (U := U) hM.ne_zero (show (1 : residue_ring_mod_nat p).det ≠ 0 by simp)] at k
  generalize encard_ge_of_short_vector _ _ (aeval_preserves_congruence M 1 U) τ τ' = μ at k ⊢
  have q0 : 0 < exists_integral_regular_representation φ := by linarith
  have a1 : 6 / (√n / exists_integral_regular_representation φ) = 6 * exists_integral_regular_representation φ * (1 / √n) := by field_simp
  have a2 : φ.det ≠ 0 → 6 / (√n * exists_integral_regular_representation φ / p) = 6 * exists_integral_regular_representation φ * (1 / √n) := fun z => by rw [eva_104, ite_eq_right z]; field_simp
  have a0 : 0 ≤ 6 * exists_integral_regular_representation φ * (1 / √n) := by positivity
  rw [a1] at k
  by_cases d : p ∣ n
  · have a3 : 6 * exists_integral_regular_representation φ * (1 / √n) ≤ 6 := by
      rw [mul_one_div, div_le_iff₀ r]
      gcongr
      refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd n0 d)))
      rw [eva_104]; exact pow_le_pow_right₀ bracket_quadratic_form_le (by split_ifs <;> simp)
    by_cases z : φ.det = 0 ∧ tensor_subspace_condition U (M⁻¹ * dist_le_of_rare_residue_error p X)
    · obtain ⟨m, rfl⟩ := d
      rw [ite_eq_left z.1] at eva_104
      have le_one_sub_inv_mul : 6 / (√(p * m : ℕ) * exists_integral_regular_representation φ / p) = 6 * exists_integral_regular_representation φ * (1 / √m) := by
        rw [Nat.cast_mul, sqrt_mul (by positivity), eva_104, show exists_integral_regular_representation φ ^ 4 = (exists_integral_regular_representation φ ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
        field_simp
      have iterate_two_pow_le_ack : 0 ≤ 6 * exists_integral_regular_representation φ * (1 / √m) := by positivity
      rw [ite_eq_left z.2, le_one_sub_inv_mul] at k
      by_cases d : p ∣ m
      · have m0 := Nat.pos_of_mul_pos_left n0
        have : 6 * exists_integral_regular_representation φ * (1 / √m) ≤ 6 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          gcongr
          refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd m0 d)))
          rw [eva_104]; exact pow_le_pow_right₀ bracket_quadratic_form_le (by simp)
        exact ⟨true, 0, by split_ifs at k <;> simp <;> linarith, fun z => absurd rfl z⟩
      · exact ⟨false, m, by split_ifs at k <;> linarith, fun _ => ⟨X, pr, h, d, by simpa using hn, z.1, h2 z.1 _ z.2⟩⟩
    · refine ⟨true, 0, ?_, fun z => absurd rfl z⟩
      split_ifs at k with x y y <;> simp <;> first | linarith | (rw [a2 fun w => z ⟨w, y⟩] at k; linarith)
  · by_cases z : NormalizedWeightCoordinates φ (M⁻¹ * dist_le_of_rare_residue_error p X)
    · refine ⟨true, n, ?_, fun _ => ⟨X, pr, h, d, hn, z⟩⟩
      have iterate_ack_le_higher_ack : tensor_subspace_condition U (M⁻¹ * dist_le_of_rare_residue_error p X) → φ.det ≠ 0 := fun y w => d (dt.1 (by
        obtain ⟨c, e⟩ := h2 w _ y
        rw [e, det_smul, w, mul_zero]))
      split_ifs at k with x y y <;> first | linarith | (rw [a2 (iterate_ack_le_higher_ack y)] at k; linarith)
    · have := not_or.1 (mt (h1 _ (mt dt.1 d)) z)
      rw [ite_eq_right this.1, ite_eq_right this.2] at k
      exact ⟨true, 0, by simp; linarith, fun z => absurd rfl z⟩

theorem valuation_control_of_series_evaluation {X : matrix_degree_condition_1} {e m : ℕ} (h : X.det = p ^ e * m) (d : ¬p ∣ m) : coefficient_bound_of_algebraic_independence p X = m := by
  rw [coefficient_bound_of_algebraic_independence, h, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.ordCompl_self_pow_mul _ _ Fact.out, Nat.factorization_eq_zero_of_not_dvd d, pow_zero, Nat.div_one]

theorem modular_conjugate_matrix_comparison (n : φ ≠ 0) (t : φ.trace = 0) {τ s s' : ℍ} (c : WithoutComplexMultiplication_1 τ) (ce : admissible_field_set p τ) {σ σ' : ℂ ≃+* ℂ}
    (e : σ (modular_discriminant τ) = modular_discriminant s) (e' : σ' (modular_discriminant τ) = modular_discriminant s') {M M' : residue_ring_mod_nat p} (hM : IsUnit M.det) (hM' : IsUnit M'.det)
    {X X' : matrix_degree_condition_1} {b m} (pr : satisfies_hypersurface_equations X) (integral_realization : satisfies_hypersurface_equations X') (h : PrescribedLocalFactors X τ s) (h' : PrescribedLocalFactors X' τ s') (a : GermExpressionBound φ M b X m)
    (a' : GermExpressionBound φ M' b X' m) : modular_discriminant s = modular_discriminant s' ∧ (s = s' → NormalizedWeightCoordinates φ (M⁻¹ * M')) := by
  have cm := prescribed_local_factors_mul_1 h' (off_diag_pair_le_neg_one h)
  have p0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨W, k, hW, det_scaled_evaluation_matrix, d, d'⟩ : ∃ (W : matrix_degree_condition_1) (k : ℕ), PrescribedLocalFactors W s s' ∧ W.det = m ^ 2 ∧ X.det = p ^ k * m ∧
      X'.det = p ^ k * m := by
    cases b
    · have z : ∀ {M : residue_ring_mod_nat p} {X}, IsUnit M.det → GermExpressionBound φ M false X m → dist_le_of_rare_residue_error p X * φ = 0 := fun {M X} hM ⟨_, _, d, c, e⟩ => by
        have : φ * φ = 0 := by
          rw [trace_fin_two] at t
          rw [det_fin_two] at d
          simp only [exists_uniform_residue_bound, mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
          grind
        rw [← mul_nonsing_inv_cancel_left M (dist_le_of_rare_residue_error p X) hM, e, Matrix.mul_assoc, Matrix.smul_mul, this]; simp
      obtain ⟨W, tez_100, -, twm_100⟩ := D.exists_factor_cyclic_quotient (l := p) cm (by rw [reduce_prime_pow_mul, residue_transform_adjugate]; exact D.sta_101 n (z hM' a') (z hM a))
      refine ⟨W, 1, tez_100, mul_left_cancel₀ (pow_ne_zero 2 p0) ?_, by simpa using a.2.1, by simpa using a'.2.1⟩
      rw [← twm_100, det_mul, D.det_adjugate_eq_det, a.2.1, a'.2.1]; ring
    · exact ⟨_, 0, cm, by rw [det_mul, D.det_adjugate_eq_det, a.2.1, a'.2.1, sq], by simpa using a.2.1, by simpa using a'.2.1⟩
  constructor
  · obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := D.exists_hypersurface_with_local_factors hW
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le determinant_product_equations_of_fintype.1.le
    have exists_monic_division_degree_bound := D.det_dvd_delta (D.without_cm_of_prescribed_local_factors_1 c h) map_zeta_ratio_inv_action determinant_product_equations_of_fintype hW
    rw [hz, det_scaled_evaluation_matrix] at exists_monic_division_degree_bound
    have := (ce ![s, τ, s'] _ _ _ (fun i => by fin_cases i; exacts [⟨σ, e⟩, ⟨.refl _, rfl⟩, ⟨σ', e'⟩]) (D.hypersurface_adjugate pr) integral_realization map_zeta_ratio_inv_action
      (off_diag_pair_le_neg_one h) h' determinant_product_equations_of_fintype).2
    rw [valuation_control_of_series_evaluation (D.det_adjugate_eq_det.trans d) a.1, valuation_control_of_series_evaluation d' a.1, valuation_control_of_series_evaluation (e := 0) (m := z) (by simpa using hz) fun x =>
      a.1 ((Fact.out : p.Prime).dvd_of_dvd_pow (x.trans (by exact_mod_cast exists_monic_division_degree_bound))), Nat.gcd_self, ← sq,
      mul_eq_right₀ (pow_ne_zero _ fun x => a.1 (by simp [x]))] at this
    exact D.j_invariant_eq_lambda determinant_product_equations_of_fintype (by rw [hz, this]; rfl)
  · rintro rfl
    have sg : dist_le_of_rare_residue_error p X' = dist_le_of_rare_residue_error p X ∨ dist_le_of_rare_residue_error p X' = -dist_le_of_rare_residue_error p X := (D.adjoint_compatibility_of_pos_def c pr h h' (d'.trans d.symm)).imp (congrArg _)
      fun x => by rw [x]; ext; simp
    cases b
    · obtain ⟨-, -, -, x, ex⟩ := a
      obtain ⟨-, -, -, y, specialize_coefficients⟩ := a'
      have specialize_coefficients : dist_le_of_rare_residue_error p X' = y • (M' * φ) := by rw [← Matrix.mul_smul, ← specialize_coefficients, mul_nonsing_inv_cancel_left _ _ hM']
      have frame_residual : y ≠ 0 := fun z => D.reduced_periods_ne_zero integral_realization (by rw [specialize_coefficients, z, zero_smul])
      have exists_continuous_polynomial_divided_difference : (M⁻¹ * M').det ≠ 0 := by rw [det_mul]; exact ((isUnit_nonsing_inv_det M hM).mul hM').ne_zero
      have : M⁻¹ * M' * φ = y⁻¹ • (M⁻¹ * dist_le_of_rare_residue_error p X') := by rw [specialize_coefficients, Matrix.mul_smul, inv_smul_smul₀ frame_residual, Matrix.mul_assoc]
      rcases sg with z | z
      · exact normalized_weights_of_eigenvector t exists_continuous_polynomial_divided_difference (by rw [this, z, ex, smul_smul])
      · exact normalized_weights_of_eigenvector t exists_continuous_polynomial_divided_difference (by rw [this, z, Matrix.mul_neg, ex, ← _root_.neg_smul, smul_smul])
    · have u : IsUnit (dist_le_of_rare_residue_error p X').det := by
        rw [det_approx_eq, a'.2.1, Int.cast_natCast]; exact Ne.isUnit (mt (ZMod.natCast_eq_zero_iff _ _).1 a.1)
      have := factorial_exp_bound_prod (show NormalizedWeightCoordinates φ (M⁻¹ * dist_le_of_rare_residue_error p X') from sg.elim (fun z => z ▸ a.2.2) fun z => by
        rw [z, Matrix.mul_neg]; exact coefficient_complexity_neg a.2.2)
        (normalized_weight_coordinates_inv n (by rw [det_mul]; exact (isUnit_nonsing_inv_det _ hM').mul u) a'.2.2)
      rwa [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hM', Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u] at this

theorem correspondence_matrix_eq_or_neg (hC : FilteredMatrixExpansion) (hI : elliptic_descent_condition) {σ : ℂ ≃+* ℂ} {P P' Q Q' : DifferentialGeneratingSystem} {M M' : residue_ring_mod_nat p} (c : WithoutComplexMultiplication_1 P.τ)
    (a : Bou_100 σ P P' p M) (b : Bou_100 σ Q Q' p M') (e : Q.τ = P.τ) (e' : Q'.τ = P'.τ) : M' = M ∨ M' = -M := by
  obtain ⟨X, x1, deformed_anticommutator, -, x⟩ := hI σ P Q P' Q' 1 c (e ▸ D.local_projective_coordinates_single _) (D.map_modular_discriminant a) (D.map_modular_discriminant b)
  have x := x p M M' (Fact.out : p.Prime).one_lt a b
  rcases D.adjoint_compatibility_of_pos_def (D.discriminant_conjugation_preserves_non_cm hC c (D.map_modular_discriminant a)) (D.hypersurface_equations_of_squarefree_det (by simp)) (D.local_projective_coordinates_single _) (e' ▸ x1) deformed_anticommutator with rfl | rfl
  · exact (show M = M' ∨ M = -M' by simpa [dist_le_of_rare_residue_error] using x).imp Eq.symm fun z => by rw [z, neg_neg]
  · rw [show dist_le_of_rare_residue_error p (-1) = -1 by ext; simp [one_apply]] at x
    simpa [dist_le_of_rare_residue_error, eq_comm, or_comm] using x

end
end PrimeValuations.I
