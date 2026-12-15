import P.ConjugateAdCubeEqSelf_M42217
import P.ExistsQuarticDuplicationMatrix_M21805
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights_1.P.TorsionMatrices
open Matrix TorsionPoints_1 TorsionPoints_1.P.ExtendedDifferentialHypotheses
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system)
open Fintype (card)

theorem trace_conjugation_invariant {ι : Type} [Fintype ι] {g g' b E F : Matrix ι ι ℤ} (h : g * F * gᵀ = F) (h' : g'ᵀ * E * g' = E) :
    (F * ((g' * b * g)ᵀ * E * (g' * b * g))).trace = (F * (bᵀ * E * b)).trace := by
  have : F * ((g' * b * g)ᵀ * E * (g' * b * g)) = F * gᵀ * (bᵀ * (g'ᵀ * E * g') * b) * g := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [this, h', trace_mul_cycle, ← Matrix.mul_assoc g, h]

theorem conj {A : Type} [Monoid A] {g g' b j j' : A} (e1 : g * j = j' * g) (e2 : g' * j' = j * g') (c : b * j' = j' * b) :
    g' * b * g * j = j * (g' * b * g) := by
  rw [mul_assoc, e1, ← mul_assoc, mul_assoc g', c, ← mul_assoc, e2]
  simp only [mul_assoc]

theorem gen (absolute_value_extension_of_valuation_reduction : absolute_value_extension_condition_4) (associated_subspace_eq_span_orbit : finite_index_condition) (proj_comp_smul_add : modular_matrix_condition_3) (residue_matrix_condition_holds : modular_residue_matrix_condition) (adj : residue_ring_matrix_condition) (num : finite_fiber_closure) {h R : ℕ} {k : SiegelGeometry.finite_place_chordal_distance_properties.Equ_100} {W : WittCoordinateLift h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (exists_invariant_of_bounded_degree : Over k W) (a : upper_half_plane_relation h ℤ) (ha : local_parameter ℝ a * -complex_of_rooted_direction_system W = -complex_of_rooted_direction_system W * local_parameter ℝ a) :
    a ∈ AddSubgroup.closure {b : upper_half_plane_relation h ℤ | local_parameter ℝ b * -complex_of_rooted_direction_system W = -complex_of_rooted_direction_system W * local_parameter ℝ b ∧
      (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)).trace ≤ exists_uniform_valuation_bound_of_is_algebraic 99 R (Module.finrank ℚ k)} := by
  obtain ⟨γ, 𝔥, red, adm, cont_diff_at_smul_fderiv_apply⟩ := absolute_value_extension_of_valuation_reduction h R k W sc fd exists_invariant_of_bounded_degree
  obtain ⟨exi_138, sc⟩ := sc
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have core : Core (SiegelGeometry.arithmeticAction_1 γ.1 W) _ := ⟨red, associated_subspace_eq_span_orbit h R _ _ 𝔥 exi_138 hR adm cont_diff_at_smul_fderiv_apply⟩
  obtain ⟨hact, commuting_matrix_polynomial_relation, -, hα⟩ := SiegelGeometry.nondegenerate_matrix_conditions_hold h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : local_parameter ℝ (γ⁻¹).1 * local_parameter ℝ γ.1 = 1 := by rw [← local_parameter_mul, h1, P.witt_matrix_condition.local_parameter_one_1]
  have hcx : complex_of_rooted_direction_system (SiegelGeometry.arithmeticAction_1 γ.1 W) = local_parameter ℝ γ.1 * complex_of_rooted_direction_system W * local_parameter ℝ (γ⁻¹).1 := by
    have := ((hα _ (commuting_matrix_polynomial_relation γ).1).2 W exists_invariant_of_bounded_degree.1).2.1
    rw [← hact] at this
    rw [this, P.witt_matrix_condition.to_real_int_matrix, Matrix.inv_eq_left_inv hgi]
  clear red adm cont_diff_at_smul_fderiv_apply hact commuting_matrix_polynomial_relation hα
  generalize SiegelGeometry.arithmeticAction_1 γ.1 W = τ at core hcx
  generalize Module.finrank ℚ k = d at core ⊢
  have e1 : local_parameter ℝ γ.1 * -complex_of_rooted_direction_system W = -complex_of_rooted_direction_system τ * local_parameter ℝ γ.1 := by
    rw [hcx, Matrix.neg_mul, Matrix.mul_assoc, hgi, Matrix.mul_one, Matrix.mul_neg]
  have e2 : local_parameter ℝ (γ⁻¹).1 * -complex_of_rooted_direction_system τ = -complex_of_rooted_direction_system W * local_parameter ℝ (γ⁻¹).1 := by
    rw [hcx, Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc, hgi, Matrix.one_mul, Matrix.neg_mul]
  have m := core.1.1
  have c2 : card (power_series_order_ideal h) = h + h := by simp
  have o : local_parameter ℝ (1 : upper_half_plane_relation h ℤ) * -complex_of_rooted_direction_system τ = -complex_of_rooted_direction_system τ * local_parameter ℝ (1 : upper_half_plane_relation h ℤ) := by rw [P.witt_matrix_condition.local_parameter_one_1, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (proj_comp_smul_add (power_series_order_ideal h) h R _ τ (-complex_of_rooted_direction_system τ) exi_138 hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ m).2 core
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) < SiegelGeometry.N.dist_le_of_rare_residue_error h := Nat.cast_pos.2 (SiegelGeometry.N.residue_error_bound_pos h)
  obtain ⟨c', block_matrix_complexity_bound, c0, determinant_product_equations_of_pos⟩ := SiegelGeometry.polynomial_matrix_criterion_2 h (1 / SiegelGeometry.N.dist_le_of_rare_residue_error h) (one_div_pos.2 tendsto_inv_pow_at_top_zero) R exi_138 (by omega)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have det_102 := (determinant_product_equations_of_pos τ core.1).1
  rw [← coordinate_matrix_block_factorization m] at det_102
  have cont_diff_at_smul_fderiv_apply := residue_matrix_condition_holds (power_series_order_ideal h) (PolynomialMatrix_4.E 2 R) N c' _ _ _ (exi_138.E 2) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 (by omega)) c0 block_matrix_complexity_bound det_102
    (adj Unit (power_series_order_ideal h) (.theta_relations_of_matrix (-complex_of_rooted_direction_system τ)) 1 _ ⊥ (exists_bounded_integral_denominator m)).1 pr
  have frame_residual : exists_uniform_valuation_bound_of_is_algebraic 12 (PolynomialMatrix_4.E 2 R) N ≤ exists_uniform_valuation_bound_of_is_algebraic 19 R d := by
    rw [exists_uniform_valuation_bound_of_is_algebraic, PolynomialMatrix_4.exp_iterate_add]
    exact num.1 14 18 19 R N d exi_138 (by omega) (by omega) (hN.trans (num.1 4 17 18 R _ d exi_138 (by omega) (by omega)
      (num.1 9 16 17 R _ d exi_138 (by omega) (by omega) le_rfl)))
  have mixed_anticommutator_eq_scaled_delta := translated_subobject_le 19 R d
  have h_le_4472 : exists_uniform_valuation_bound_of_is_algebraic 19 R d ^ 7 ≤ exists_uniform_valuation_bound_of_is_algebraic 99 R d := ((num.2.1 0 R _ exi_138).2.2 7 (le_trans (by norm_num) exi_138)).2.1.trans
    (num.1 1 19 99 R _ d exi_138 (by omega) (by omega) le_rfl)
  generalize exists_uniform_valuation_bound_of_is_algebraic 19 R d = Y at frame_residual mixed_anticommutator_eq_scaled_delta h_le_4472
  generalize exists_uniform_valuation_bound_of_is_algebraic 99 R d = Z at h_le_4472 ⊢
  generalize exists_uniform_valuation_bound_of_is_algebraic 12 (PolynomialMatrix_4.E 2 R) N = X at frame_residual cont_diff_at_smul_fderiv_apply
  have AnalyticPolynomials_1 : 1 ≤ Y := le_trans (by norm_num) (le_trans exi_138 mixed_anticommutator_eq_scaled_delta)
  have weierstrass_coordinate_data : card (power_series_order_ideal h) ≤ Y := by omega
  have map_tensor_action_1 := cont_diff_at_smul_fderiv_apply ((P.witt_matrix_condition.stabilizer_trivial_iff_commute (.theta_relations_of_matrix (-complex_of_rooted_direction_system τ)) (γ.1 * a * (γ⁻¹).1)).2 (by rw [local_parameter_mul, local_parameter_mul]; exact conj e2 e1 ha))
  have complex_linear_part_basis : a = (γ⁻¹).1 * (γ.1 * a * (γ⁻¹).1) * γ.1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [complex_linear_part_basis]
  clear complex_linear_part_basis
  generalize γ.1 * a * (γ⁻¹).1 = x at map_tensor_action_1
  induction map_tensor_action_1 using AddSubgroup.closure_induction with
  | mem b hb =>
    refine AddSubgroup.subset_closure ⟨by rw [local_parameter_mul, local_parameter_mul]; exact conj e1 e2 hb.1.1, ?_⟩
    rw [trace_conjugation_invariant (SymplecticGroup.mem_iff.1 γ.2) (by
      rw [Matrix.mul_neg, Matrix.neg_mul, SymplecticGroup.mem_iff'.1 (γ⁻¹).2])]
    have evr_100 : ∀ i l, |b i l| ≤ Y := fun i l => (hb.2 i l).trans (Nat.cast_le.2 frame_residual)
    have blm_100 := abs_triple_matrix_mul_le (p := bᵀ) (fun i l => evr_100 l i) (fun i l => (abs_neg_symplectic_entry_le i l).trans (Nat.one_le_cast.2 AnalyticPolynomials_1)) evr_100 weierstrass_coordinate_data
    have def_100 := finite_span_pow_mul_and_finrank_le (p := J (Fin h) ℤ) (A := 1) (fun i l => by simpa using abs_neg_symplectic_entry_le i l) blm_100 weierstrass_coordinate_data
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => (le_abs_self _).trans (def_100 i i)).trans ?_
    have : card (power_series_order_ideal h) * (Y * (1 * Y ^ 5)) ≤ Z := (Nat.mul_le_mul_right _ weierstrass_coordinate_data).trans ((show _ = Y ^ 7 by ring).trans_le h_le_4472)
    rw [nsmul_eq_mul, Finset.card_univ]
    exact_mod_cast this
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [Matrix.mul_neg, Matrix.neg_mul]; exact neg_mem hx

end CanonicalHeights_1.P.TorsionMatrices
