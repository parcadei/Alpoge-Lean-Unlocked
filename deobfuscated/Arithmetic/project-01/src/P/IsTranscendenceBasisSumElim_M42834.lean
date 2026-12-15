import P.ExistsUniformAdjointResidualBound_M47487

noncomputable section
open Complex Polynomial
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace coordinate_algebra_intermediate_integrality
section
variable {A : Type} [Ring A] [Algebra ℂ A] {x y z : A}
def analytic_on_complex_ball (x y : A) : Prop := x * y + y * x = 0
omit [Algebra ℂ A] in
theorem analytic_on_complex_ball.symm (h : analytic_on_complex_ball x y) : analytic_on_complex_ball y x := (add_comm _ _).trans h
theorem analytic_on_complex_ball.scaled_ratio_mem_valuation_subring (h : analytic_on_complex_ball x z) (k : analytic_on_complex_ball y z) (c d : ℂ) : analytic_on_complex_ball (c • (x + d • y)) z ∧ analytic_on_complex_ball (c • (x - d • y)) z := by
  unfold analytic_on_complex_ball at *
  constructor <;> simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left k] <;> module
omit [Algebra ℂ A] in
theorem analytic_on_complex_ball.adjoint_commutator_estimate (h : analytic_on_complex_ball x z) (k : analytic_on_complex_ball y z) : Commute (x * y) z := by
  rw [Commute, SemiconjBy, mul_assoc, eq_neg_of_add_eq_zero_left k, mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]
theorem analytic_on_complex_ball.sq_le_sum_norm_pow_sq (h : analytic_on_complex_ball x x) : x * x = 0 := (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1 ((two_smul ℂ _).trans h)
end
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {u : V} {v : ℕ → ℂ}
theorem analytic_on_complex_ball.exists_ball_eventually_regular {x y : V →L[ℂ] V} (h : analytic_on_complex_ball x y) (u : V) : x (y u) = -y (x u) := eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h u)
theorem aeval_option_map_of_fixed {T : V →L[ℂ] V} {μ : ℂ} (h : T u = μ • u) (p : ℂ[X]) : aeval T p u = p.eval μ • u := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q a b => simp [a, b, add_smul]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp, h, map_smul, e, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem exists_base_coordinates_of_galois_stable_line (wed_100 : ∀ j, v j = n - 2 * j) {T : V →L[ℂ] V} {k : ℕ} (l : k ≤ n) (h : T u = v k • u) : aeval T (Lagrange.basis (Finset.range (n + 1)) v k) u = u := by
  rw [aeval_option_map_of_fixed h, Lagrange.eval_basis_self (fun a _ b _ e => by simpa [wed_100] using e) (Finset.mem_range_succ_iff.2 l), one_smul]
theorem exists_approx_of_decomposition_invariant {P : Fin n → V →L[ℂ] V} (i : ∀ j, P j * P j = P j) (c : ∀ j k, Commute (P j) (P k)) {F : V →L[ℂ] V} (h : ∀ u, (∀ j, P j u = u ∨ P j u = 0) → F u = 0) : F = 0 := by
  have a : ∀ (s : Finset (Fin n)) u, (∀ j ∉ s, P j u = u ∨ P j u = 0) → F u = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun u q => h u fun j => q j (by simp)
    | insert a s _ ih =>
      intro u q
      have e : ∀ j, P j (P a u) = P a (P j u) := fun j => DFunLike.congr_fun (c j a) u
      have f : P a (P a u) = P a u := DFunLike.congr_fun (i a) u
      rw [← add_sub_cancel (P a u) u, map_add, ih, ih, add_zero] <;> intro j m <;> rcases eq_or_ne j a with rfl | t
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
  exact ContinuousLinearMap.ext fun u => a Finset.univ u (by simp)
theorem operator_relations_of_anticommutation (wed_100 : ∀ j, v j = n - 2 * j) {c d : Fin n → V →L[ℂ] V} (cc : ∀ j k, analytic_on_complex_ball (c j) (c k)) (exists_continuous_polynomial_divided_difference : ∀ j k, analytic_on_complex_ball (d j) (d k)) (cd : ∀ j k, j ≠ k → analytic_on_complex_ball (c j) (d k)) (one : ∀ j, c j * d j + d j * c j = 1)
    {T : V →L[ℂ] V} (hT : ∀ u, T u = (n : ℂ) • u - (2 : ℂ) • ∑ j, c j (d j u)) :
    aeval T (Lagrange.nodal (Finset.range (n + 1)) v) = 0 ∧ ∀ u, aeval T (Lagrange.basis (Finset.range (n + 1)) v 0) u = u ↔ ∀ j, d j u = 0 := by
  classical
  have e : ∀ j, d j * (c j * d j) = d j := fun j => by rw [← mul_assoc, eq_sub_of_add_eq' (one j), sub_mul, one_mul, mul_assoc, (exists_continuous_polynomial_divided_difference j j).sq_le_sum_norm_pow_sq, mul_zero, sub_zero]
  have k := fun F => exists_approx_of_decomposition_invariant (F := F) (P := fun j => c j * d j) (fun j => by rw [mul_assoc, e]) fun j k => (eq_or_ne j k).elim (fun e => e ▸ .refl _) fun t =>
    ((cc j k).adjoint_commutator_estimate (cd k j t.symm).symm).mul_right ((cd j k t).adjoint_commutator_estimate (exists_continuous_polynomial_divided_difference j k))
  have g : ∀ u, (∀ j, c j (d j u) = u ∨ c j (d j u) = 0) → ∃ m ≤ n, T u = v m • u ∧ (m = 0 → ∀ j, d j u = 0) := fun u q =>
    ⟨(Finset.univ.filter fun j => c j (d j u) ≠ 0).card, (Finset.card_filter_le _ _).trans (by simp), by
      rw [hT, ← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun j m => (q j).resolve_right (Finset.mem_filter.1 m).2, Finset.sum_const, wed_100, sub_smul, mul_smul,
        Nat.cast_smul_eq_nsmul ℂ (Finset.card _)], fun z j => (DFunLike.congr_fun (e j) u).symm.trans (by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, not_not.1 (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 z) (Finset.mem_univ j)), map_zero])⟩
  refine ⟨k _ fun u q => ?_, fun u => ⟨fun h j => ?_, fun h => exists_base_coordinates_of_galois_stable_line wed_100 n.zero_le (by simp [hT, h, wed_100])⟩⟩
  · obtain ⟨m, l, a, -⟩ := g u q
    rw [aeval_option_map_of_fixed a, Lagrange.eval_nodal_at_node (Finset.mem_range_succ_iff.2 l), zero_smul]
  rw [← h]
  refine DFunLike.congr_fun (k (d j * aeval T (Lagrange.basis (Finset.range (n + 1)) v 0)) fun u q => ?_) u
  obtain ⟨m, l, a, b⟩ := g u q
  rw [mul_apply_eq_comp, aeval_option_map_of_fixed a, map_smul]
  rcases eq_or_ne 0 m with z | z
  · rw [b z.symm, smul_zero]
  · rw [Lagrange.eval_basis_of_ne z (Finset.mem_range_succ_iff.2 l), zero_smul]
theorem wt {T Y : V →L[ℂ] V} {c : ℂ} (h : T * Y - Y * T = c • Y) (u : V) : T (Y u) = Y (T u) + c • Y u := eq_add_of_sub_eq' (DFunLike.congr_fun h u)
theorem is_transcendence_basis_sum_elim {Y : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (h : ∀ k, Y (Pi.single k 1) = 0 ∧ Y (I • Pi.single k 1) = 0) : Y = 0 := ContinuousLinearMap.ext fun w => by
  have e : w = ∑ k, ((w k).re • (Pi.single k 1 : (Fin n → ℂ)) + (w k).im • I • (Pi.single k 1 : (Fin n → ℂ))) := funext fun j => by simp [Pi.single_apply, Finset.sum_add_distrib]
  rw [e]
  simp only [map_sum, map_add, map_smul, h, smul_zero, add_zero, Finset.sum_const_zero, zero_apply]
end coordinate_algebra_intermediate_integrality
theorem coordinate_algebra_intermediate_integrality.antilinear_part_apply_1 {n : ℕ} (Y : E n →L[ℝ] E n) (w : E n) : dist_le_of_approximates_linear Y (I • w) = -I • dist_le_of_approximates_linear Y w := by
  ext j
  simp [dist_le_of_approximates_linear, coordinate_relation_set, smul_smul]
  linear_combination (2⁻¹ * Y (I • w) j) * I_mul_I
open coordinate_algebra_intermediate_integrality

theorem power_class_transfer_of_smooth : height_data_analytic_differential_condition → adjoint_commutator_identity → PowerClassTransfer := by
  intro pl dl n V _ _ _ G
  obtain ⟨d1, d2, -, -, -, derivation_six_eq_zero, h_loc_23559, -, h_le_4104, h_loc_17742, h_loc_23538, hypersurface_presentation_fst_snd, h_loc_2434⟩ := dl n V G
  have ii : ∀ w w', analytic_on_complex_ball (G.exists_uniform_adjoint_residual_bound w) (G.exists_uniform_adjoint_residual_bound w') ∧ analytic_on_complex_ball (G.translation_operator w) (G.exists_uniform_adjoint_residual_bound w') ∧ analytic_on_complex_ball (G.translation_operator w) (G.translation_operator w') := fun w w' =>
    have p := fun X => analytic_on_complex_ball.scaled_ratio_mem_valuation_subring (G.ii w' X) (G.ii (I • w') X) (1 / 2) I
    ⟨(analytic_on_complex_ball.scaled_ratio_mem_valuation_subring (p w).2.symm (p _).2.symm _ _).2, (analytic_on_complex_ball.scaled_ratio_mem_valuation_subring (p w).2.symm (p _).2.symm _ _).1, (analytic_on_complex_ball.scaled_ratio_mem_valuation_subring (p w).1.symm (p _).1.symm _ _).1⟩
  have directional_valuation_bounds : ∀ j w, G.a j * G.exists_uniform_adjoint_residual_bound w + G.exists_uniform_adjoint_residual_bound w * G.a j = w j • 1 := fun j w => (d1 _ w).1.trans (congrArg (· • 1) (by
    show 1 / 2 * (w j - I * (I * w j)) = w j
    linear_combination (-1 / 2 * w j) * I_mul_I))
  have map_polynomial_family_comp : ∀ j k, G.b j * G.b' k + G.b' k * G.b j = (Pi.single k 1 : E n) j • 1 := fun j k => (d1 _ _).2.1.trans (congrArg (· • 1) (by
    by_cases e : j = k <;> simp [exists_alg_equiv_of_fixed_values, derivation_eq_on_transcendence_basis, e]
    norm_num))
  have norm_bound_operator_action : ∀ j k, analytic_on_complex_ball (G.a j) (G.b' k) := fun j k => (d1 _ _).2.1.trans (by
    by_cases e : j = k <;> simp [derivation_eq_on_transcendence_basis, e])
  have a1 : ∀ j, G.a' j * G.a j + G.a j * G.a' j = 1 := fun j => (add_comm _ _).trans ((directional_valuation_bounds j _).trans (by simp))
  have t2 : ∀ u, (G.N + G.h) u = (n : ℂ) • u - (2 : ℂ) • ∑ j, G.a' j (G.a j u) := fun u => by
    simp [ExteriorOperatorData.N, ExteriorOperatorData.h, eq_sub_of_add_eq' (a1 _), Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
    abel
  obtain ⟨g1, lift_compatibility_of_intertwining⟩ := operator_relations_of_anticommutation (v := prime_ideal_extension_step n) (fun _ => rfl) (c := G.b) (d := G.b') (T := G.N - G.h) (fun _ _ => G.eval_product_coeff_relation _ _) (fun _ _ => (ii _ _).2.2) (fun j k t => (map_polynomial_family_comp j k).trans (by simp [t]))
    (fun j => (map_polynomial_family_comp j j).trans (by simp)) fun u => by
      simp [ExteriorOperatorData.N, ExteriorOperatorData.h, Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
      abel
  obtain ⟨g2, level_subgroup_of_matrix_and_polynomial⟩ := operator_relations_of_anticommutation (v := prime_ideal_extension_step n) (fun _ => rfl) (c := G.a') (d := G.a) (fun _ _ => (ii _ _).1) (fun _ _ => G.eval_product_coeff_relation _ _) (fun j k t => analytic_on_complex_ball.symm ((directional_valuation_bounds k _).trans (by simp [t.symm]))) a1 t2
  have definable_chart_fiber_condition : G.q G.top G.top = 1 := G.q_top_top
  have determinant_bounds_of_local_subgroups : ∀ w j, G.a j (G.exists_uniform_adjoint_residual_bound w G.top) = w j • G.top := fun w j => by simpa [(h_loc_23538 j).1] using DFunLike.congr_fun (directional_valuation_bounds j w) G.top
  refine ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, fun u h p => ?_, fun w j => ⟨determinant_bounds_of_local_subgroups w j, ((ii _ w).2.1.exists_ball_eventually_regular _).trans (by rw [show G.translation_operator _ G.top = 0 from (h_loc_23538 j).2, map_zero, neg_zero])⟩, fun Y => ?_, fun g w => ?_⟩
  · obtain ⟨-, -, -, transpose_mul_form_eq_form_mul, -, -, -, eip_100, -⟩ := (pl _ n _).2.2.1 g2
    have s : (G.N + G.h) (thi_100 n 1 (G.N + G.h) u) = prime_ideal_extension_step n 1 • thi_100 n 1 (G.N + G.h) u := DFunLike.congr_fun (transpose_mul_form_eq_form_mul 1) u
    rw [p, t2, prime_ideal_extension_step, sub_smul, Nat.cast_one, mul_one, sub_right_inj, smul_right_inj two_ne_zero] at s
    rw [(d1 0 _).2.2.2, sum_apply]
    refine s.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    have w : DifferentialHeightData (G.N + G.h) (G.a j) 2 := by
      rw [DifferentialHeightData, add_mul, mul_add, add_sub_add_comm, (h_loc_23559 j).1, (h_loc_23559 j).2.2.2.2.1, ← add_smul, one_add_one_eq_two]
    have f : G.a j (thi_100 n 1 (G.N + G.h) u) = thi_100 n 0 (G.N + G.h) (G.a j u) := DFunLike.congr_fun ((eip_100 _ w).2.1 0) u
    rw [p] at f
    obtain ⟨c, e⟩ := hypersurface_presentation_fst_snd (G.a j u) fun k => ⟨(level_subgroup_of_matrix_and_polynomial _).1 f.symm k, by rw [(norm_bound_operator_action j k).symm.exists_ball_eventually_regular, h, map_zero, neg_zero]⟩
    simp [e, definable_chart_fiber_condition]
  · have k : G.translated_coordinate_estimate Y G.top = ∑ j, G.e (derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear Y) (G.a' j G.top) := sum_apply _ _ _
    have theta_valuation_criterion : ∀ ξ, DifferentialHeightData G.h (G.e ξ) 1 := fun ξ => by
      rw [DifferentialHeightData, derivation_six_eq_zero, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_sub_sub_cancel_right, d2, one_smul, ContinuousLinearMap.comp_id]
    have h0 : G.h (G.translated_coordinate_estimate Y G.top) = 0 := by
      rw [k, map_sum]
      exact Finset.sum_eq_zero fun j _ => by simp [wt (theta_valuation_criterion _), wt (h_loc_23559 j).2.2.2.2.2.2.1, h_loc_17742]
    have n1 : G.N (G.translated_coordinate_estimate Y G.top) = prime_ideal_extension_step n 1 • G.translated_coordinate_estimate Y G.top := by rw [wt (h_loc_2434 Y).1, h_le_4104, map_smul, ← add_smul, prime_ideal_extension_step, Nat.cast_one, mul_one, sub_eq_add_neg]
    refine and_assoc.1 ⟨?_, fun z => is_transcendence_basis_sum_elim fun l => ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | n0
      · simp [k]
      · exact ⟨exists_base_coordinates_of_galois_stable_line (v := prime_ideal_extension_step n) (fun _ => rfl) n0 (by simp [h0, n1]), exists_base_coordinates_of_galois_stable_line (v := prime_ideal_extension_step n) (fun _ => rfl) n0 (by simp [h0, n1])⟩
    suffices e : dist_le_of_approximates_linear Y (Pi.single l 1) = 0 from ⟨e, by rw [antilinear_part_apply_1, e, smul_zero]⟩
    ext j
    have e : G.e (derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear Y) G.top = 0 := by
      have := congrArg (G.a j) (k.symm.trans z)
      simpa [analytic_on_complex_ball.exists_ball_eventually_regular (x := G.a j) (G.eval_product_coeff_relation _ _), ExteriorOperatorData.a', determinant_bounds_of_local_subgroups, Pi.single_apply, apply_ite (G.e _)] using this
    have f := congrArg (G.q G.top) (DFunLike.congr_fun (d1 (derivation_eq_on_transcendence_basis j ∘L dist_le_of_approximates_linear Y) (Pi.single l 1)).2.1 G.top)
    rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, e, show G.translation_operator _ G.top = 0 from (h_loc_23538 l).2] at f
    simp only [map_zero, add_zero, smul_apply, one_apply_eq_self, map_smul, definable_chart_fiber_condition, smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, antilinear_part_apply_1] at f
    replace f : 0 = 1 / 2 * (dist_le_of_approximates_linear Y (Pi.single l 1) j + I * (-I * dist_le_of_approximates_linear Y (Pi.single l 1) j)) := f
    show dist_le_of_approximates_linear Y (Pi.single l 1) j = 0
    linear_combination -f + (1 / 2 * dist_le_of_approximates_linear Y (Pi.single l 1) j) * I_mul_I
  have e : ∀ j k, G.a j (G.b k (G.exists_uniform_adjoint_residual_bound w G.top)) = -(w j • G.b k G.top) := fun j k => by rw [analytic_on_complex_ball.exists_ball_eventually_regular (x := G.a j) (y := G.b k) (G.eval_product_coeff_relation _ _), determinant_bounds_of_local_subgroups, map_smul]
  simp only [ExteriorOperatorData.L, smul_apply, sum_apply, mul_apply_eq_comp, e, smul_neg, Finset.sum_neg_distrib, neg_smul,
    Finset.sum_smul, smul_smul, mul_comm (w _)]
  rw [Finset.sum_comm]
end ProjectiveVarieties_1.centralizes_rational_vector
