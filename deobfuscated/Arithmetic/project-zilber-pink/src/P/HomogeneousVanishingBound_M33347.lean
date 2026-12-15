import P.IsTranscendenceBasisSumElim_M65531
import P.PointedExtensionBound_M42888
import P.ExistsGermInOrbit_M56542

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.Z
open finite_scale_index finite_scale_index.Z finite_scale_index.H finite_scale_index.Z.Ari_100 MvPolynomial
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal exists_intermediate_field_with_indep_generators)
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height field_height_constant)
open Module (finrank)
theorem polydisc_prod_vars {κ ι : Type} [Fintype κ] {R : ℕ} (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) (e : ι → κ) {T : Finset ι} (c : T.card ≤ R) :
    ZeroFreePolydisc (A 1 R) (∏ j ∈ T, X (e j) : MvPolynomial κ ℂ) := zero_free_polydisc_mono (AckermannBounds_1.polynomial_bounds_prod n c fun _ _ => AckermannBounds_1.zero_free_polydisc_variable (K.P.exists_rescaled_parameter_bounds b) _) (AckermannBounds_1.special_linear_small_rank b)
theorem prod_frame_representatives_ne_zero {κ α : Type} {θ : α → κ → ℂ} {p c} {T : Finset κ} (t : ∏ j ∈ T, θ p j ≠ 0) (n : θ p c ≠ 0) : ∏ j ∈ T, exists_intermediate_field_with_indep_generators θ c p j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j m => div_ne_zero (Finset.prod_ne_zero_iff.1 t j m) n
theorem frame_product_and_inverse_norm_bound {D : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 T p c} {B : ℝ} (m : T ∈ 𝒯) (n : θ p c ≠ 0)
    (t : ∏ j ∈ T, exists_intermediate_field_with_indep_generators θ c p j ≠ 0) (h : ∀ j, ‖exists_intermediate_field_with_indep_generators θ c p j‖ ≤ B) (h' : ‖(∏ j ∈ T, exists_intermediate_field_with_indep_generators θ c p j)⁻¹‖ ≤ B) :
    1 ≤ B ^ (T.card + 1) * theta_family_height D θ 𝒯 p := by
  have n0 := norm_pos_iff.2 n
  have n1 := n0.trans_le (norm_le_pi_norm _ c)
  have constantZero_1 := (norm_nonneg _).trans h'
  have a : ‖θ p‖ ≤ B * ‖θ p c‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (div_le_iff₀ n0).1 ((norm_div _ _).ge.trans (h j))
  have b : ‖∏ j ∈ T, exists_intermediate_field_with_indep_generators θ c p j‖ ≤ B ^ T.card * ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖ := by
    rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr with j
    rw [exists_intermediate_field_with_indep_generators, norm_div, ← mul_div_assoc, div_le_div_iff₀ n0 n1]
    nlinarith [mul_le_mul_of_nonneg_left a (norm_nonneg (θ p j))]
  rw [← norm_one (α := ℂ), ← inv_mul_cancel₀ t, norm_mul, pow_succ', mul_assoc]
  exact mul_le_mul h' (b.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun T => ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖)
    (fun _ _ => by positivity) m) (by positivity))) (norm_nonneg _) constantZero_1
theorem valuation_specialization {h l r : ℝ} {a b c d : ℕ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (h1 : h ≤ a * l) (h2 : l ≤ (d + 2) ^ b * (r + 1)) (e : a + b + 1 ≤ c) :
    h * d ≤ (d + 2) ^ c * (r + 1) := by
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have a1 : (a : ℝ) ≤ (d + 2) ^ a := by exact_mod_cast (Nat.lt_pow_self (by omega)).le
  have := mul_le_mul ((h1.trans (mul_le_mul_of_nonneg_left h2 a.cast_nonneg)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
    (show (d : ℝ) ≤ d + 2 by linarith) d0 (by positivity)
  exact (this.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) e) (by positivity))
theorem supported_monomial_degree_bound {x y z G : ℕ} (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + 1 ≤ A 1 G ∧ x * y ≤ A 1 G ∧ x + (y + 1) * (z * z) ≤ A 1 G :=
  ⟨eventually_cubic_difference_relation (by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]), eventually_cubic_difference_relation (by nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]),
    eventually_cubic_difference_relation (by nlinarith [Nat.mul_le_mul c c, Nat.mul_le_mul b (Nat.mul_le_mul c c)])⟩
theorem bivariate_specialization_bound {F : ℕ → ℕ} (g : GradedFractionGenerators F) {R i : ℕ} (h : i ≤ 2 ^ R) : F^[25] ((F^[60])^[i] (F^[9] R)) ≤ derivation_finset_prod (mem_succ_of_bounded_iteration F) R := by
  have : 2 ^ R ≤ mem_succ_of_bounded_iteration F R := (exists_uniform_valuation_bound_of_is_algebraic (by omega) (by omega)).trans ((graded_bound_le_iterate g (by omega) R).trans (map_mul_eq_trace_mul (j := 1) g (by omega) R))
  have := @Nat.one_le_two_pow R
  rw [derivation_finset_prod, ← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  exact (map_mul_eq_trace_mul g (by omega) R).trans_eq (congrFun (Function.iterate_mul F 99 _) R)
attribute [local irreducible] A
theorem hom_100 (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) (map_ring_bifiltration_exp_mul_exp : MatrixSubmoduleGeometry.binary_cubic_value_1) : theta_valuation_of_finite_variable_family := by
  intro exists_generators_and_derivations absolute_value_condition_of_chordal frobenius_semilinear_generation prime_power_move_estimate exists_uniform_lattice_bound_1 analytic_invariant_function_property plus valuation_condition_of_domain_vector finite_valuation_condition_holds D C c F R g reduction_lifts_iff_dvd_sub
  classical
  refine ⟨_, le_rfl, fun y k _ r hi hr => ?_⟩
  obtain ⟨h_loc_15100, sz, -⟩ := reduction_lifts_iff_dvd_sub.sz
  obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((def_100 C).model.ne y hi.1)
  obtain ⟨i, hi', s, I, η, pre, summand_witt_lift, ind⟩ := exists_generators_and_derivations _ (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ y) F^[60] (F^[9] R) (scale_estimate_of_bounds h_loc_15100 (map_mul_eq_trace_mul g (Nat.zero_le 9) R))
    (fun j => IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hi.2.2.2 j c₁⟩ : k)))
    fun n => (graded_bound_le_iterate g (by omega) n).trans (map_mul_eq_trace_mul (j := 1) g (by omega) n)
  have nat_matrix_to_real : Fintype.card (Fin (C.r 3)) ≤ R := (Fintype.card_fin _).trans_le (le_add_self.trans sz)
  have fin := bivariate_specialization_bound g (hi'.trans (Nat.pow_le_pow_right two_pos nat_matrix_to_real))
  have h_le_1976 : F^[9] R ≤ (F^[60])^[i] (F^[9] R) := Function.id_le_iterate_of_id_le (map_mul_eq_trace_mul g (Nat.zero_le 60)) i _
  rw [Function.iterate_succ_apply'] at ind
  generalize (F^[60])^[i] (F^[9] R) = Y at pre ind fin h_le_1976
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, F^[j] Y = G j := ⟨_, fun _ => rfl⟩
  have up : ∀ {i j}, i ≤ j → G i ≤ G j := fun h => by rw [← hG, ← hG]; exact map_mul_eq_trace_mul g h Y
  have st : ∀ t {k} j {l}, k ≤ 9 * t → t + j ≤ l → A k (G j) ≤ G l := fun t k j l h h' =>
    le_trans (by rw [← hG, ← hG]; exact graded_fraction_bound_1 g t j Y h) (up h')
  have pol_105 : Y = G 0 := hG 0
  have h_loc_2295 : F^[9] (G 4) = G 13 := by rw [← hG, ← hG]; exact (Function.iterate_add_apply F 9 4 Y).symm
  rw [hG] at ind fin
  rw [pol_105] at pre h_le_1976
  have analytic_relation_polynomials : ∀ j, R ≤ G j := fun j => (map_mul_eq_trace_mul g (Nat.zero_le 9) R).trans (h_le_1976.trans (up j.zero_le))
  have bG := fun j => scale_estimate_of_bounds h_loc_15100 (analytic_relation_polynomials j)
  have cr := fun j => nat_matrix_to_real.trans (analytic_relation_polynomials j)
  obtain ⟨_, _, _, l1, -⟩ := reduction_lifts_iff_dvd_sub.fin 1 one_pos
  have bounded_polynomial_projection := expression_bound_mono (valuation_condition_of_domain_vector D C _ _ _ _ (bG 0) (l1.mono ((g.mono ((supported_monomial_degree_bound le_rfl (Nat.zero_le R) le_rfl).1.trans (graded_bound_le_iterate g (by omega) R))).trans
    ((map_mul_eq_trace_mul (j := 2) g (by omega) R).trans h_le_1976))) c₁).1 (st 1 0 (by omega) le_rfl)
  replace pre := pre.mono (st 1 0 (by omega) le_rfl)
  obtain ⟨p₀, hp₀, n₀, rfl⟩ := bounded_polynomial_projection _ _ _ _ (prime_power_move_estimate s _ η I _ (bG 1) (cr 1) pre _ summand_witt_lift (indep_of_le_1 ind (st 1 1 le_rfl (by omega)))) ⟨y, hi.1, n₁, rfl⟩
  obtain ⟨T, hT, t0⟩ := (def_100 C).model.exists_bounded_eliminant_of_invariant_family p₀ hp₀
  have eq_zero_of_forall_lie_eq_zero := T.card_le_univ.trans nat_matrix_to_real
  obtain ⟨τ, h_le_5033, h_le_3396⟩ := exists_uniform_lattice_bound_1 s _ _ _ _ (bG 2) (Fintype.card_sum.trans_le ((supported_monomial_degree_bound (cr 0) (Nat.zero_le _) le_rfl).1.trans (st 1 0 (by omega) (by omega))))
    ((pre.exi_104 absolute_value_condition_of_chordal (bG 1) (cr 1) (P := fun _ : Unit => ∏ j ∈ T, X j) fun _ => ⟨zero_free_polydisc_mono (polydisc_prod_vars (bG 0) (cr 0) id (eq_zero_of_forall_lie_eq_zero.trans (analytic_relation_polynomials 0)))
      (st 1 0 (by omega) le_rfl), by simpa only [map_prod, eval_X] using prod_frame_representatives_ne_zero t0 n₀⟩).mono (st 1 1 (by omega) le_rfl))
  obtain ⟨p', hp', n', e'⟩ := (K.box_parametrization_principle.uniform_points_of_dehomogenization_2 _ _ _ (bG 1) (cr 1) bounded_polynomial_projection).2.2 τ (fun z a => h_le_5033 z (algebraic_of_dependent_1 a)) _ ⟨p₀, hp₀, n₀, rfl⟩
  have h_mem_1785 : ∏ j ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p' j = τ (∏ j ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p₀ j) := by rw [e', map_prod]; rfl
  have low := frame_product_and_inverse_norm_bound hT n' (h_mem_1785.trans_ne ((map_ne_zero τ).2 (prod_frame_representatives_ne_zero t0 n₀))) (B := A 1 (G 2)) (fun j => by rw [e']; exact h_le_3396 (.inl j)) (by
    rw [h_mem_1785, ← map_inv₀]; simpa only [Sum.elim_inr, map_prod (eval _), eval_X] using h_le_3396 (.inr ()))
  obtain ⟨γ, hγ, cont_diff_at_smul_fderiv_apply⟩ := (reduction_lifts_iff_dvd_sub.con p' hp').2
  have pr := elimination_data_of_arithmetic_action (def_100 C) hγ hp'
  have e1 : polynomial_relation_ideal Alg_100 (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (arithmeticAction_1 γ p')) = polynomial_relation_ideal Alg_100 (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p₀) := by
    rw [show exists_intermediate_field_with_indep_generators (C.θ 3) c₁ (arithmeticAction_1 γ p') = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p' from funext (ratio_eq_of_homogeneous_elimination_1 pr c₁), e', relation_ideal_comp_automorphism τ h_le_5033]
  have x1 : A 1 (G 2) ^ (T.card + 1) * R ≤ G 3 := ((supported_monomial_degree_bound (exists_uniform_valuation_bound_of_is_algebraic (b := A 1 (G 2)) le_self_add (Nat.add_le_add ((eq_zero_of_forall_lie_eq_zero.trans (analytic_relation_polynomials 2)).trans (le_expanded_bound_of_level_le 1 _))
    (by omega))) ((analytic_relation_polynomials 2).trans ((le_expanded_bound_of_level_le 1 _).trans (le_expanded_bound_of_level_le 1 _))) le_rfl).2.1.trans_eq (by rw [scale_add, scale_add])).trans (st 1 2 (by omega) le_rfl)
  obtain ⟨p, hp, p1, e2, M, a, 𝒜, c₀, BranchedFiberData, p0, h_arg_12622⟩ := plus D C c F R g reduction_lifts_iff_dvd_sub _ (rescaled_vector_mem hγ hp') c₁ s (G 3) I ((right_coordinate_ne_zero pr c₁).2 n') (by
    refine le_trans ?_ (Nat.cast_le.2 x1)
    push_cast
    exact (le_mul_of_one_le_left (norm_nonneg _) low).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left cont_diff_at_smul_fderiv_apply (by positivity))))
    (pre.reindex_bounded_family e1).is_transcendence_basis_sum_elim
  replace BranchedFiberData := BranchedFiberData.mono h_le_1976
  replace pre := pre.reindex_bounded_family (e2.trans e1)
  obtain ⟨L, exists_preimage_of_mem_degree_zero⟩ := BranchedFiberData.lv
  have h_loc_1502 := fun x => finite_scale_index.Z.PadicComplexValuation.right_frame_restriction (c₀ := c₀) exists_preimage_of_mem_degree_zero c₁ x
  have even_height_reindex : (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p ∘ I := congrArg (· ∘ I) (h_loc_1502 p)
  have pm : FermionicVacuumRelations (G 2) (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
    rw [FermionicVacuumRelations, even_height_reindex]
    exact ⟨pre.1, fun j => (absolute_value_condition_of_chordal s _ _ I _ (bG 1) (cr 1) pre _ (projector_data_mono ((valuation_condition_of_domain_vector D C _ _ _ _ (bG 0) BranchedFiberData c₁).2 p hp p1 c₀ j)
      (st 1 0 (by omega) le_rfl))).mono (st 1 1 (by omega) le_rfl)⟩
  have z := BranchedFiberData.sz.1
  have scaled_observable_family : Fintype.card (Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3)) ≤ G 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (supported_monomial_degree_bound (by omega) (by omega) (by omega)).2.2.trans (st 1 0 (by omega) le_rfl)
  obtain ⟨T', hT', t1⟩ := (finite_scale_index.Z.PadicComplexValuation.optional_basis_element L C).model.exists_bounded_eliminant_of_invariant_family p hp
  obtain ⟨y', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := pm.ext absolute_value_condition_of_chordal (bG 2) (scaled_observable_family.trans (up (by omega))) (P := fun _ : Unit => ∏ j ∈ T', X (.inl j)) (fun _ =>
    ⟨zero_free_polydisc_mono (polydisc_prod_vars (bG 1) scaled_observable_family _ ((card_finset_fin_le T').trans (le_trans (by omega) (up (Nat.zero_le 1))))) (st 1 1 (by omega) le_rfl), by
      rw [map_prod]; simp only [eval_X]; exact prod_frame_representatives_ne_zero t1 p0⟩) frobenius_semilinear_generation (K.P.exists_rescaled_parameter_bounds (bG 2) (k := 1)) (fun j => .inr (0, c₁, j)) (I' := I) rfl
    (x := exists_intermediate_field_with_indep_generators (C.θ 3) c₁ y) (by rw [h_loc_1502, upper_half_plane_quadruple, e2.trans e1]; exact summand_witt_lift) (indep_of_le_1 ind (st 1 2 (by omega) (by omega)))
  obtain ⟨x, hx, x0, rfl⟩ := (norm_kronecker_eq_mul D C M _ 𝒜 c₀ L p hp p0).1 y' mixed_anticommutator_eq_scaled_delta ⟨T', hT', by simpa only [map_prod, eval_X] using h_le_4472 ()⟩
  have distinguished_value_2 := (h_loc_1502 x).symm.trans y2
  obtain ⟨k', _, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := finite_valuation_condition_holds D C _ M a 𝒜 (bG 20) (BranchedFiberData.mono (up (by omega))) y k r hi hr x hx (homogeneous_elimination_of_weighted_matrix n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun distinguished_value_2 c₁).symm.trans (by rw [exists_intermediate_field_with_indep_generators, u, div_zero])))) (congrFun distinguished_value_2)) c₀
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := by simpa using hr ∅ (by simp)
  obtain ⟨h, Ξ, m, l, e, B, b, h_arg_12622⟩ := h_arg_12622
  have key := analytic_invariant_function_property s _ _ _ _ (bG 13) (scaled_observable_family.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, shifted_commutator_sandwich_eq_zero j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (h_loc_1502 p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (supported_monomial_degree_bound (analytic_relation_polynomials 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq h_loc_2295), h_arg_12622⟩ mixed_anticommutator_eq_scaled_delta (scalar_extension_independent.2 (by
        rw [← y2] at ind; exact indep_of_le_1 ind (st 8 13 (by omega) (by omega)))) fun z a => mul_106 z (is_dependent_over_set_mono a (st 7 13 (by omega) le_rfl))
  exact finite_scale_index.Z.PolynomialExpressionBound.submodule_polynomial_base_change h0 map_ring_bifiltration_exp_mul_exp hi n₁ (by positivity) (valuation_specialization tendsto_inv_pow_at_top_zero ((congrArg complex_vector_height y2).ge.trans key) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    (((supported_monomial_degree_bound (st 8 13 (l := 24) (by omega) (by omega)) (st 4 20 (by omega) le_rfl) le_rfl).1.trans (st 1 24 (by omega) le_rfl)).trans fin))
end PolynomialMethods.Z
