import P.CountableFieldGrowthEstimate_M04983

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.U
open finite_scale_index finite_scale_index.RationalBoxApproximation Matrix Set PolynomialMethods.U.CoordinateComplexityBounds PolynomialMethods.K

theorem standard_index_of_level_three_bound (lv : F.CanonicalHeights_1) (D : IsHypersurfacePresentation) {i : ℕ} (l : 3 ^ (D.n * D.n) ≤ i) : sta_100 D.L D.y₀ (norm_kronecker_eq_mul D.L D.y₀ 3) i := by
  classical
  refine ⟨fun γ g => algebraic_adjoin_of_dimension_gap lv (M := 3) g, Finset.univ.image fun m : Fin D.n × Fin D.n → ZMod 3 => Classical.epsilon fun t : matrix_transformation_group D.n =>
    real_matrix_condition D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = m, Finset.card_image_le.trans (by simpa using l),
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun p => (γ.1 p.1 p.2 : ZMod 3)), ?_⟩⟩
  suffices k : ∀ t : matrix_transformation_group D.n, (real_matrix_condition D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) =
      fun p => (γ.1 p.1 p.2 : ZMod 3)) → t⁻¹ * γ ∈ D.norm_kronecker_eq_mul 3 from k _ (Classical.epsilon_spec (p := fun t : matrix_transformation_group D.n => real_matrix_condition D.L D.y₀ t ∧
        (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = fun p => (γ.1 p.1 p.2 : ZMod 3)) ⟨γ, g, rfl⟩)
  rintro t ⟨a, b⟩
  refine ((lv D 3).1 _).2 ⟨algebraic_adjoin_of_dimension_gap lv (mul_mem (inv_mem (mem_unit_bound_of_transformation lv a)) (mem_unit_bound_of_transformation lv g)), fun i j => ?_⟩
  rw [Units.val_mul, ← t.inv_mul, ← Matrix.mul_sub, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun b (k, j))) _
theorem uniform_genus_bound_mono {n : ℕ} {L : IntegralLieBracket n} {J Γ} {c c' : ℕ → ℕ} (h : uniform_genus_bound L J Γ c) (l : ∀ δ, c δ ≤ c' δ) : uniform_genus_bound L J Γ c' :=
  fun V v => ⟨(h V v).1, fun δ u => let ⟨a, b, d⟩ := (h V v).2 δ u; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z =>
    ⟨z.1.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t.2⟩, z.2⟩⟩⟩
theorem ack_add_le {b t x : ℕ} (h : b ≤ t) (l : x ≤ ack 21 t) : A 1 (x + b) ≤ ack 21 (t + 2) := by
  have := lt_ack_right 21 t
  refine (ack_le_ack (show 6 ≤ 20 by omega) (le_trans ?_ ((ack_mono_left _ (show 2 ≤ 20 by omega)).trans_eq
    (ack_succ_succ 20 t).symm))).trans_eq (ack_succ_succ 20 (t + 1)).symm
  simp only [ack_two]
  change _ ≤ 2 * ack 21 t + 3
  omega
theorem iterate_shift_le_ack {F : ℕ → ℕ} (g : GradedFractionGenerators F) (h : ∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 18 R) {a y : ℕ} (b : ContainsSpecialLinear_1 a) (l : a + 99 ≤ y) (m : ℕ) :
    (fun d => mem_succ_of_bounded_iteration F (d + a))^[m] y ≤ ack 21 (y + m) := by
  induction m with
  | zero => exact (lt_ack_right _ _).le
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := lt_ack_right 21 (y + m)
    obtain ⟨z, e⟩ : ∃ z, ack 21 (y + m) = z + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have b' : ContainsSpecialLinear_1 (z + 1 + a) := b.trans le_add_self
    have k : ∀ j, (product_coordinate_model_of_automorphic_norm g b').arithmetic_function_family_of_intertwining j ≤ ack 19 (z + 1 + a + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
      ((product_coordinate_model_of_automorphic_norm g b').resolution_step_of_smooth j).trans_le ((h _ ((product_coordinate_model_of_automorphic_norm g b').definable_vector_combination j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
    refine (g.mono.iterate 99 (Nat.add_le_add_right (ih.trans_eq e) a)).trans ((k 99).trans (((ack_mono_right 19 (le_trans ?_
      (ack_mono_left z (show 2 ≤ 20 by omega)))).trans_eq (ack_succ_succ 19 z).symm).trans_eq
        ((congrArg (ack 20) e.symm).trans (ack_succ_succ 20 _).symm)))
    simp only [ack_two]
    omega

theorem adjoin_eq_top_of_generators (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (lv : F.CanonicalHeights_1) (sp : special_locus_height_condition) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) : U.rational_witness_intermediate_field_matrix_cond := fun exists_integral_regular_representation trace_sum_mul_of_commute exi_119 reindex_sigma_of_admissible mv F ok scaled_det_eq_of_mem_span n L J Γ s m cont_diff_at_smul_fderiv_apply i => by
  have g := ok.transfer_invariant_valuation_predicate.1.toGradedFractionGenerators
  have b : ContainsSpecialLinear_1 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i := fun i => le_self_add.trans ((product_coordinate_model_of_automorphic_norm g b).up (Nat.zero_le i))
  have exists_bounded_lie_data_of_finite_index : ∀ i, projective_point_field_condition L ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining i) := fun i => ⟨cont_diff_at_smul_fderiv_apply.1.trans (o i), fun a j k => (cont_diff_at_smul_fderiv_apply.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ok.frame_residual n L _ b (exists_bounded_lie_data_of_finite_index 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : IsHypersurfacePresentation, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ derivation_coordinate_eq_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : HeightGrowthBounds D ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := ⟨(product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 1, exists_bounded_lie_data_of_finite_index 1, deriv_eq_sub_base_value⟩
  have l : Ari_100 3 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  obtain ⟨S, N, not_countable_image_ball⟩ := exists_explicit_unit_ratio_bounds ok.dyadic_quadratic_valuation_bound
  have up : ∀ j, F ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) ≤ (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining (2 + j) := fun j => ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth 1).ge.trans (product_coordinate_model_of_automorphic_norm g b).up
  have u0 := fun j => (ok.transfer_invariant_valuation_predicate.1.pair_eq_code_of_equality _).trans (up j)
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := N.nm D 3 _ sd l
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) ((S.C D).r 3) 2 := ⟨n1.trans (u0 0)⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) D.n 0 := ⟨(exists_bounded_lie_data_of_finite_index 0).1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) (A 27 ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 2)) 5 := ⟨specializes_of_normalized_monomials g b 2 3 le_rfl⟩
  have local_congruence_of_intertwining := ((S.C D).base 3 three_pos dvd_rfl).1.model
  obtain ⟨α, a1, a2, a3⟩ := G.exists_theta_orbit_separator (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.transfer_invariant_valuation_predicate D D α 0 3 3 _ sd sd l l a1 (fun _ => dependent_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have dg := differentiable_function_integral_estimate.A.theta_family_bound.mono ((differentiable_function_integral_estimate.A.component_count_le fx local_congruence_of_intertwining (δ := (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 6) (exists_polynomial_relations_of_integral ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 2) (o097893 _ _ _) (o097893 _ _ _) eval_eq_zero_of_mapped_theta_vanishing finite_closure_of_mul_sub_mul
    (PolynomialMethods.K.P.expression_bound_condition_mono gp (u0 0)) local_congruence_of_intertwining) (o097893 _ _ _) (o097893 _ _ _) (V := D.X) ⟨∅, nofun, by simp⟩).2 _
      ⟨⟨((sp S D).sub _ (sp S D).top).1, subset_rfl⟩, fun _ u _ => u.2⟩) (ω' := (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15) (by rw [differentiable_function_integral_estimate.A.transfer_of_algebraic_independent_images]; exact o097893 _ _ _)
  have f1 : Monotone fun d => mem_succ_of_bounded_iteration F (d + (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1) := fun _ _ h => g.mono.iterate 99 (Nat.add_le_add_right h _)
  have f2 : Monotone fun δ => (fun d => mem_succ_of_bounded_iteration F (d + (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 1))^[3 * (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15 + 9] (δ + (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15) :=
    fun _ _ h => f1.iterate _ (Nat.add_le_add_right h _)
  obtain ⟨a, x1, r, θ, ζ, -, deformed_anticommutator, cubic_parameter_bound⟩ := scaled_det_eq_of_mem_span D _ 3 _ sd (not_countable_image_ball D) l
  obtain ⟨mixed_anticommutator_eq_scaled_delta, T, y2, h_le_4472⟩ := ((mv _ _ J m _ derivation_coordinate_eq_sum).1 Γ s id).1 i
  refine ((mv _ _ J m _ derivation_coordinate_eq_sum).1 Γ s _).2 (uniform_genus_bound_mono (reindex_sigma_of_admissible _ _ _ D.mem _ Γ _ _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 15) (standard_index_of_level_three_bound lv D (o097893 _ _ _)) ⟨mixed_anticommutator_eq_scaled_delta, T, y2.trans (o 15), h_le_4472⟩
    (fun _ _ h => ack_mono_right 6 (Nat.add_le_add_right (f2 h) _)) (exi_119 D _ _ _ r θ ζ a ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 15)
      ⟨n1.trans (u0 13), power_growth_estimate_of_le_pow.imp fun _ k => ⟨k.1.trans (u0 13), k.2⟩, polynomial_bound_by_sixth_power, dependent_mono_1 eight_mul_sq_le_add_three_cube (u0 13), mixed_sum_le_cube⟩ (x1.trans (up 13)) f2 (G.projective_image_criterion_mono_1 deformed_anticommutator (up 13)) cubic_parameter_bound
      (trace_sum_mul_of_commute D _ _ _ ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 15) (o097893 _ _ _) dg f1 (fun x => (generated_subring_le g (by omega) x).trans (g.mono.iterate 99 le_self_add))
        (exists_integral_regular_representation F ok D _ _ sd (not_countable_image_ball D))))) fun δ => ?_)
  have b' : ContainsSpecialLinear_1 (δ + s + 65536) := le_add_self
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b') ((product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15) 15 := ⟨g.mono.iterate 15 (Nat.add_le_add_right le_add_self _)⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b') δ 0 := ⟨le_self_add.trans le_self_add⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g b') (A 1 (δ + (product_coordinate_model_of_automorphic_norm g b).arithmetic_function_family_of_intertwining 15)) 17 := ⟨specializes_of_normalized_monomials g b' 16 1 (o097893 _ _ _)⟩
  refine (ack_add_le (by omega) (ack_add_le (by omega) (iterate_shift_le_ack g ok.transfer_invariant_valuation_predicate.2 ((product_coordinate_model_of_automorphic_norm g b).definable_vector_combination 1) ((o097893 (product_coordinate_model_of_automorphic_norm g b) _ 15).trans le_add_self) _))).trans
    ((ack_mono_right 21 (((o097893 (product_coordinate_model_of_automorphic_norm g b') _ 99).trans (G.transport_le_integral_lift_bound g ok.transfer_invariant_valuation_predicate.2 _ b')).trans ?_)).trans_eq (ack_succ_succ 21 _).symm)
  exact ((ack_mono_right 20 (le_trans (by omega) (add_add_one_le_ack 21 (δ + s)))).trans_eq (ack_succ_succ 20 _).symm).trans
    (ack_succ_right_le_ack_succ_left 21 _)

end PolynomialMethods.U
