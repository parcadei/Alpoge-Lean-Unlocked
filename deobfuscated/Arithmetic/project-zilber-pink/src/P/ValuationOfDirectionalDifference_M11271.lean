import P.ComplexFamilyCondition_M01950
import P.ExistsUniformValuationBoundOfIsAlgebra_M73138
import P.ArithmeticValuationConditionHolds_M06449
import P.IsDependentOverSetMono_M79974
import P.DefinableFormulaBlockMatrixData_M25579

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z.ContinuousSubspaceActions
open finite_scale_index finite_scale_index.Z finite_scale_index.H Matrix
open finite_scale_index.analytic_on_complex_ball (sum_100)
variable {D : IsHypersurfacePresentation} {R R' M M' k : ℕ} {C : D.LevelIndexedCoordinateFamily} {α : transform_compatible D.n ℚ}

theorem height_growth_bounds_mono (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨scale_estimate_of_bounds h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => is_dependent_over_set_mono (h.2.2 i) l⟩
theorem exists_map_of_cone_preserving (h : D.OrderedFamilyIso D α) : ThetaOrbitSeparation D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (exists_positive_trace_ratio α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.subobject_of_weighted_submodule 0 ≤ ⊥) u), mulVec_zero]
theorem theta_joint_value_relation : theta_height_comparison C M M' α = joint_value_condition D.X (C.θ M) fun y => C.θ M' (exists_positive_trace_ratio α *ᵥ y + 0) := by
  simp only [add_zero]
  exact funext fun u => propext ⟨fun ⟨x, m, ⟨s, h, e⟩, s', h', e'⟩ => ⟨x, m, s, s', h, h', Prod.ext e e'⟩,
    fun ⟨x, m, s, s', h, h', e⟩ => ⟨x, m, ⟨s, h, congrArg Prod.fst e⟩, s', h', congrArg Prod.snd e⟩⟩
theorem valuation_matrix_aeval (a b : matrix_transformation_group D.n) (x : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (a * b) x = arithmeticAction_1 a (arithmeticAction_1 b x) := by
  unfold arithmeticAction_1
  rw [mulVec_mulVec, Units.val_mul]
  exact congrArg (· *ᵥ x) (Matrix.map_mul (f := Int.castRingHom ℝ))
theorem determinant_equations_of_local_bounds (x : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 1 x = x := by
  unfold arithmeticAction_1
  rw [Units.val_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
theorem valuation_of_directional_difference (f : ∀ i, D.OrthogonalTripotentDecomposition M k (C.θ M · i)) {t δ : matrix_transformation_group D.n} (h : δ ∈ D.norm_kronecker_eq_mul M) {u} (g : theta_height_comparison C M M (inv_height_bound_iff_mul_mem t) u) : theta_height_comparison C M M (inv_height_bound_iff_mul_mem (t * δ)) u := by
  obtain ⟨x, m, ⟨s, s0, e⟩, q⟩ := g
  have m' := Ari_100.rescaled_vector_mem (inv_mem h) m
  have c : arithmeticAction_1 δ (arithmeticAction_1 δ⁻¹ x) = x := by rw [← valuation_matrix_aeval, mul_inv_cancel, determinant_equations_of_local_bounds]
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ y ∈ D.X, ∃ s : ℂ, C.θ M (arithmeticAction_1 γ y) = s • C.θ M y := fun γ a y b => ⟨_, funext fun i => (f i).2 γ a y b⟩
  obtain ⟨a, ha⟩ := k δ h _ m'
  obtain ⟨b, hb⟩ := k _ (inv_mem h) x m
  rw [c] at ha
  refine ⟨_, m', ?_, by rw [Ari_100.eval_mul_arithmetic_action, valuation_matrix_aeval, c, ← Ari_100.eval_mul_arithmetic_action]; exact q⟩
  by_cases z : a = 0
  · rw [z, zero_smul] at ha
    exact ⟨1, one_ne_zero, by rw [e, hb, ha]; simp⟩
  · exact ⟨s * a, mul_ne_zero s0 z, by rw [e, mul_smul, ← ha]⟩
theorem frame_residual (h : HeightGrowthBounds D R) : ‖D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  have := (K.ValuedSubfields_1.arithmetic_valuation_condition_holds R _ (K.ValuedSubfields_1.dependent_map Complex.ofRealHom (h.2.2 (i, ())))).1
  exact (Complex.norm_real _).symm.trans_le this

theorem reduction_lifts_iff_dvd_sub : rational_matrix_condition_1 := fun F S g nm red cone analytic_condition_of_graded_generators mult analytic_step_of_ultraproduct dep analytic_derivative_of_polynomial_condition fin D R sd => by
  have up : ∀ {j} R, j ≤ 99 → F^[j] R ≤ mem_succ_of_bounded_iteration F R := fun R h => map_mul_eq_trace_mul g h R
  have le : ∀ R, R ≤ F R := graded_bound_le_iterate g (Nat.zero_le 9)
  have eventually_one_le_weighted_norm_sq : ∀ {a b}, a ≤ (b + 3) ^ 3 → a ≤ F b := fun h => (eventually_cubic_difference_relation h).trans (graded_bound_le_iterate g (by omega) _)
  have integer_ring_criterion_of_saturation : ∀ b : ℕ, 4 * b + 1 ≤ (b + 3) ^ 3 := fun b => by nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]
  have exi_119 : ∀ {R}, HeightGrowthBounds D R → Ari_100 3 R := fun h => ⟨by omega, dvd_rfl, le_trans (by norm_num) h.1⟩
  have z0 : ∀ {R}, HeightGrowthBounds D R → dependent_automorphy_entries ℝ R (0 : complex_coordinate_condition D.n ℝ) := fun h j => AckermannBounds_1.zero_is_dependent (le_trans (by norm_num) h.1)
  have u1 : F R ≤ mem_succ_of_bounded_iteration F R := up (j := 1) R (by omega)
  have mem_subfield_of_algebraic_sequence : F (F R) ≤ mem_succ_of_bounded_iteration F R := up (j := 2) R (by omega)
  have h_loc_15100 : 65536 ≤ R := sd.1
  have lR := le R
  obtain ⟨c, hc, -⟩ := (analytic_condition_of_graded_generators D R _ sd le_rfl).1
  have polynomial_bound_by_sixth_power := nm.nm D 3 R sd (exi_119 sd)
  obtain ⟨k, hk, -, -, exists_valuation_comparison_family, -⟩ := polynomial_bound_by_sixth_power.bs
  have my : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  refine ⟨c, ⟨scale_estimate_of_bounds sd.1 (lR.trans u1), (eventually_one_le_weighted_norm_sq ?_).trans mem_subfield_of_algebraic_sequence, k, hk.trans u1, exists_valuation_comparison_family⟩, fun y m => ⟨?_, ?_⟩, mult D R _ sd u1, ?_, fun m => ?_, fun q q0 => ?_⟩
  · have := integer_ring_criterion_of_saturation (F R); have := polynomial_bound_by_sixth_power.r; have := sd.2.1.1; omega
  · refine ((cone D R _ sd le_rfl).1 y m).2.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h : F R ^ F R ≤ mem_succ_of_bounded_iteration F R := ((exists_uniform_valuation_bound_of_is_algebraic (b := F R) (by omega) (by omega)).trans (graded_bound_le_iterate g (by omega) _)).trans mem_subfield_of_algebraic_sequence
    rw [multivariate_polynomial_condition_29.exi_101, mul_pow]
    exact mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) u1) (by positivity) (by positivity)
  · obtain ⟨γ, h, l⟩ := analytic_step_of_ultraproduct D R _ sd u1 k exists_valuation_comparison_family y m
    refine ⟨γ, h, le_trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) l⟩
    have p : 0 ≤ ‖(S.C D).θ 3 y‖ ^ 2 * sum_100 D y ^ k := mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) _)
    have p' := norm_nonneg (arithmeticAction_1 γ y)
    exact le_trans (by nlinarith [mul_nonneg p p']) (le_self_pow₀ (by nlinarith [mul_nonneg p p']) (by omega))
  · have b := c.bij.2 _ my
    have p : (0 : ℝ) < mem_succ_of_bounded_iteration F R := Nat.cast_pos.2 (by omega)
    have l : R + 1 ≤ F R := eventually_one_le_weighted_norm_sq (by have := integer_ring_criterion_of_saturation R; omega)
    refine ⟨_, b.1, (1 / mem_succ_of_bounded_iteration F R) ^ mem_succ_of_bounded_iteration F R, by positivity, _, le_rfl, fun t r ht e => ?_⟩
    rw [b.2.1] at e ⊢
    obtain ⟨i₀, I, h⟩ := analytic_derivative_of_polynomial_condition D (F R) _ (height_growth_bounds_mono sd lR) mem_subfield_of_algebraic_sequence c hc _ ⟨my, (frame_residual sd).trans (by exact_mod_cast l)⟩ t r ht
      (by rw [e, ← mul_pow, one_div_mul_eq_div])
    exact ⟨i₀, I, h.1, h.2.1, h.2.2.1, fun v m => (h.2.2.2.1 v m).2.2, h.2.2.2.2⟩
  · obtain ⟨q, l, q0, h⟩ := dep D (mem_succ_of_bounded_iteration F R + m) _ (height_growth_bounds_mono sd (by omega)) (up (j := 1) _ (by omega))
    have p : (0 : ℝ) < mem_succ_of_bounded_iteration F (mem_succ_of_bounded_iteration F R + m) := Nat.cast_pos.2 (by omega)
    refine ⟨q, l, _, inv_pos.2 p, q0, fun y my => (h m (by omega) y my).imp fun α h => ⟨h.1, (inv_mul_le_iff₀ p).2 h.2⟩⟩
  · have s0 : HeightGrowthBounds D (mem_succ_of_bounded_iteration F R + q) := height_growth_bounds_mono sd (by omega)
    obtain ⟨M, a, 𝒜, l, o, lv, sq, h⟩ := fin D _ _ s0 le_rfl q (by omega) q0
    generalize mem_succ_of_bounded_iteration F R + q = T at s0 l sq ⊢
    have s1 := height_growth_bounds_mono s0 (le T)
    have s2 := height_growth_bounds_mono s1 (le _)
    obtain ⟨q', d, dq⟩ := lv.2.1
    have exists_uniform_length_of_degree_growth : Ari_100 M (F T) := ⟨lv.1, (dvd_mul_right 3 _).trans d, by omega⟩
    have h_le_7753 : Ari_100 M (F (F T)) := ⟨exists_uniform_length_of_degree_growth.1, exists_uniform_length_of_degree_growth.2.1, exists_uniform_length_of_degree_growth.2.2.trans (le _)⟩
    have valuation_prime_pow_mul_le := nm.nm D M _ s1 exists_uniform_length_of_degree_growth
    have h_loc_11913 := nm.nm D 3 _ s1 (exi_119 s1)
    obtain ⟨k', -, -, -, h_loc_15331, -⟩ := valuation_prime_pow_mul_le.bs
    refine ⟨M, a, 𝒜, BoundedSignedLevelModel.mono ⟨⟨lv, o⟩, ⟨eventually_one_le_weighted_norm_sq ?_, is_dependent_over_set_mono valuation_prime_pow_mul_le.ζ (le _), is_dependent_over_set_mono h_loc_11913.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
      (show F (F (F T)) ≤ _ from up (j := 3) T (by omega)), h⟩
    · have := integer_ring_criterion_of_saturation (F (F T)); have := valuation_prime_pow_mul_le.r; have := h_loc_11913.r; have := s2.2.1.1; have := le (F T); omega
    · rw [theta_joint_value_relation]
      exact expression_bound_mono (nm.transfer_invariant_valuation_predicate D D _ 0 M 3 _ s1 s1 exists_uniform_length_of_degree_growth (exi_119 s1) (sq i) (z0 s1) (exists_map_of_cone_preserving (dq i).1.1)) (le _)
    · obtain ⟨t, st, t1, hδ⟩ := ((red D _ s1).2.2 M exists_uniform_length_of_degree_growth.1 exists_uniform_length_of_degree_growth.2.2).2 γ (Ari_100.determinant_fiber_bound_1 hγ fun _ _ => one_dvd _)
      have e : theta_height_comparison (S.C D) M M (inv_height_bound_iff_mul_mem γ) = theta_height_comparison (S.C D) M M (inv_height_bound_iff_mul_mem t) := funext fun u => propext
        ⟨fun p => by simpa using valuation_of_directional_difference h_loc_15331 (inv_mem hδ) p, fun p => by simpa using valuation_of_directional_difference h_loc_15331 hδ p⟩
      rw [e, theta_joint_value_relation]
      exact nm.transfer_invariant_valuation_predicate D D _ 0 M M _ s2 s2 h_le_7753 h_le_7753 (fun i j => AckermannBounds_1.exists_int_eq_coordinate (st i j).1 (le_trans (by norm_num) s2.1)) (z0 s2) (exists_map_of_cone_preserving (Ari_100.congruence_subgroup_decomposition t1))

theorem arithmetic_polynomial_of_analytic_data : integral_matrix_condition_35 := fun sz F S g reduction_lifts_iff_dvd_sub D R sd y k _ r i bounded_relation_complexity_of_section_coordinate => by
  obtain ⟨c, h⟩ := reduction_lifts_iff_dvd_sub D R sd
  obtain ⟨e, l, H⟩ := sz D _ c F _ g h
  have g1 := N.graded_generators_iterate g
  have g2 := N.graded_generators_derivation_prod g1
  have h_loc_15100 : 65536 ≤ R := sd.1
  have analytic_at_of_local_condition : R ≤ mem_succ_of_bounded_iteration F R := graded_bound_le_iterate g1 (Nat.zero_le 9) R
  have l1 : F R ≤ derivation_finset_prod (mem_succ_of_bounded_iteration F) R := (map_mul_eq_trace_mul g (j := 1) (k := 99) (by omega) R).trans (map_mul_eq_trace_mul g1 (j := 1) (k := mem_succ_of_bounded_iteration F R) (by omega) R)
  have exists_square_decomposition_of_quartic : e ≤ mem_succ_of_bounded_iteration (derivation_finset_prod (mem_succ_of_bounded_iteration F)) R := l.trans ((g2.mono l1).trans (map_mul_eq_trace_mul g2 (j := 2) (k := 99) (by omega) R))
  obtain ⟨p, s, s0, q⟩ := H y k r i bounded_relation_complexity_of_section_coordinate
  have o : (1 : ℝ) ≤ Module.finrank ℚ k + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
  have m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o exists_square_decomposition_of_quartic) (nonneg_of_mul_nonneg_right p (by positivity))
  exact ⟨p.trans m, s, s0, fun i => ⟨(q i).1, (q i).2.1, fun σ => ((q i).2.2 σ).trans (Real.exp_le_exp.2 m)⟩⟩
end PolynomialMethods.Z.ContinuousSubspaceActions
