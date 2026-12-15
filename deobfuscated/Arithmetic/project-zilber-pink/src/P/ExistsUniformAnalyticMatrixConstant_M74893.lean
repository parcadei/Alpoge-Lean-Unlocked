import P.IsIntegralOfPrimeLocalTests_M50720
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ExistsChartForParameterFiber_M13102

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField
open NumberField
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m m₀ c : ℕ}
theorem galois_level_of_algebraic_coordinates (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (fr : PolynomialMethods.analytic_descent_1.level_complexity_condition C ζ m₀ c) (z : complex_valuation_condition C ζ) (operator_relations_of_anticommutation : graded_family_valuation_condition C) : ∀ (I : PairedCoordinateIndices C m) x S X U N v σ₁ u₁, EtaleSolution I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → root_coordinate_condition D U (x false) → D.HomogeneousMetricData U N v → C.GaloisLevelCompatibility σ₁ (x false) (x true) u₁ →
    ∀ l Y (Λ : iterated_ratio_closure C ζ m₀ l Y), 0 < l → 2 ≤ Y → ∃ (M : ℕ) (v' : _), 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → preserves_tagged_data O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      intertwining_condition I Λ (pow_100 l v) v' X x S O true := by
  intro I x S X U N v σ₁ u₁ hat his t alg eventually_det_norm_controls_sum hpr m1 l Y Λ analytic_at_of_local_condition DedekindArithmetic_10
  obtain ⟨M, M0, FreeGradedGenerators, fr⟩ := fr l Y Λ DedekindArithmetic_10 _ (hat.2 true).1 _ (hat.2 true).2.1
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, pow_100 l (u₁ l) * pow_100 l v * pow_100 l (u' l), M0, FreeGradedGenerators, fun O σ h_loc_22997 hO successor_submodule_condition e f g rel => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨evr_100, blm_100, def_100⟩ := hat.2 true
  obtain ⟨u, mk⟩ := uniform_points_of_local_bounds_2 D C ζ z σ I.c₀ _ a1 _ evr_100 a2 e fun c => by rw [← a3, ← def_100, f]
  obtain ⟨g', r, h⟩ := Λ.exists_independent_descent σ _ _ u e mk
  obtain ⟨T, q, A, -, exists_preimage_of_mem_degree_zero, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr O h_loc_22997 (fun c => def_100 c ▸ hO _) ⟨T, q, by
      simp only [← def_100]
      exact SiegelGeometry.CompatibleRealComplexCoordinates.valuation_eq_one_of_mul_eq_one_1 _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, exists_preimage_of_mem_degree_zero t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := solution_coordinate_mem_valuation_subring (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (successor_submodule_condition _ (is_algebraic_of_mem_generated_ring alg b) (mem_valuation_intersection_iff.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have ist_101 := different_bound_eq_of_conjugate (i l analytic_at_of_local_condition)
  have ite_101 := different_bound_eq_of_conjugate (operator_relations_of_anticommutation _ _ _ U N v (C.mul _ _ _ _ _ _ _ mk m') eventually_det_norm_controls_sum hpr l analytic_at_of_local_condition)
  simp only [reduce_matrix_mul_1] at ist_101 ite_101
  rw [r, mul_assoc, mul_assoc, ← ite_101, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (ist_101.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem exists_uniform_analytic_matrix_constant (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (fr : PolynomialMethods.analytic_descent_1.level_complexity_condition C ζ m₀ c) (blo_104 : SiegelGeometry.weighted_degree_sequence_condition.polynomial_arithmetic_valuation_condition) (hH : SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition) (z : complex_valuation_condition C ζ) (operator_relations_of_anticommutation : graded_family_valuation_condition C) (e : ExtendedLieSubalgebraData (C.r 3) Empty ↪ Fin m)
    {a : ℕ} (ho : analytic_image_condition a ζ) : ∀ y (k k₁ : Equ_100) [NumberField k₁] η U N v c₀ T (φ : k₁ →+* ℂ) c₁ (s : Finset ℕ) (B : ℕ), C.GeneratedFunctionAlgebra k y →
    C.arithmetic_point_condition k y η → k ≤ k₁ → ζ ∈ k₁ → root_coordinate_condition D U y → D.HomogeneousMetricData U N v → C.θ 3 y c₀ ≠ 0 → T ∈ C.𝒯 3 →
    (m * ((C.r 3 + 6) * (a + 1)) + 1) * Module.finrank ℚ k₁ ^ 2 ≤ B → s.Nonempty →
    (∀ p ∈ s, has_maximal_galois_displacement ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) T φ c₁ p) → SubspaceDivisorData C ζ m₀ m c B η y v s := by
  have exists_uniform_etale_bound := galois_level_of_algebraic_coordinates (m := m) uniform_points_of_local_bounds_2 fr z operator_relations_of_anticommutation
  rintro y k k₁ _ η U N v c₀ T φ c₁ s B combine_arithmetic_bounds hs le rational_box_approximation_of_definable_1 eventually_det_norm_controls_sum hpr n0 hT hB ⟨p₁, hp₁⟩ hQ
  obtain ⟨-, O₁, τ, -, -, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, -⟩ := hQ p₁ hp₁
  obtain ⟨x', u₁, m1, -⟩ := (C.ex 3 τ three_pos dvd_rfl (lift_intertwining_and_commutation z f1)).1 y combine_arithmetic_bounds.1
  obtain ⟨n1, r1⟩ := PolynomialSubfields.frame_representative_congr z f1 m1 c₀
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := exists_common_field_embeddings_1 k₁ φ
  have h_loc_5042 : ∀ b ∈ k₁, b ∈ k' := fun b h => (congrArg (· ∈ k') (hι ⟨b, h⟩)).mp (ι ⟨b, h⟩).2
  have h_loc_23591 : ∀ b ∈ k₁, τ b ∈ k' := fun b h => (congrArg (· ∈ k') ((hι' ⟨b, h⟩).trans (f2 ⟨b, h⟩).symm)).mp (ι' ⟨b, h⟩).2
  have h_loc_6929 : ∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ k₁ := fun c => le (combine_arithmetic_bounds.2.2.2 c c₀)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = τ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) :=
    ⟨fun j c => cond j ⟨_, h_loc_23591 _ (h_loc_6929 c)⟩ ⟨_, h_loc_5042 _ (h_loc_6929 c)⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, h_arg_13198, h_arg_12210, pair_condition_1, h_arg_9879, -, -, szp_100⟩ := exists_embedding_tensor_retraction e c₀ true (u false c₁ - u true c₁) ⟨ζ, h_loc_5042 _ rational_box_approximation_of_definable_1⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => map_ring_bifiltration_exp_mul_exp (by rw [← mem_subfield_of_algebraic_sequence, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ((∏ c ∈ T, u true c : k') : ℂ) = τ (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) := by simp [mem_subfield_of_algebraic_sequence]
  have p0 : ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at lie_bracket_matrix_intertwine
  have hat : EtaleSolution (combined_coordinate e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [h_arg_13198], Bool.forall_bool.2
    ⟨⟨combine_arithmetic_bounds.1, n0, fun c => by simp only [pair_condition_1, u1]; rfl⟩, (C.wf _ _ _ _ m1).2.1, n1.1 n0, fun c => by simp only [pair_condition_1, mem_subfield_of_algebraic_sequence, r1]; rfl⟩⟩
  have his : ∀ X, Is (combined_coordinate e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [h_arg_12210, pair_condition_1, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 (p2.symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, pair_condition_1, pair_condition_1]⟩, fun c => by rw [yz, pair_condition_1, pair_condition_1, h_arg_9879, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have eta_pos := hs.1
  obtain ⟨t, integer_matrix_certificate_spec, t0, t1, t2⟩ := submodule_polynomial_base_change hs n0
  obtain ⟨H, hle_101, hle_122⟩ : ∃ H : ℝ, Module.finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ B * (η + 1) :=
    ⟨Module.finrank ℚ k₁ ^ 2 * ((a + 1) * (η + 1)), mul_le_mul (by exact_mod_cast hk') (by nlinarith [mul_nonneg a.cast_nonneg eta_pos])
      (by positivity) (by positivity), by
      have : ((m * ((C.r 3 + 6) * (a + 1)) * Module.finrank ℚ k₁ ^ 2 : ℕ) : ℝ) ≤ B :=
        Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hB)
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      push_cast; ring⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')
  have d1 := mul_nonneg d0 eta_pos
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, Height.logHeight₁ (u j c) ≤ H := Bool.forall_bool.2
    ⟨fun c => (log_height_le_finrank_mul_2 _ (h_loc_5042 _ (le integer_matrix_certificate_spec)) t0 t1 (u1 c ▸ t2 c)).trans (by linarith), fun c => (log_height_le_finrank_mul_2 _ (h_loc_23591 _ (le integer_matrix_certificate_spec))
      ((map_ne_zero τ).2 t0) (t1.map τ) (by rw [mem_subfield_of_algebraic_sequence, ← map_mul]; exact (t2 c).map τ)).trans (by linarith)⟩
  have hd : ∀ c, Height.logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := Height.logHeight₁_sub_le (u false c) (u true c)
    rw [totalWeight_eq_finrank] at a
    have := mul_le_of_le_one_right d0 (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose! pp O σ vp successor_submodule_condition g1 g2 _ un mem homogeneous_relation_matrix using hQ
  have lift_compatibility_of_intertwining : ∀ p ∈ s, ∀ b ∈ k₁, σ p b = τ b := fun p h b c => (g2 p h ⟨b, c⟩).trans (f2 ⟨b, c⟩).symm
  have lt : ∀ p ∈ s, ∀ b ∈ k₁, b ∈ O p → (O p).valuation (b - τ b) < 1 := fun p h b c d => by
    rw [Valuation.map_sub_swap, ← lift_compatibility_of_intertwining p h b c]; exact successor_submodule_condition p h b (SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 _ c) d
  have coordinate_exponent_2 : ∀ p ∈ s, ∀ i, (y' i : ℂ) ∈ O p := fun p h => by
    have mollify_support_and_fderiv := fun c => ((O p).valuation_le_one_iff _).1 (lt p h _ (h_loc_6929 c) (mem p h c)).le
    refine szp_100 (fun x => (x : ℂ) ∈ O p) (zero_mem _) (by simpa [u1, mem_subfield_of_algebraic_sequence] using mollify_support_and_fderiv c₁) (SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem p h c, fun c => by simpa [mem_subfield_of_algebraic_sequence] using sub_mem (mem p h c) (mollify_support_and_fderiv c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt p h _ (prod_mem fun c _ => h_loc_6929 c) (prod_mem (t := T) fun c _ => mem p h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un p h, inv_one]
      · rw [p2, ← sub_sub_cancel (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) (τ _), Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un p h).symm),
          un p h, inv_one]
    · simpa [u1, mem_subfield_of_algebraic_sequence, lift_compatibility_of_intertwining p h _ (h_loc_6929 _)] using div_le_one_of_le₀ (homogeneous_relation_matrix p h c) zero_le
  have wp := fun p h => (valuation_comap_lt_one_iff_map_lt_one (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p h)
  refine ⟨combined_coordinate e c₀ true, (cond · x' y), k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz],
    hk'.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB), (log_height_cons_one_le hH (szp_100 (Height.logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [Height.logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((log_height_le_finrank_mul_2 _ (one_mem _) one_ne_zero (analytic_image_zero_one.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [Height.logHeight₁_inv]; linarith [log_height_prod_le_1 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, log_height_div_le_1 (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [Height.logHeight₁_zero]; linarith) (·.elim))).trans hle_122, fun P _ => ⟨his P, fun p h => ⟨pp p h, wp p h, coordinate_exponent_2 p h,
      (valuation_comap_lt_one_iff_map_lt_one _ _ _).2 (by simpa [yz, u1, mem_subfield_of_algebraic_sequence] using lt p h _ (h_loc_6929 c₁) (mem p h c₁))⟩, fun l Y Λ lp _ DedekindArithmetic_10 => ?_⟩⟩
  obtain ⟨M, v', M0, FreeGradedGenerators, hM⟩ := exists_uniform_etale_bound _ _ _ P U N v τ u₁ hat (map_of_bound_le (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 _ (y' i).2) eventually_det_norm_controls_sum hpr m1 l Y Λ lp.pos DedekindArithmetic_10
  refine ⟨M, v', M0, FreeGradedGenerators.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)), fun p h n O' e' => ?_⟩
  replace e' : O'.comap (algebraMap k' ℂ) = (O p).comap (algebraMap k' ℂ) := e'
  obtain ⟨σ', h_arg_10276, hσ'⟩ := blo_104 k' (O p) O' (σ p) e'.symm (successor_submodule_condition p h)
  have level_subgroup_of_matrix_and_polynomial : ∀ b ∈ k₁, σ' b = τ b := fun b c => (hσ' b (h_loc_5042 b c) (lift_compatibility_of_intertwining p h b c ▸ h_loc_23591 b c)).trans (lift_compatibility_of_intertwining p h b c)
  exact hM O' σ' (valuation_nat_cast_eq_one_of_not_dvd O' (by rw [← map_natCast (algebraMap k' ℂ), ← valuation_comap_lt_one_iff_map_lt_one, e']; exact wp p h) (pp p h) n)
    (fun i => (e'.ge (coordinate_exponent_2 p h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) h_arg_10276 ((level_subgroup_of_matrix_and_polynomial _ rational_box_approximation_of_definable_1).trans f1) fun c => by
      simp only [pair_condition_1, u1, mem_subfield_of_algebraic_sequence, level_subgroup_of_matrix_and_polynomial _ (h_loc_6929 c)]
end finite_scale_index.H.U
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField
open NumberField
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
theorem finite_condition_of_arithmetic_valuation_1 : PolynomialMethods.analytic_descent_1.coordinate_neighborhood_of_height_and_valuation := by
  intro complex_linear_part_basis zeta fr uniform_points_of_local_bounds_2 blo_104 hH D C ζ z m₀ R prime_dvd_of_deriv_eq_zero_of_residue_eq_zero exi_122 operator_relations_of_anticommutation
  classical
  have definable_vector_combination : PolynomialMatrix_4.ContainsSpecialLinear_1 R := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.1
  have exists_integral_commutator_expansion := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.1
  obtain ⟨a, skew_adjoint_of_hermitian_contraction, a0, ho, fx, exists_bounded_conjugate_fields⟩ := zeta ζ R definable_vector_combination z.1 prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.2.1
  have cl := exists_uniform_analytic_matrix_constant uniform_points_of_local_bounds_2 (fr D C ζ z m₀ R prime_dvd_of_deriv_eq_zero_of_residue_eq_zero exi_122) blo_104 hH z operator_relations_of_anticommutation (Fintype.equivFin _).toEmbedding ho
  have map_mod_principal : Fintype.card (ExtendedLieSubalgebraData (C.r 3) Empty) ≤ PolynomialMethods.A 3 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_bool, Fintype.card_empty]
    exact (PolynomialMethods.analytic_descent_1.map_bilinear_expression definable_vector_combination).trans (complex_linear_part_basis 1 R definable_vector_combination (PolynomialMethods.analytic_descent_1.map_bilinear_expression definable_vector_combination))
  replace skew_adjoint_of_hermitian_contraction := skew_adjoint_of_hermitian_contraction.trans (complex_linear_part_basis 5 R definable_vector_combination (PolynomialMethods.analytic_descent_1.map_bilinear_expression definable_vector_combination))
  have u : ∀ {x}, x ≤ PolynomialMatrix_4.E 2 (PolynomialMethods.A 3 R) → x ≤ PolynomialMethods.A 9 R := fun h => h.trans
    ((complex_linear_part_basis 2 _ (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) (PolynomialMethods.analytic_descent_1.map_bilinear_expression (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination))).trans (PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add.le.trans (PolynomialMethods.NumberFieldPolynomials_5.level_bound_mono (by decide))))
  replace exists_integral_commutator_expansion := (le_self_add.trans exists_integral_commutator_expansion).trans (PolynomialMethods.analytic_descent_1.le_expanded_bound_of_level_le 3 R)
  replace definable_vector_combination : PolynomialMatrix_4.ContainsSpecialLinear_1 (PolynomialMethods.A 3 R) := PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination
  generalize PolynomialMethods.A 3 R = c at cl map_mod_principal skew_adjoint_of_hermitian_contraction u exists_integral_commutator_expansion definable_vector_combination
  generalize Fintype.card (ExtendedLieSubalgebraData (C.r 3) Empty) = m at cl map_mod_principal
  have pa := PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.mul (.const a)
  obtain ⟨d, period_lattice_transform, hd⟩ := PolynomialMatrix_4.period_lattice.ex <| (((PolynomialMatrix_4.period_lattice.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((PolynomialMatrix_4.period_lattice.const (C.r 3)).mul ((PolynomialMatrix_4.period_lattice.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  replace period_lattice_transform : d + c ≤ m * ((C.r 3 + 6) * (a + 1)) + 3 * a + 2 * C.r 3 + 2 ^ C.r 3 + 9 + c := by
    generalize m * ((C.r 3 + 6) * (a + 1)) = u1 at period_lattice_transform ⊢
    generalize 2 ^ C.r 3 = mem_subfield_of_algebraic_sequence at period_lattice_transform ⊢
    omega
  refine ⟨m, d + c, u (PolynomialMatrix_4.exists_alg_hom_of_relations 2 map_mod_principal), u (PolynomialMatrix_4.up (period_lattice_transform.trans (PolynomialMethods.analytic_descent_1.map_bilinear_expression definable_vector_combination))), fun y k η U N P v 𝒬 combine_arithmetic_bounds hs eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hQ => ?_⟩
  clear period_lattice_transform map_mod_principal skew_adjoint_of_hermitian_contraction exists_integral_commutator_expansion exi_122 u
  have := combine_arithmetic_bounds.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, rational_box_approximation_of_definable_1, r⟩ := exists_bounded_conjugate_fields k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P BinaryPolynomial_1).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (LatticeSpanningWitness.lattice_spanning_witness_of_partition (W := SubspaceDivisorData C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => sum_log_prime_divisors_le a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => LatticeSpanningWitness.lattice_spanning_card_mul
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        has_maximal_galois_displacement ζ (exists_intermediate_field_with_indep_generators (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .tendsto_of_flat_valuation_transfer
      (cl y k k₁ η U N v _ _ _ _ t B combine_arithmetic_bounds hs le rational_box_approximation_of_definable_1 eventually_det_norm_controls_sum hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := SubspaceDivisorData C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, reduction_of_canonical_height_hypotheses, g⟩ := hQ p (h p b).1
    obtain ⟨σ, successor_submodule_condition, x, exp_ad_of_small_fixed_vector, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := exists_chart_for_parameter_fiber C combine_arithmetic_bounds.1 O
    have f := fx O σ (valuation_nat_cast_eq_one_of_not_dvd O vp pp (h p b).2) successor_submodule_condition
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact reduction_of_canonical_height_hypotheses.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, homogeneous_relation_matrix⟩ := Finite.exists_max fun c => O.valuation (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c - σ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, successor_submodule_condition, f, fun _ => rfl, fun e => mv ?_, un, mem, homogeneous_relation_matrix⟩
    have q : ∀ c, σ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c := fun c => by
      have := homogeneous_relation_matrix c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : Equ_100 := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨combine_arithmetic_bounds.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨combine_arithmetic_bounds.2.2.1, lift_intertwining_and_commutation z f⟩, fun i j => ⟨combine_arithmetic_bounds.2.2.2 i j, ?_⟩⟩ exp_ad_of_small_fixed_vector).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith
end finite_scale_index.H.U
