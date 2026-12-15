import P.NatFunctionGrowthCondition_M40368
import P.ExistsUniformEtaleBound_M69577
import P.IsIntegralOfPrimeLocalTests_M50720

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.H.U.AffineLieDomainMap
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (preserves_tagged_data)
open is_admissible_matrix.galois_equivariant_correspondence_growth (ht DifferentialHeightData)
open ArithmeticMatrix.R (PadicComplexValuation)
open NumberField finite_scale_index.H.ValuedFieldIntegration Height Module
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m m₀ c : ℕ}
theorem galois_level_of_algebraic_coordinates (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (fr : PolynomialMethods.analytic_descent_1.level_complexity_condition C ζ m₀ c) (z : complex_valuation_condition C ζ) : ∀ (I : PairedCoordinateIndices C m) x S X σ₁ u₁, EtaleSolution I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → C.GaloisLevelCompatibility σ₁ (x false) (x true) u₁ → ∀ l Y (Λ : iterated_ratio_closure C ζ m₀ l Y), 0 < l → 2 ≤ Y →
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ v, ArithmeticMatrix.PairedAnticommutationRelations C (x false) v → ∃ v', ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → preserves_tagged_data O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      intertwining_condition I Λ (pow_100 l v) v' X x S O true := by
  intro I x S X σ₁ u₁ hat his t alg m1 l Y Λ analytic_at_of_local_condition DedekindArithmetic_10
  obtain ⟨M, M0, FreeGradedGenerators, fr⟩ := fr l Y Λ DedekindArithmetic_10 _ (hat.2 true).1 _ (hat.2 true).2.1
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, M0, FreeGradedGenerators, fun v operator_relations_of_anticommutation => ⟨pow_100 l (u₁ l) * pow_100 l v * pow_100 l (u' l), fun O σ h_loc_22997 hO successor_submodule_condition e f g rel => ?_⟩⟩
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
  have ite_101 := different_bound_eq_of_conjugate (operator_relations_of_anticommutation _ _ (C.mul _ _ _ _ _ _ _ mk m') l analytic_at_of_local_condition)
  simp only [reduce_matrix_mul_1] at ist_101 ite_101
  rw [r, mul_assoc, mul_assoc, ← ite_101, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (ist_101.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem exists_uniform_analytic_matrix_constant (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (fr : PolynomialMethods.analytic_descent_1.level_complexity_condition C ζ m₀ c) (blo_104 : SiegelGeometry.weighted_degree_sequence_condition.polynomial_arithmetic_valuation_condition) (z : complex_valuation_condition C ζ) (e : ExtendedLieSubalgebraData (C.r 3) Empty ↪ Fin m) {a : ℕ} (ho : analytic_image_condition a ζ) :
    ∀ y x' (k k' : Equ_100) [NumberField k'] (η : ℝ) c₀ T c₁ (s : PadicComplexValuation) (B : ℕ), C.GeneratedFunctionAlgebra k y → C.GeneratedFunctionAlgebra k x' → 0 ≤ η →
    (∀ c (σ : ℂ ≃+* ℂ), finite_feature_condition η (σ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c))) → k ≤ k' → ζ ∈ k' → finrank ℚ k' ≤ B * finrank ℚ k → C.θ 3 y c₀ ≠ 0 →
    T ∈ C.𝒯 3 → m * ((C.r 3 + 6) * (a + 1)) ≤ B → (∃ O, s O) →
    (∀ O, s O → has_maximal_galois_displacement ζ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y) (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x') T c₁ O) → SubspaceDivisorData C ζ m₀ m c B η k y s := by
  have exists_uniform_etale_bound := galois_level_of_algebraic_coordinates (m := m) uniform_points_of_local_bounds_2 fr z
  rintro y x' k k' _ η c₀ T c₁ s B combine_arithmetic_bounds h_le_115 eta_pos hs le rational_box_approximation_of_definable_1 rk n0 hT hB ⟨O₁, hp₁⟩ hQ
  obtain ⟨τ, -, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, -⟩ := hQ O₁ hp₁
  obtain ⟨u₁, m1⟩ := uniform_points_of_local_bounds_2 D C ζ z τ c₀ y combine_arithmetic_bounds.1 x' h_le_115.1 n0 f1 f2
  have h_loc_6929 : ∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ∈ k' := fun c => le (combine_arithmetic_bounds.2.2.2 c c₀)
  have h_mem_1187 : ∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x' c ∈ k' := fun c => le (h_le_115.2.2.2 c c₀)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x' c := ⟨fun j c => cond j ⟨_, h_mem_1187 c⟩ ⟨_, h_loc_6929 c⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, h_arg_13198, h_arg_12210, pair_condition_1, h_arg_9879, -, -, szp_100⟩ := exists_embedding_tensor_retraction e c₀ true (u false c₁ - u true c₁) ⟨ζ, rational_box_approximation_of_definable_1⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => map_ring_bifiltration_exp_mul_exp (by rw [← mem_subfield_of_algebraic_sequence, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ∀ σ : ℂ ≃+* ℂ, (∀ c, σ (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x' c) →
      ((∏ c ∈ T, u true c : k') : ℂ) = σ (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) := fun σ h => by simp [mem_subfield_of_algebraic_sequence, h]
  have p0 : ∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at lie_bracket_matrix_intertwine
  have hat : EtaleSolution (combined_coordinate e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [h_arg_13198], Bool.forall_bool.2
    ⟨⟨combine_arithmetic_bounds.1, n0, fun c => by simp only [pair_condition_1, u1]; rfl⟩, h_le_115.1, (PolynomialSubfields.frame_representative_congr z f1 m1 c₀).1.1 n0, fun c => by simp only [pair_condition_1, mem_subfield_of_algebraic_sequence]; rfl⟩⟩
  have his : ∀ X, Is (combined_coordinate e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [h_arg_12210, pair_condition_1, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 ((p2 τ f2).symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, pair_condition_1, pair_condition_1]⟩, fun c => by rw [yz, pair_condition_1, pair_condition_1, h_arg_9879, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (finrank ℚ k')
  obtain ⟨H, hle_101, hle_122⟩ : ∃ H : ℝ, finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ finrank ℚ k' * (B * (η + 1)) :=
    ⟨finrank ℚ k' * ((a + 1) * (η + 1)), mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a.cast_nonneg eta_pos]) d0, by
      have : ((m * ((C.r 3 + 6) * (a + 1)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 hB
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) d0)
      push_cast; ring⟩
  have d1 := mul_nonneg d0 eta_pos
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, logHeight₁ (u j c) ≤ H := Bool.forall_bool.2 ⟨fun c => (hs c (.refl ℂ) k' _ (u1 c)).trans (by linarith),
    fun c => (hs c τ k' _ ((mem_subfield_of_algebraic_sequence c).trans (f2 c).symm)).trans (by linarith)⟩
  have hd : ∀ c, logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := log_height_add_le_of_finrank_le (H := H) (by linarith) (u false c) (-u true c)
    rw [logHeight₁_neg, ← sub_eq_add_neg] at a
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose σ successor_submodule_condition g1 g2 _ un mem homogeneous_relation_matrix using hQ
  have lt : ∀ (O : ValuationSubring ℂ) h, ∀ b ∈ k', b ∈ O → O.valuation (b - σ O h b) < 1 := fun O h b c d => by
    rw [Valuation.map_sub_swap]; exact successor_submodule_condition O h b (SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 _ c) d
  have lt_one_of_mul_lt_1 : ∀ O, s O → ∀ c, O.valuation (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c - exists_intermediate_field_with_indep_generators (C.θ 3) c₀ x' c) < 1 := fun O h c =>
    g2 O h c ▸ lt O h _ (h_loc_6929 c) (mem O h c)
  have coordinate_exponent_2 : ∀ O, s O → ∀ i, (y' i : ℂ) ∈ O := fun O h => by
    have mollify_support_and_fderiv := fun c => (O.valuation_le_one_iff _).1 (lt_one_of_mul_lt_1 O h c).le
    refine szp_100 (fun x => (x : ℂ) ∈ O) (zero_mem _) (by simpa [u1, mem_subfield_of_algebraic_sequence] using mollify_support_and_fderiv c₁) (SiegelGeometry.ArithmeticMatrixTheory.is_integral_div_pow_of_chart _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem O h c, fun c => by simpa [mem_subfield_of_algebraic_sequence] using sub_mem (mem O h c) (mollify_support_and_fderiv c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt O h _ (prod_mem fun c _ => h_loc_6929 c) (prod_mem (t := T) fun c _ => mem O h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un O h, inv_one]
      · rw [p2 _ (g2 O h), ← sub_sub_cancel (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) (σ O h _),
          Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un O h).symm), un O h, inv_one]
    · simpa [u1, mem_subfield_of_algebraic_sequence] using div_le_one_of_le₀ (homogeneous_relation_matrix O h c) zero_le
  refine ⟨combined_coordinate e c₀ true, (cond · x' y), k', ‹_›, y', le, rfl, hat, by rwa [yz], rk, pointed_extension_bound (szp_100 (logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((log_height_le_finrank_mul_2 _ (one_mem _) one_ne_zero (analytic_image_zero_one.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [logHeight₁_inv]; linarith [log_height_prod_le_1 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, log_height_div_le_1 (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [logHeight₁_zero]; linarith) (·.elim)) hle_122, fun P _ => ⟨his P, fun O h => ⟨coordinate_exponent_2 O h,
      by simpa [yz, u1, mem_subfield_of_algebraic_sequence] using lt_one_of_mul_lt_1 O h c₁⟩, fun l Y Λ lp _ DedekindArithmetic_10 => ?_⟩⟩
  obtain ⟨M, M0, FreeGradedGenerators, hM⟩ := exists_uniform_etale_bound _ _ _ P τ u₁ hat (map_of_bound_le (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 _ (y' i).2) m1 l Y Λ lp.pos DedekindArithmetic_10
  refine ⟨M, M0, FreeGradedGenerators.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)),
    fun v operator_relations_of_anticommutation => (hM v operator_relations_of_anticommutation).imp fun v' hM O O' h _ n e' => ?_⟩
  obtain ⟨σ', h_arg_10276, hσ'⟩ := blo_104 k' O O' (σ O h) e'.symm (successor_submodule_condition O h)
  exact hM O' σ' (valuation_nat_eq_one_of_comap_eq e' n) (fun i => (e'.ge (coordinate_exponent_2 O h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) h_arg_10276
    ((hσ' _ rational_box_approximation_of_definable_1 ((g1 O h).symm ▸ rational_box_approximation_of_definable_1)).trans (g1 O h)) fun c => by
      simp only [pair_condition_1, u1, mem_subfield_of_algebraic_sequence, hσ' _ (h_loc_6929 c) ((g2 O h c).symm ▸ h_mem_1187 c), g2 O h c]
theorem finite_condition_of_arithmetic_valuation_1 (wt : is_admissible_matrix.galois_equivariant_correspondence_growth.FiniteVariableFamily) (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) (zeta : PolynomialMethods.analytic_descent_1.bounded_degree_extension_containing_integral) (fr : PolynomialMethods.analytic_descent_1.continuous_measure_condition) (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (blo_104 : SiegelGeometry.weighted_degree_sequence_condition.polynomial_arithmetic_valuation_condition) : ArithmeticAlgebra.R.boolean_condition true := by
  intro D C ζ z m₀ R prime_dvd_of_deriv_eq_zero_of_residue_eq_zero exi_122
  have complex_linear_part_basis := PolynomialMethods.analytic_descent_1.complex_linear_part_basis
  classical
  have definable_vector_combination : PolynomialMatrix_4.ContainsSpecialLinear_1 R := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.1
  have exists_integral_commutator_expansion := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.1
  obtain ⟨a, skew_adjoint_of_hermitian_contraction, a0, ho, fx, exists_bounded_conjugate_fields⟩ := zeta ζ R definable_vector_combination z.1 prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2.2.1
  have cl := exists_uniform_analytic_matrix_constant uniform_points_of_local_bounds_2 (fr D C ζ z m₀ R prime_dvd_of_deriv_eq_zero_of_residue_eq_zero exi_122) blo_104 z (Fintype.equivFin _).toEmbedding ho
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
  obtain ⟨d, period_lattice_transform, hd⟩ := PolynomialMatrix_4.period_lattice.ex <| PolynomialMatrix_4.period_lattice.const (m * ((C.r 3 + 6) * (a + 1)) + C.r 3 * (2 ^ C.r 3 * C.r 3) + a)
  refine ⟨m, d + c, u (PolynomialMatrix_4.exists_alg_hom_of_relations 2 map_mod_principal), u (PolynomialMatrix_4.up (by rw [period_lattice_transform]; exact PolynomialMethods.analytic_descent_1.map_bilinear_expression definable_vector_combination : _ ≤ PolynomialMatrix_4.E 1 c)), fun y y' k _ ξ P pt h_le_115 BinaryPolynomial_1 => ?_⟩
  clear period_lattice_transform map_mod_principal skew_adjoint_of_hermitian_contraction exists_integral_commutator_expansion exi_122 u
  obtain ⟨k₁, _, le, rational_box_approximation_of_definable_1, r⟩ := exists_bounded_conjugate_fields k
  replace hd := (hd P BinaryPolynomial_1).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have eta_pos := tuple_height_nonneg_1 ξ
  have key : LatticeSpanningWitness k (SubspaceDivisorData C ζ m₀ m (d + c) B (ht ξ) k y) B (ht ξ / P + B) fun O => ¬ CoprimeTripleSequence C y O ∧
      is_admissible_matrix.galois_equivariant_correspondence_growth.matrix_subspace_map_condition (is_admissible_matrix.galois_equivariant_correspondence_growth.definable_coordinate_bounds (C.θ 3 y)) (is_admissible_matrix.galois_equivariant_correspondence_growth.definable_coordinate_bounds (C.θ 3 y')) O ∧ y' ∉ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {y} := by
    refine (LatticeSpanningWitness.lattice_spanning_witness_of_partition (W := SubspaceDivisorData C ζ m₀ m c B (ht ξ) k y) wt (differential_height_nat_cast wt a0) (LatticeSpanningWitness.homogeneous_ideal_linear_specialization wt
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × Fin (C.r 3)) (fun i O => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        has_maximal_galois_displacement ζ (exists_intermediate_field_with_indep_generators (C.θ 3) i.1 y) (exists_intermediate_field_with_indep_generators (C.θ 3) i.1 y') i.2.1 i.2.2 O) le_rfl (fun O _ b => ?_) fun i ⟨O, b⟩ => .tendsto_of_flat_valuation_transfer wt
      (cl y y' k k₁ _ _ _ _ _ B pt.1 h_le_115 eta_pos (finite_feature_height_bound h0 pt _) le rational_box_approximation_of_definable_1 (r.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)))
        b.1 b.2.1 (by omega) ⟨O, b⟩ fun O b => b.2.2))).mono (fun s h => h.mono eta_pos le_rfl (Nat.le_add_left _ _)) ?_ ?_
    · obtain ⟨⟨reduction_of_canonical_height_hypotheses, ⟨σ, successor_submodule_condition, mv⟩, no⟩, va⟩ := b
      obtain ⟨c₀, n0, mem⟩ := exists_chart_for_parameter_fiber C pt.1.1 O
      obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) = 1 := by
        by_contra! q
        exact reduction_of_canonical_height_hypotheses ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩
      have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
      obtain ⟨c₁, homogeneous_relation_matrix⟩ := Finite.exists_max fun c => O.valuation (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c - exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y' c)
      refine ⟨(c₀, T, c₁), n0, hT, σ, successor_submodule_condition, fx O σ (exists_adjoin_coeffs_of_valuation_cover va) successor_submodule_condition, fun c => (congrFun mv (c, c₀)).symm, fun e => no ?_, un, mem, homogeneous_relation_matrix⟩
      have q : ∀ c, C.θ 3 y c / C.θ 3 y c₀ = C.θ 3 y' c / C.θ 3 y' c₀ := fun c => by
        have := homogeneous_relation_matrix c
        rwa [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      have n1 : C.θ 3 y' c₀ ≠ 0 := fun h => one_ne_zero ((div_self n0).symm.trans ((q c₀).trans (by rw [h, div_zero])))
      obtain ⟨γ, g, h⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y pt.1.1 y' h_le_115.1).1 ⟨C.θ 3 y' c₀ / C.θ 3 y c₀, div_ne_zero n1 n0,
        funext fun c => by rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, q c, div_mul_cancel₀ _ n1]⟩
      exact ⟨γ, g, y, rfl, h⟩
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, mul_one]
      omega
    · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
      have := div_nonneg eta_pos P.cast_nonneg
      linarith
  obtain ⟨F, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := key
  exact ⟨F, f1, differential_height_data_mono f2 (fun O b => ⟨⟨fun q => b.1.1 q rfl, b.2.1 rfl⟩, b.2.2⟩) le_rfl, map_ring_bifiltration_exp_mul_exp⟩
end finite_scale_index.H.U.AffineLieDomainMap
