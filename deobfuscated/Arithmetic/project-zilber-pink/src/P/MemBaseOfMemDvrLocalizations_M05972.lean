import P.TrdegOfIndependentCoordinatePolynomial_M34713
import P.TendstoOfFlatValuationTransfer_M98760
import P.ArithmeticPointMono_M80829
import P.AnalyticAtMatrixOf_M58825

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField
attribute [local irreducible] PolynomialMethods.A
theorem siegel_geometry_of_local_compatibility : PolynomialMethods.H.theta_valuation_of_lie_and_matrix_hypotheses := by
  intro count_le_succ_height_mul_pi exists_integral_tuple_nonvanishing cls s1 s2 S D ζ valuation_filtration_piece m₀ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero operator_relations_of_anticommutation exi_122 cont_diff_at_smul_fderiv_apply
  have definable_vector_combination := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.derivation_eq_on_transcendence_basis.exi_138
  choose m c map_mod_principal qc sp using fun t => (show PolynomialMethods.analytic_descent_1.coordinate_neighborhood t by cases t; exacts [s2, s1]) D _ ζ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.dou_100 m₀ valuation_filtration_piece prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero exi_122 operator_relations_of_anticommutation
  choose e matrix_intertwines_complexification he using fun t => PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.up (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound exi_122) (map_mod_principal t) (qc t) (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition cont_diff_at_smul_fderiv_apply))
  choose d period_lattice_transform hd using fun t => PolynomialMatrix_4.period_lattice.ex <| ((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow (c t)).add (PolynomialMatrix_4.period_lattice.const 1)).add
    ((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow (c t)).mul ((((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow (c t)).mul (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow (c t))).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).pow (e t)))
  replace period_lattice_transform : ∀ t, d t ≤ PolynomialMethods.A 340 valuation_filtration_piece := fun t => by
    rw [period_lattice_transform]
    have := qc t
    have := matrix_intertwines_complexification t
    exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := period_lattice_transform true
    have := period_lattice_transform false
    exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun exists_bezout_on_zero_locus s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((count_le_succ_height_mul_pi D U y (finite_scale_index.L.lie_compatible_of_small_range a1)).2.1 N).1 den
  have exists_symplectic_action_with_shift : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have analytic_at_of_local_condition := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have eta_pos := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have BinaryPolynomial_1 : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := exists_ring_model_of_galois_rat_func (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (CoprimeTripleSequence (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, preserves_tagged_data O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPosition_1 (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ CoprimeTripleSequence (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, ack_lower_bounds, n⟩ := exists_integral_tuple_nonvanishing k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, ack_lower_bounds, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr BinaryPolynomial_1 hk hq
    have hd := hd t P BinaryPolynomial_1
    have has_maximal_galois_displacement : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd has_maximal_galois_displacement
    have bounded_ideal_neighborhood := Nat.mul_le_mul has_maximal_galois_displacement has_maximal_galois_displacement
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P bounded_ideal_neighborhood
    have mem_subfield_of_algebraic_sequence : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos has_maximal_galois_displacement (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have weighted_value_condition : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 has_maximal_galois_displacement
    have wei_121 : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := LatticeSpanningWitness.bound_of_disjoint_prime_supports (W := SubspaceDivisorData (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩
        refine ((he t I x k' y' U N _ v r w evr_100 (auxiliary_height_bound _ mem_subfield_of_algebraic_sequence).1 blm_100 ⟨a1, a2⟩ pr (BinaryPolynomial_1.trans u1) (def_100.trans mem_subfield_of_algebraic_sequence)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (auxiliary_height_bound _ mem_subfield_of_algebraic_sequence).2).resolve_left fun h => exists_bezout_on_zero_locus (polynomial_valuation_bound_mono h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have spe_100 : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith
end finite_scale_index.H.U
namespace finite_scale_index.lie_matrix_subgroup.Int_100
open Matrix Complex finite_scale_index.IsHypersurfacePresentation finite_scale_index.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data ArithmeticHypotheses complex_set_radius_condition homogeneous_pullback_vanishing exists_invariant_of_bounded_degree hol_101 Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings GeneratedSublattice IsFractionFieldImage group_map_condition Isr_100)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
attribute [local irreducible] PolynomialMethods.A
theorem exists_bounded_log_parameter {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (sz : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.H.theta_valuation_specialization S D c) (inv_product_pos_and_le_inv_mul_pow : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.H.valuation_level_without_equivariant_orbit S D c) :
    ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.theta_frame_condition_2 (S.C D) c := by
  obtain ⟨c, q, sz⟩ := sz
  obtain ⟨c', q', inv_product_pos_and_le_inv_mul_pow⟩ := inv_product_pos_and_le_inv_mul_pow
  refine ⟨(c + 2) * (c' + 3), by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination,
    fun y k N hk hN => or_iff_not_imp_right.2 fun no => ?_⟩
  obtain ⟨k₀, g⟩ := exists_normalized_general_position_point hk
  haveI := hk.2.1
  haveI := g.1.2.1
  haveI : NumberField k₀ := {}
  have d0 : (Module.finrank ℚ k₀ : ℝ) ≤ Module.finrank ℚ k := Nat.cast_le.2 (IntermediateField.finrank_le_of_le_right (g.2 k hk))
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have l1 : 1 ≤ Real.log (3 * N) := by
    obtain ⟨_, -, -, n, -⟩ := hN
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have tez_100 := le_mul_of_one_le_right (zero_le_one.trans d1) l1
  have twm_100 := le_mul_of_one_le_left (zero_le_one.trans l1) d1
  rw [pow_mul] at no ⊢
  obtain ⟨a1, a2⟩ : Module.finrank ℚ k₀ + Real.log (3 * N) + 2 ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) ∧
      2 * ((Module.finrank ℚ k₀ : ℝ) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) := by
    have u := pow_le_pow_left₀ (by positivity) (add_le_add (d0.trans tez_100) (le_refl 2)) c
    generalize Module.finrank ℚ k * Real.log (3 * N) = W at tez_100 twm_100 u ⊢
    have u1 : 1 ≤ (W + 2) ^ c := one_le_pow₀ (by linarith)
    have mem_subfield_of_algebraic_sequence : 2 * W + 2 ≤ (W + 2) ^ 2 := by nlinarith
    rw [pow_add]
    exact ⟨by nlinarith, by nlinarith⟩
  generalize (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) = A at no a1 a2 ⊢
  have A2 : 2 ≤ A := by linarith [(Module.finrank ℚ k₀).cast_nonneg (α := ℝ)]
  have A1 : 1 ≤ A ^ c' := one_le_pow₀ (by linarith)
  obtain ⟨η, h⟩ := exists_arithmetic_point g.1
  have st : ∀ n : ℕ, (S.C D).arithmetic_point_condition k₀ y (η * (1 / 2) ^ n + A * (A ^ c' + 1)) := fun n => by
    induction n with
    | zero => exact arithmetic_point_mono h le_rfl (by rw [pow_zero, mul_one]; exact le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      refine arithmetic_point_mono (sz y k₀ _ g.1 ((inv_product_pos_and_le_inv_mul_pow y k₀ N _ A g hN ih a1).resolve_right fun ⟨U, X, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ =>
        no ⟨U, X, evr_100, blm_100, def_100, par_102, auxiliary_height_bound.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩)) le_rfl ?_
      have := ih.1
      refine (mul_le_mul_of_nonneg_right ((le_div_iff₀' two_pos).2 a2) (by positivity)).trans_eq ?_
      field_simp
      ring
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul η).eventually_lt_const
    (by rw [mul_zero]; exact one_pos)).exists
  refine arithmetic_point_mono (st n) (g.2 k hk) ?_
  have : 4 * A ≤ A ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 A2) (sq_nonneg (A + 1))]
  rw [pow_add]
  nlinarith
theorem exists_prime_polynomial_preimage {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {c c' : ℕ} (h : PolynomialMethods.theta_frame_condition_2 C c) (l : c ≤ c') : PolynomialMethods.theta_frame_condition_2 C c' := fun y k N a b => by
  have : 0 ≤ Real.log (3 * N) := by exact_mod_cast Real.log_natCast_nonneg (3 * N)
  have e := pow_le_pow_right₀ (show 1 ≤ Module.finrank ℚ k * Real.log (3 * N) + 2 from
    one_le_two.trans (le_add_of_nonneg_left (by positivity))) l
  exact (h y k N a b).imp (arithmetic_point_mono · le_rfl e) fun ⟨U, X, p, q, r, s, t⟩ => ⟨U, X, p, q, r, s, t.trans e⟩
theorem mem_base_of_mem_dvr_localizations : PolynomialMethods.H.even_theta_relation_condition_2 := fun S D _ definable_vector_combination sz inv_product_pos_and_le_inv_mul_pow => let ⟨_, q, h⟩ := exists_bounded_log_parameter definable_vector_combination S D sz inv_product_pos_and_le_inv_mul_pow; exists_prime_polynomial_preimage h q
theorem log_height_le_finrank_mul_2 : PolynomialMethods.H.weighted_degree_of_theta_and_valuation_data := fun operator_relations_of_anticommutation finite_family_condition_holds_5 inv_product_pos_and_le_inv_mul_pow ht S D R i => by
  have definable_vector_combination := i.derivation_eq_on_transcendence_basis.exi_138
  have u : R ≤ PolynomialMethods.A 20 R := PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl
  obtain ⟨ζ, a, z, e, m, b, cont_diff_at_smul_fderiv_apply⟩ := finite_family_condition_holds_5 D _ R definable_vector_combination i.r i.cl i.cont_diff_at_smul_fderiv_apply
  exact exists_prime_polynomial_preimage (ht S D (PolynomialMethods.A 380 R) (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination) (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition i.sz) (PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (inv_product_pos_and_le_inv_mul_pow S D ζ _ m ⟨i.derivation_eq_on_transcendence_basis.up u, z, ⟨PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination, i.r.trans u, a, PolynomialMethods.H.exists_stable_lattice_span i.cl u⟩,
    PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition i.scaled_det_eq_of_mem_span, PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition i.pairing_bound_of_geometric_decay, e⟩ (operator_relations_of_anticommutation S D) (b.trans u) (PolynomialMethods.NumberFieldPolynomials_5.analytic_at_of_local_condition cont_diff_at_smul_fderiv_apply)))) (PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add.le.trans (PolynomialMethods.NumberFieldPolynomials_5.level_bound_mono (by decide)))
end finite_scale_index.lie_matrix_subgroup.Int_100
