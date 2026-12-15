import P.ExistsQuadraticLieSeparator_M41317
import P.MemOfAlgebraicImageMem_M28994
import P.DifferentialHeightOfCover_M89864
set_option autoImplicit false
noncomputable section

section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}
open NumberField
open SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1 (Int_100)
set_option maxHeartbeats 600000 in
theorem valuation_bound_of_admissible_weight (local_section_compatible : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (h0 : integral_differential_tensor_lattice) : local_valuation_comparison → period_intertwining_of_etale_solution → local_valuation_hypothesis_4 → differential_height_or_witt_bound → SiegelGeometry.weighted_degree_sequence_condition.polynomial_arithmetic_valuation_condition → FiniteVariableFamily → admissible_weight → uniform_lift_of_level_without_equivariance := by
  intro hC h1 uniform_points_of_local_bounds_2 operator_relations_of_anticommutation blo_104 wt hM g M lw r R₀ hB₀ hg₀ hr₀ h_loc_3537 h_arg_2300
  have M0 := level_pos lw
  classical
  obtain ⟨m, I, h_arg_6725, hI⟩ := exists_joint_coordinate_assignment g r M
  have h_loc_22430 := differentiable_function_integral_estimate.R.card_admissible_matrices_le hB₀ hg₀ hr₀ h_loc_3537
  have h_loc_21674 := differentiable_function_integral_estimate.R.card_relation_witnesses_le hB₀ hg₀ h_loc_3537
  have h_le_2101 : m ≤ PolynomialMatrix_4.E 2 R₀ := (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hB₀ ?_) (by norm_num); rw [h_arg_6725]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))
  clear h_arg_6725
  obtain ⟨C, c, h_arg_5875, h_le_2009, hC⟩ := hC g r M m lw _ (hB₀.E 2) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 hg₀) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 hr₀) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 h_loc_3537) h_le_2101
    (h_arg_2300.mono (PolynomialMatrix_4.le_expansion _ _))
  rw [PolynomialMatrix_4.exp_iterate_add] at h_arg_5875 h_le_2009 hC
  obtain ⟨N₀, h_arg_337, diag⟩ := bounded_lift_arithmetic_action local_section_compatible l g r
  obtain ⟨c', 𝒯, g_of_lefschetz_and_symmetric_operators, -⟩ := lw.2.1 g (.inl rfl)
  have combine_algebra_blocks := hM g r M c' 𝒯 g_of_lefschetz_and_symmetric_operators
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (FiniteRelationWitnesses g M × Finset (is_admissible_complex_matrix g r M) × is_admissible_complex_matrix g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (is_admissible_complex_matrix g r M) = q := ⟨_, rfl⟩
  have h_loc_14365 : n ≤ PolynomialMatrix_4.E 2 R₀ := (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hB₀ ?_) (by norm_num); rw [← hn, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))
  rw [hq] at h_loc_22430
  obtain ⟨component_mul_projection_apply, h_arg_1776, h_mem_2474⟩ := ((((PolynomialMatrix_4.period_lattice.const 2).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).mul (PolynomialMatrix_4.period_lattice.const (n * (m * (q + 6))))).add (PolynomialMatrix_4.period_lattice.const 2)).ex
  have h_le_792 : component_mul_projection_apply ≤ PolynomialMatrix_4.E 70 R₀ := (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 2) hB₀ ?_) (by norm_num); rw [h_arg_1776]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))
  obtain ⟨e, h_arg_3865, he⟩ := PolynomialMatrix_4.period_lattice.ex <| (PolynomialMatrix_4.period_lattice.const (M + 1 + N₀)).add ((PolynomialMatrix_4.period_lattice.const (n + 1)).mul
    (((((PolynomialMatrix_4.period_lattice.const 2).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).mul (PolynomialMatrix_4.period_lattice.const (n * (m * (q + 6))))).add (PolynomialMatrix_4.period_lattice.const 2)).pow c))
  refine ⟨2 * e, (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 68) hB₀ ?_) (by norm_num); rw [h_arg_3865, h_arg_337]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)),
    fun A A2 => ?_⟩
  clear h_arg_3865 h_arg_337 h_arg_1776 h_loc_22430 h_loc_21674 h_le_2101 h_arg_5875 h_le_2009 h_loc_14365
  obtain ⟨a, h_arg_13691, a2, a1, top⟩ := exists_ceiling_power_bound A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have wei_121 : (0 : ℝ) ≤ (P : ℝ) ^ c := pow_nonneg (Nat.cast_nonneg _) _
  have tez_100 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := mul_nonneg (Nat.cast_nonneg _) wei_121
  have twm_100 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have analytic_tensor_entry : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, h_arg_5265, hC⟩ := hC P (by omega)
  refine ⟨B, h_arg_13691 ▸ PolynomialMatrix_4.up (differentiable_function_integral_estimate.R.shift (hB₀.E 70) (PolynomialMatrix_4.exp_bound_mono (by norm_num) _) h_le_792
    ((hP.symm.trans_le (h_mem_2474 a a2)).trans Nat.lt_two_pow_self.le) h_arg_5265), fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
  clear h_arg_5265 h_le_792 h_mem_2474
  have h_loc_19828 := ht_nonneg_of_number_field y
  have t0 : 0 ≤ ht y / A := by positivity
  have emp : T' ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T) → DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧
      (witt_lift_valuation_level_condition M T' O ∧ ¬ Gal_100 M ⊥ T' O) ∧ (T' ∉ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T) ∨ Gal_100 M 𝔲 T' O)) (ht y / A + A ^ (2 * e)) :=
    fun h => differential_height_of_empty (by positivity) fun O ⟨_, p, q⟩ => q.elim (· h) fun ⟨χ, x, _, t⟩ =>
      p.2 ⟨χ, x, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [map_mod_principal], t⟩
  by_cases eq : definable_coordinate_bounds (is_admissible_matrix.co M T') = definable_coordinate_bounds (is_admissible_matrix.co M T)
  · obtain ⟨x, hx⟩ := (combine_algebra_blocks.off T hy.1).2 none
    obtain ⟨γ, g1, g2⟩ := combine_algebra_blocks.sep T hy.1 T' hy'.1 (homogeneous_of_coordinate_eq (fun z => hx (congrFun z _)) eq)
    exact ⟨.inr (g2 ▸ diag 𝔲 γ _ (germ_computable_of_mem l g1) (by linarith) T hy.1), .inl (emp ⟨γ, g1, T, mem_analytic_sequence_of_transform _ hy.1, g2⟩)⟩
  by_cases out : ∃ t, LatticeSpanningWitness (M := M) 𝔲 (P ^ c) B T T' (.inl t)
  · obtain ⟨t, o⟩ := out
    obtain ⟨nb, 𝔫, n1, -, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, γ, g1, T₁, g2, lift_compatibility_of_intertwining⟩ := lattice_spanning_witness_mono o (by linarith : (P : ℝ) ^ c ≤ A ^ (2 * e))
    refine ⟨.inr nb, or_iff_not_imp_left.2 fun h => ⟨𝔫, n1, polynomial_bound_by_sixth_power, fun s => h (emp ?_), power_growth_estimate_of_le_pow⟩⟩
    have := evaluation_transfer_of_complex_tuple local_section_compatible l (germ_computable_of_mem l g1) 𝔲 hy'.1 (s g2)
    rw [← lift_compatibility_of_intertwining] at this
    exact ⟨γ⁻¹, inv_mem g1, _, ⟨matrix_action_mem_of_maps_le local_section_compatible l (germ_computable_of_mem l g1) hy'.1, by simpa using neg_mem this.2⟩,
      (inverse_action_action local_section_compatible l (germ_computable_of_mem l g1) hy'.1).symm⟩
  obtain ⟨H, hb, hH⟩ := height_tuple_le y
  have alg : ∀ x : k, IsAlgebraic ℚ (x : ℂ) := fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  have map_zeta_ratio_inv_action : galois_equivariant_correspondence_growth.dou_100 M ^ (8 * M ^ 2) = 1 := SiegelGeometry.weighted_degree_sequence_condition.R.ex_reciprocal_pow_eq_one M0
  have h_ne_zero_678 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ i, DifferentialHeightData k (maximal_valuation_difference y y' i) ((m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) := by
    rintro ⟨c₀, U, c₁⟩
    by_cases ex : ∃ O, maximal_valuation_difference y y' (c₀, U, c₁) O
    swap
    · exact differential_height_of_empty (by positivity) (not_exists.1 ex)
    obtain ⟨O₁, v₁, tr, ne, -, un₁, -, σ₁, i₁, s₁⟩ := ex
    obtain ⟨u, hu₁⟩ : ∃ u : is_admissible_complex_matrix g r M → k, ∀ x, y (x, none, c₀) = u x := ⟨_, fun _ => rfl⟩
    obtain ⟨u', hu₂⟩ : ∃ u' : is_admissible_complex_matrix g r M → k, ∀ x, y' (x, none, c₀) = u' x := ⟨_, fun _ => rfl⟩
    have map_partial_sum : ∀ x, (u x : ℂ) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T x := fun x => hu₁ x ▸ hy.2.2 _
    have h_loc_10464 : ∀ x, (u' x : ℂ) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T' x := fun x => hu₂ x ▸ hy'.2.2 _
    have bu : ∀ x, finite_feature_condition H (u x) 1 := fun x => hu₁ x ▸ hb _
    replace s₁ : ∀ x, σ₁ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s₁ _
    have h_loc_6137 : ∀ x, finite_feature_condition H (u' x) 1 := fun x => ⟨(bu x).1, (conjugate_coordinate_estimate h0 σ₁ (s₁ x)).trans_le (bu x).2⟩
    simp only [hu₁, hu₂] at ne un₁
    have h_loc_12120 : ∀ x ∈ U, u' x ≠ 0 := fun x h z => by simpa [z] using un₁ x h
    have u0 : ∀ x ∈ U, u x ≠ 0 := fun x h z => h_loc_12120 x h (by simpa [z] using (s₁ x).symm)
    obtain ⟨x₀, hx₀⟩ := tr.2 none
    have d : is_admissible_matrix.co M T (none, c₀) ≠ 0 := fun z => u0 _ hx₀ (Subtype.ext ((map_partial_sum _).trans (by rw [F.exists_intermediate_field_with_indep_generators, z, div_zero]; rfl)))
    have d' : is_admissible_matrix.co M T' (none, c₀) ≠ 0 := fun z =>
      h_loc_12120 _ hx₀ (Subtype.ext ((h_loc_10464 _).trans (by rw [F.exists_intermediate_field_with_indep_generators, z, div_zero]; rfl)))
    have z0 : u c₁ - u' c₁ ≠ 0 := sub_ne_zero.2 ne
    obtain ⟨ξ, yz, h_arg_13198, h_arg_12210, h_arg_6610, pair_condition_1, h_arg_1321, h_arg_9879, -, szp_100⟩ := hI k (u c₁ - u' c₁) ⟨_, hy.2.1⟩ (∏ x ∈ U, u x)⁻¹
      (∏ x ∈ U, u' x)⁻¹ u u' (fun x => (u x - u' x) / (u c₁ - u' c₁)) fun _ => 0
    have hat : EtaleSolution I c₀ T T' fun i => ξ i :=
      ⟨hy.1, hy'.1, d, d', by simp only [h_arg_13198], fun x => ⟨by simp only [pair_condition_1, map_partial_sum], by simp only [h_arg_1321, h_loc_10464]⟩⟩
    have his : Is I C P ξ (.inl (U, c₁)) := by
      refine ⟨tr, ?_, ?_, by rw [yz, pair_condition_1, h_arg_1321], fun x => by rw [yz, pair_condition_1, h_arg_1321, h_arg_9879, mul_div_cancel₀ _ z0]⟩
      · simp only [h_arg_12210, pair_condition_1]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 u0)
      · simp only [h_arg_6610, h_arg_1321]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 h_loc_12120)
    have h_loc_24207 : Is I C P (fun i => (ξ i : ℂ)) (.inl (U, c₁)) :=
      ⟨tr, by simpa using congrArg (algebraMap k ℂ) his.2.1, by simpa using congrArg (algebraMap k ℂ) his.2.2.1,
        congrArg (algebraMap k ℂ) his.2.2.2.1, fun x => congrArg (algebraMap k ℂ) (his.2.2.2.2 x)⟩
    have h_loc_2371 : O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) = 1 := by
      obtain ⟨j, hj⟩ : 8 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
      have le : ∀ x : ℕ, O₁.valuation (x : ℂ) ≤ 1 := fun x => (O₁.valuation_le_one_iff _).2 (natCast_mem O₁ x)
      refine le_antisymm (le _) ?_
      have : O₁.valuation ((M : ℂ) ^ 3) = O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) * O₁.valuation (j : ℂ) := by
        rw [← map_mul, pow_succ' _ 2]; congr 1; nth_rewrite 1 [hj]; push_cast; ring
      rw [map_pow, v₁, one_pow] at this
      exact this.trans_le (mul_le_of_le_one_right' (le j))
    obtain ⟨μ, mk, -⟩ := uniform_points_of_local_bounds_2 g r M lw σ₁ c₀ T hy.1 T' hy'.1 d (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.map_root_of_unity_of_valuation_one i₁ h_loc_2371 map_zeta_ratio_inv_action) fun x => by rw [← map_partial_sum, ← h_loc_10464, s₁]
    have exponents : U.card ≤ q + 6 := (hq ▸ Finset.card_le_univ U).trans (Nat.le_add_right _ _)
    refine differential_height_data_mono ((hC I c₀ _ T T' 𝔲 k ξ hat his (by rwa [yz]) hu (operator_relations_of_anticommutation g r σ₁ T T' μ 𝔲 mk hu).1).resolve_left
      fun o => out ⟨_, o⟩) ?_ (add_le_add_left (div_le_div_of_nonneg_right (hH m (q + 6) ξ (szp_100 (finite_feature_condition H · (q + 6))
        (((bu _).fg_adjoin_and_is_transcendence_basis (h_loc_6137 _)).mono (by omega)) ((bu c₁).weight_pairing_pos (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.log_height_root_of_unity_1 h_ne_zero_678 (Subtype.ext map_zeta_ratio_inv_action)) _)
        (((bu c₁).witt_filtration_finset_prod U bu).exi_104.mono exponents) (((bu c₁).witt_filtration_finset_prod U h_loc_6137).exi_104.mono exponents) (fun x => (bu x).mono (by omega))
        (fun x => (h_loc_6137 x).mono (by omega)) (fun x => (((bu x).fg_adjoin_and_is_transcendence_basis (h_loc_6137 x)).hol_100 ((bu _).fg_adjoin_and_is_transcendence_basis (h_loc_6137 _))).mono (by omega))
        fun _ => (bu c₁).weight_pairing_pos Height.logHeight₁_zero _)) (Nat.cast_nonneg _)) _)
    rintro O ⟨h_loc_22997, -, -, m', exists_period_isogeny_data, homogeneous_relation_matrix, σ, successor_submodule_condition, s⟩
    simp only [hu₁, hu₂] at m' exists_period_isogeny_data homogeneous_relation_matrix
    replace s : ∀ x, σ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s _
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => mem_of_algebraic_image_mem successor_submodule_condition (alg _) (s x ▸ m' x)
    have lt : ∀ x, O.valuation ((u x : ℂ) - u' x) < 1 := fun x => by
      rw [Valuation.map_sub_swap, ← s]; exact successor_submodule_condition _ (alg _) (mem x)
    have un : ∀ x ∈ U, O.valuation (u x : ℂ) = 1 := fun x h => by
      rw [← sub_add_cancel (u x : ℂ) (u' x), Valuation.map_add_eq_of_lt_right _ (by rw [exists_period_isogeny_data x h]; exact lt x), exists_period_isogeny_data x h]
    have coordinate_exponent_2 : ∀ i, (ξ i : ℂ) ∈ O := by
      refine szp_100 (fun x => (x : ℂ) ∈ O) (sub_mem (mem _) (m' _))
        ((O.valuation_le_one_iff _).1 (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.eval_residue_eq_zero O h_ne_zero_678 map_zeta_ratio_inv_action).le) ?_ ?_ mem m' (fun x => ?_) fun _ => zero_mem O
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one un]
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one exists_period_isogeny_data]
      · rw [← O.valuation_le_one_iff]; simpa using div_le_one_of_le₀ (homogeneous_relation_matrix x) zero_le
    refine ⟨coordinate_exponent_2, by rw [yz]; exact lt c₁, fun O' e p j pp subset_polynomial _ vp => ?_⟩
    obtain ⟨σ', h_arg_10276, hσ'⟩ := blo_104 k O O' σ e.symm successor_submodule_condition
    refine h1 g r M m lw I c₀ _ T T' _ C P 𝔲 (p ^ j) O' σ' hat h_loc_24207 (fun i => alg _) hu
      (pp.odd_of_ne_two (by omega)).pow (by rw [map_mul, valuation_one_of_restriction e h_loc_22997, Nat.cast_pow, map_pow, vp, one_pow, one_mul])
      (fun i => ?_) h_arg_10276 fun x => ?_
    · have : ξ i ∈ O.comap (algebraMap k ℂ) := coordinate_exponent_2 i
      rwa [← e] at this
    · simp only [pair_condition_1, h_arg_1321]
      exact (hσ' _ (u x).2 (s x ▸ (u' x).2)).trans (s x)
  have main : DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O ∧ witt_lift_valuation_level_condition M T' O ∧ ¬ Gal_100 M ⊥ T' O)
      (ht y / A + A ^ (2 * e)) := by
    refine differential_height_data_mono ((wt k).1 _ Finset.univ (fun o : Option _ => o.elim (fun O => O.valuation (M : ℂ) < 1) (maximal_valuation_difference y y'))
      (fun o => o.elim (Real.log M) fun _ => (m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) _ ?_ fun O _ h => ?_)
      (fun _ h => h) ?_
    · rintro (_ | i) -
      exacts [(wt k).2.1 M M0, cls i]
    · rcases ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt with v | v
      · obtain ⟨i, hi⟩ := nonzero_period_coefficient_comparison M0 hy hy' ((combine_algebra_blocks.off T' hy'.1).2 none) eq v h.1 h.2.1 h.2.2
        exact ⟨some i, Finset.mem_univ _, hi⟩
      · exact ⟨none, Finset.mem_univ _, v⟩
    · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      have := div_height_le_half_add_one (n := n) (w := m * (q + 6)) (P := P) h_loc_19828 A2 a1 (by omega)
      have := Real.log_le_self twm_100
      linarith
  exact ⟨.inl main, .inl (differential_height_data_mono main (fun _ h => ⟨h.1, h.2.1⟩) le_rfl)⟩
end is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
end
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}
open NumberField
open SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1 (Int_100)
set_option maxHeartbeats 600000 in
theorem field_bound_of_matrix_submodule (local_section_compatible : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (hM : admissible_weight) : local_valuation_comparison → arithmetic_valuation_growth → FiniteVariableFamily → vector_submodule_of_matrix → height_alternative_or_witt_coordinate_bound := by
  intro hC h2 wt evr_100 g M lw r R₀ hB₀ hg₀ hr₀ h_loc_3537 h_arg_2300
  classical
  have M0 := level_pos lw
  obtain ⟨m, I, h_arg_6725, hI⟩ := exists_joint_coordinate_assignment g r M
  have h_loc_22430 := differentiable_function_integral_estimate.R.card_admissible_matrices_le hB₀ hg₀ hr₀ h_loc_3537
  have h_loc_21674 := differentiable_function_integral_estimate.R.card_relation_witnesses_le hB₀ hg₀ h_loc_3537
  have h_le_2101 : m ≤ PolynomialMatrix_4.E 2 R₀ := (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 1) hB₀ ?_) (by norm_num); rw [h_arg_6725]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide))
  clear h_arg_6725
  obtain ⟨C, c, h_arg_5875, h_le_2009, hC⟩ := hC g r M m lw _ (hB₀.E 2) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 hg₀) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 hr₀) (PolynomialMatrix_4.exists_alg_hom_of_relations 2 h_loc_3537) h_le_2101
    (h_arg_2300.mono (PolynomialMatrix_4.le_expansion _ _))
  rw [PolynomialMatrix_4.exp_iterate_add] at h_arg_5875 h_le_2009 hC
  obtain ⟨integral_field_realization_norm_of_coords, n0, n1⟩ := optional_coordinate_norm_bounds r
  obtain ⟨c', 𝒯, g_of_lefschetz_and_symmetric_operators, hT⟩ := lw.2.1 g (.inl rfl)
  have combine_algebra_blocks := hM g r M c' 𝒯 g_of_lefschetz_and_symmetric_operators
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (FiniteRelationWitnesses g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (is_admissible_complex_matrix g r M) = q := ⟨_, rfl⟩
  have is_term_of_coordinate_selection := (PolynomialMatrix_4.period_lattice.const 2).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of
  have residue_comparison_coordinate_transform := (PolynomialMatrix_4.period_lattice.const (C + 1)).mul is_term_of_coordinate_selection
  have pE := is_term_of_coordinate_selection.add ((residue_comparison_coordinate_transform.mul is_term_of_coordinate_selection).mul (PolynomialMatrix_4.period_lattice.const r))
  have exists_factorial_unit_bound := (PolynomialMatrix_4.period_lattice.const q₀).mul ((PolynomialMatrix_4.period_lattice.const q₀).mul (pE.pow q))
  have ad_mul_vec_decomposition := (((PolynomialMatrix_4.period_lattice.const 2).mul pE).add (PolynomialMatrix_4.period_lattice.const 1)).mul ((PolynomialMatrix_4.period_lattice.const 1).add (residue_comparison_coordinate_transform.mul (PolynomialMatrix_4.period_lattice.const r)))
  have coordinate_components_invariant_1 := ((is_term_of_coordinate_selection.mul (exists_factorial_unit_bound.mul ((PolynomialMatrix_4.period_lattice.const m).mul ad_mul_vec_decomposition))).add pE).add (PolynomialMatrix_4.period_lattice.const 2)
  rw [hq] at h_loc_22430
  rw [hq₀] at h_loc_21674
  obtain ⟨e, h_arg_3865, he⟩ := PolynomialMatrix_4.period_lattice.ex <| (PolynomialMatrix_4.period_lattice.const (M + 1)).add ((exists_factorial_unit_bound.add (PolynomialMatrix_4.period_lattice.const 1)).mul (coordinate_components_invariant_1.pow c))
  refine ⟨2 * e, (by refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 68) hB₀ ?_) (by norm_num); rw [h_arg_3865]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.up (by with_reducible assumption) (by norm_num)) | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by with_reducible assumption)) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.max) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)),
    fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  clear h_arg_3865 is_term_of_coordinate_selection residue_comparison_coordinate_transform pE exists_factorial_unit_bound ad_mul_vec_decomposition coordinate_components_invariant_1 h_loc_22430 h_loc_21674 h_le_2101 h_arg_5875 h_le_2009
  obtain ⟨a, a2, a1, top⟩ := exists_nat_power_majorant A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, mem_subfield_of_algebraic_sequence⟩, triple_sub_one_mul_eq_zero⟩ := combine_algebra_blocks.off T hy.1
  have local_orbit_comparison := fun O p => nonzero_coefficient_witness_criterion (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 mem_subfield_of_algebraic_sequence) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top local_orbit_comparison
  generalize (C + 1) * (2 * a) = N₀ at top local_orbit_comparison
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have wei_121 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have tez_100 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have twm_100 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, -, hC⟩ := hC P (by omega)
  have h_loc_19828 := ht_nonneg_of_number_field y
  obtain ⟨H, hb, hH⟩ := height_tuple_le y
  have map_zeta_ratio_inv_action : galois_equivariant_correspondence_growth.dou_100 M ^ (8 * M ^ 2) = 1 := SiegelGeometry.weighted_degree_sequence_condition.R.ex_reciprocal_pow_eq_one M0
  have h_ne_zero_678 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : FiniteRelationWitnesses g M) (o : is_admissible_complex_matrix g r M → ℕ), (∀ x, o x ≤ E) →
      DifferentialHeightData k (has_prescribed_valuation_weights_1 (fun x => y (x, none, c₀)) integral_field_realization_norm_of_coords C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o h_loc_19584
    by_cases ex : ∃ O, has_prescribed_valuation_weights_1 (fun x => y (x, none, c₀)) integral_field_realization_norm_of_coords C N₀ c₁ o O
    swap
    · exact differential_height_of_empty (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, zero_dependent_over_transport, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have not_mem_of_residue_relations : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : is_admissible_matrix.co M T (none, c₀) ≠ 0 := fun e => not_mem_of_residue_relations (by rw [← hz, hy.2.2, definable_coordinate_bounds, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : WittCoordinateLift r) ∈ extend_matrix_subspace ℂ (valuation_subspace_2 r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := co_add_idempotent_glue l evr_100 M valuation_subspace_splitting hy.1 hS
    have w₁ := (((l.module_condition_1 g r).2.2 T hy.1).2.2.2.2.2 _ valuation_subspace_splitting).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + idempotent_glue_mul g _ = T₁ at sh w₁
    replace sh : ∀ x, is_admissible_matrix.co M T₁ x = is_admissible_matrix.co M T x * z ^ (N₀ * integral_field_realization_norm_of_coords x.1) := fun x => by
      have e : centralizer_commute_image 1 x.1 = integral_field_realization_norm_of_coords x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [centralizer_commute_image, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, centralizer_coordinate_smul, e, SiegelGeometry.ex]
      nth_rewrite 2 [← exp_log not_mem_of_residue_relations]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : is_admissible_matrix.co M T₁ (none, c₀) = is_admissible_matrix.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : TorusCoordinateRealization M T₁ k fun i => y i * z ^ (N₀ * integral_field_realization_norm_of_coords i.1.1) / z ^ (N₀ * integral_field_realization_norm_of_coords i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [definable_coordinate_bounds, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, definable_coordinate_bounds]⟩
    obtain ⟨u, hu⟩ : ∃ u : is_admissible_complex_matrix g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * integral_field_realization_norm_of_coords x.1) = u x := ⟨_, fun _ => rfl⟩
    have valuation_map_eq_one_1 : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have unit_of_sub_mem_nonunits : ∀ x, is_admissible_matrix.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have map_partial_sum : ∀ x, (u x : ℂ) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T₁ x := fun x => by
      rw [F.exists_intermediate_field_with_indep_generators, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, definable_coordinate_bounds]
    have bu : ∀ x, finite_feature_condition H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : finite_feature_condition H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have auxiliary_coefficient_bound : ∀ x, finite_feature_condition H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have h_le_7188 : ∀ x, finite_feature_condition H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).hol_100 ((valuation_map_eq_one_1 ▸ bu _ : finite_feature_condition H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := h_loc_19584 x; have := h_loc_19584 (none, c₁); omega))
    obtain ⟨ξ, yz, h_arg_13198, -, -, pair_condition_1, h_arg_1321, h_arg_9879, h_arg_2511, szp_100⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : EtaleSolution I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [h_arg_13198],
      fun x => ⟨by simp only [pair_condition_1, map_partial_sum], by simp only [h_arg_1321, map_partial_sum]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [valuation_map_eq_one_1] using z0, zero_dependent_over_transport, fun x => (h_loc_19584 x).trans (by omega), by rw [yz, pair_condition_1, valuation_map_eq_one_1], fun x => by rw [pair_condition_1, h_arg_1321],
        fun x h => by simpa [pair_condition_1] using h, fun x h => ⟨by rw [pair_condition_1, yz, h_arg_9879, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, unit_of_sub_mem_nonunits _ (Finset.prod_ne_zero_iff.1 mem_subfield_of_algebraic_sequence x h)⟩⟩, fun o => (triple_sub_one_mul_eq_zero o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, unit_of_sub_mem_nonunits _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [h_arg_9879, h_arg_2511]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have exi_122 := (auxiliary_coefficient_bound (none, c₁)).weight_pairing_pos (y := 0) Height.logHeight₁_zero W
    refine differential_height_data_mono ((hC I c₀ _ T₁ T₁ (valuation_subspace_2 r) k ξ hat his (by rwa [yz]) valuation_subspace_splitting rfl).resolve_left
      fun o => nd (witt_coordinate_bound_mono_1 local_section_compatible l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (szp_100 (finite_feature_condition H · W) (valuation_map_eq_one_1 ▸ auxiliary_coefficient_bound _) (exi_122.weight_pairing_pos (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.log_height_root_of_unity_1 h_ne_zero_678 (Subtype.ext map_zeta_ratio_inv_action)) _) exi_122 exi_122 auxiliary_coefficient_bound auxiliary_coefficient_bound h_le_7188
          fun x => (h_le_7188 x).exi_104)) (Nat.cast_nonneg _)) _)
    rintro O ⟨h_loc_22997, -, -, -, -, π, h_loc_21154, h_loc_14093, homogeneous_relation_matrix, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have symmetric_shear_conjugation : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => h_loc_21154 (Subtype.ext e)
    have smul_aeval_mem_of_integral : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := valuation_map_eq_one_1 ▸ ord _ (valuation_map_eq_one_1 ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' h_loc_14093.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow zero_dependent_over_transport.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, smul_aeval_mem_of_integral, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ symmetric_shear_conjugation)
    refine ⟨szp_100 (fun x => (x : ℂ) ∈ O) (valuation_map_eq_one_1 ▸ mem _) ((O.valuation_le_one_iff _).1 (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.eval_residue_eq_zero O h_ne_zero_678 map_zeta_ratio_inv_action).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, smul_aeval_mem_of_integral]; exact pow_lt_one' h_loc_14093 zero_dependent_over_transport.ne',
      fun O' e p j pp subset_polynomial _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := sta_101 e
    obtain ⟨N, s', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := h2 g r M lw c₀ T₁ k _ (valuation_subspace_2 r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) valuation_subspace_splitting pp (by omega)
      (by rw [map_mul, valuation_one_of_restriction e h_loc_22997, vp, one_mul]) π.2 (fun e => h_loc_21154 (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 h_loc_14093)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (homogeneous_relation_matrix ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using smul_aeval_mem_of_integral))
      fun h => by have := Nat.le_of_dvd zero_dependent_over_transport h; have := h_loc_19584 (none, c₁); omega
    rw [yz]
    exact ⟨N, s', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, fun a η D i _ => scaled_product_le_scaled_sq a η D i⟩
  have f1 := differential_height_union wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases frame_residual : y i = 0
      · exact differential_height_of_empty (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 frame_residual
      · exact differential_height_data_mono ((wt k).2.2.1 (y i) (2 * a) frame_residual (by omega)) (fun O h => h.2) le_rfl
  have f2 := differential_height_union wt _ _ fun c₀ => differential_height_union wt _ _ fun c₁ => differential_height_union wt _ _ fun o : is_admissible_complex_matrix g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine differential_height_data_mono (differential_height_of_cover wt ((wt k).2.1 M M0) (differential_height_of_cover wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact local_orbit_comparison O p pp vp v h fun i frame_residual π h_loc_14093 => not_le.1 fun le => hn ⟨i, frame_residual, π, h_loc_14093, le⟩
  · have := div_height_le_half_add_one (n := n) (w := m * W) (P := P) h_loc_19828 A2 a1 (by omega)
    have := Real.log_le_self twm_100
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left h_loc_19828 (by positivity) (by push_cast; linarith)
    linarith
end is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
end
