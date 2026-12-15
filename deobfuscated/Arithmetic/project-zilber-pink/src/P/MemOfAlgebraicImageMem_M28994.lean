import P.FgAdjoinAndIsTranscendenceBasis_M78870
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}
open NumberField
open SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1 (Int_100)

theorem mem_of_algebraic_image_mem {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : preserves_tagged_data O σ) {x : ℂ} (hx : IsAlgebraic ℚ x) (m : σ x ∈ O) :
    x ∈ O := by
  by_contra n
  have x0 : x ≠ 0 := fun e => n (e ▸ zero_mem O)
  have a := O.mem_nonunits_iff.1 (O.inv_mem_nonunits_iff.2 (.inr n))
  have b := O.valuation.map_add_lt (h _ hx.inv ((O.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, map_inv₀, ← O.mem_nonunits_iff, O.inv_mem_nonunits_iff] at b
  exact b.elim ((map_ne_zero σ).2 x0) (· m)
def maximal_valuation_difference {k : Equ_100} (y y' : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M → k) (i : FiniteRelationWitnesses g M × Finset (is_admissible_complex_matrix g r M) × is_admissible_complex_matrix g r M) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ admissible_matrix_set_condition i.2.1 ∧ y (i.2.2, none, i.1) ≠ y' (i.2.2, none, i.1) ∧
  (∀ c, (y' (c, none, i.1) : ℂ) ∈ O) ∧ (∀ c ∈ i.2.1, O.valuation (y' (c, none, i.1) : ℂ) = 1) ∧
  (∀ c, O.valuation ((y (c, none, i.1) : ℂ) - y' (c, none, i.1)) ≤
    O.valuation ((y (i.2.2, none, i.1) : ℂ) - y' (i.2.2, none, i.1))) ∧ ∃ σ, preserves_tagged_data O σ ∧ ∀ j, σ (y j) = y' j
theorem nonzero_period_coefficient_comparison (M0 : 0 < M) {T T' : WittCoordinateLift (g + r)} {k : Equ_100} {y y' : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M → k} (hy : TorusCoordinateRealization M T k y)
    (hy' : TorusCoordinateRealization M T' k y') (off : ∃ c, is_admissible_matrix.co M T' (none, c) ≠ 0) (ne : definable_coordinate_bounds (is_admissible_matrix.co M T') ≠ definable_coordinate_bounds (is_admissible_matrix.co M T))
    {O : ValuationSubring ℂ} (h_loc_22997 : O.valuation (M : ℂ) = 1) (mv : matrix_subspace_map_condition (definable_coordinate_bounds (is_admissible_matrix.co M T)) (definable_coordinate_bounds (is_admissible_matrix.co M T')) O)
    (adjoin_image_eq_top_of_base_change : witt_lift_valuation_level_condition M T' O) (mul_le_small_rpow : ¬ Gal_100 M ⊥ T' O) : ∃ i, maximal_valuation_difference y y' i O := by
  classical
  haveI : Nonempty (FiniteRelationWitnesses g M) := ⟨fun _ => ⟨0, M0⟩⟩
  choose c hc using fun o => Finite.exists_max fun c => O.valuation (is_admissible_matrix.co M T' (o, c))
  have d0 : O.valuation (is_admissible_matrix.co M T' (none, c none)) ≠ 0 := fun e => by
    obtain ⟨c', h⟩ := off
    exact h ((map_eq_zero _).1 (le_zero_iff.1 (e ▸ hc none c')))
  have top : ∀ o, O.valuation (is_admissible_matrix.co M T' (o, c o)) = O.valuation (is_admissible_matrix.co M T' (none, c none)) := by
    rintro (_ | p)
    · rfl
    by_contra n
    refine mul_le_small_rpow ⟨Pi.single p 1, c, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [map_mod_principal], hc, ?_⟩
    rwa [Finset.prod_eq_single p (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zpow_zero]) (by simp), Pi.single_eq_same,
      zpow_one, map_div₀, Ne, div_eq_one_iff_eq d0]
  have v : ∀ x, O.valuation (y' (x, none, c none) : ℂ) =
      O.valuation (is_admissible_matrix.co M T' x) / O.valuation (is_admissible_matrix.co M T' (none, c none)) := fun x => by rw [hy'.2.2, definable_coordinate_bounds, map_div₀]
  obtain ⟨σ, s1, s2⟩ := mv
  have mul_vec_eq_zero_of_det_ne_zero : ∀ j, σ (y j) = y' j := fun j => by rw [hy.2.2, hy'.2.2, s2]
  obtain ⟨c₁, homogeneous_relation_matrix⟩ := Finite.exists_max fun x => O.valuation ((y (x, none, c none) : ℂ) - y' (x, none, c none))
  obtain ⟨U₀, u1, mem_subfield_of_algebraic_sequence⟩ := SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.exists_finite_witness_family M0 (fun x => O.valuation (y' ((none, x), none, c none) : ℂ) = 1) fun b =>
    (adjoin_image_eq_top_of_base_change b).imp fun x h => ⟨h.1, by rw [v, le_antisymm (hc none x) (h.2 _), div_self d0]⟩
  refine ⟨(c none, Finset.univ.filter fun x => O.valuation (y' (x, none, c none) : ℂ) = 1, c₁), h_loc_22997,
    ⟨⟨U₀, u1, fun x h => Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_subfield_of_algebraic_sequence x h⟩⟩,
      fun o => ⟨c o, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [v, top, div_self d0]⟩⟩⟩, fun e => ne ?_,
    fun x => (O.valuation_le_one_iff _).1 ?_, fun x h => (Finset.mem_filter.1 h).2, homogeneous_relation_matrix, σ, s1, mul_vec_eq_zero_of_det_ne_zero⟩
  · have eq : ∀ x, is_admissible_matrix.co M T x / is_admissible_matrix.co M T (none, c none) = is_admissible_matrix.co M T' x / is_admissible_matrix.co M T' (none, c none) := fun x => by
      have := homogeneous_relation_matrix x
      rw [show y (c₁, none, c none) = _ from e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero, hy.2.2,
        hy'.2.2] at this
      exact this
    have d' := (map_ne_zero _).1 d0
    have d : is_admissible_matrix.co M T (none, c none) ≠ 0 := fun z => by
      have := eq (none, c none)
      rw [z, div_zero, div_self d'] at this
      exact zero_ne_one this
    funext j
    rw [definable_coordinate_bounds, definable_coordinate_bounds, ← div_div_div_cancel_right₀ d', ← eq, ← eq, div_div_div_cancel_right₀ d]
  · rw [v]; exact div_le_one_of_le₀ ((hc x.1 x.2).trans_eq (top _)) zero_le

set_option maxHeartbeats 600000 in
theorem valuation_bound_of_integral_tensor_lattice (local_section_compatible : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (h0 : integral_differential_tensor_lattice) : valuation_extension_property_1 := by
  intro lw hC h1 uniform_points_of_local_bounds_2 operator_relations_of_anticommutation blo_104 wt hM _ g
  refine ThresholdIndexedPath.mono (lw g) fun M M0 lw r => ?_
  classical
  obtain ⟨m, I, hI⟩ := exists_embedding_preserving_parameters g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨N₀, diag⟩ := bounded_lift_of_arithmetic_action local_section_compatible l g r
  obtain ⟨c', 𝒯, g_of_lefschetz_and_symmetric_operators, -⟩ := lw.2.1 g (.inl rfl)
  have combine_algebra_blocks := hM g r M c' 𝒯 g_of_lefschetz_and_symmetric_operators
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (FiniteRelationWitnesses g M × Finset (is_admissible_complex_matrix g r M) × is_admissible_complex_matrix g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (is_admissible_complex_matrix g r M) = q := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := (Int_100.const (M + 1 + N₀)).add ((Int_100.const (n + 1)).mul
    (((((Int_100.const 2).mul Int_100.analytic_at_matrix_of).mul (Int_100.const (n * (m * (q + 6))))).add (Int_100.const 2)).pow c))
  refine ⟨2 * e, fun A A2 => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := exists_nat_power_majorant A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have wei_121 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have tez_100 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have twm_100 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have analytic_tensor_entry : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  refine ⟨B, fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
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
