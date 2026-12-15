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

theorem differential_height_union (wt : FiniteVariableFamily) {k : Equ_100} [NumberField k] {ι : Type} [Fintype ι] (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ)
    (h : ∀ i, DifferentialHeightData k (P i) (t i)) : DifferentialHeightData k (fun O => ∃ i, P i O) (∑ i, t i) :=
  (wt k).1 ι _ P t _ (fun i _ => h i) fun _ _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩
theorem differential_height_of_cover (wt : FiniteVariableFamily) {k : Equ_100} [NumberField k] {P Q R : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : DifferentialHeightData k P t)
    (h' : DifferentialHeightData k Q t') (e : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → R O → P O ∨ Q O) : DifferentialHeightData k R (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b t t') R (by rintro (_ | _) -; exacts [h', h])
    fun O a b => (e O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  rwa [Fintype.sum_bool] at this
def has_prescribed_valuation_weights_1 {k : Equ_100} (u : is_admissible_complex_matrix g r M → k) (integral_field_realization_norm_of_coords : analytic_index_space r → ℕ) (C N₀ : ℕ) (c₁ : FiniteRelationWitnesses g M) (a : is_admissible_complex_matrix g r M → ℕ) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ u (none, c₁) ≠ 0 ∧ 0 < a (none, c₁) ∧
  (∃ b : IntegralLieBracketBasis g, ∀ c, SiegelGeometry.weighted_degree_sequence_condition.PolynomialListBounds b c → u (none, c) = 0 ∨ 0 < a (none, c)) ∧
  (∀ c, u c ≠ 0 → C * |(a c : ℚ) - N₀ * a (none, c₁) * integral_field_realization_norm_of_coords c.1| ≤ N₀) ∧ ∃ π : k, π ≠ 0 ∧ O.valuation (π : ℂ) < 1 ∧
    (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ c, u c ≠ 0 → O.valuation ((u c * u (none, c₁) ^ (N₀ * integral_field_realization_norm_of_coords c.1) : k) : ℂ) = O.valuation (π : ℂ) ^ a c
theorem nonzero_coefficient_witness_criterion (M0 : 0 < M) {T : WittCoordinateLift (g + r)} {k : Equ_100} [NumberField k] {y : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M → k} (hy : TorusCoordinateRealization M T k y)
    {U : Finset (FiniteRelationWitnesses g M)} (hU : finite_witness_condition U) (off : ∀ c ∈ U, is_admissible_matrix.co M T (none, c) ≠ 0) {integral_field_realization_norm_of_coords : analytic_index_space r → ℕ} (n0 : integral_field_realization_norm_of_coords none = 0)
    (n1 : ∀ o, integral_field_realization_norm_of_coords o ≤ r ∧ (o ≠ none → 0 < integral_field_realization_norm_of_coords o)) (C : ℕ) {A : ℕ} (exists_preimage_of_mem_degree_zero : 0 < A) {O : ValuationSubring ℂ} {p : ℕ}
    (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) (h_loc_22997 : O.valuation (M : ℂ) = 1) (reduction_of_canonical_height_hypotheses : ¬ witt_lift_valuation_level_condition M T O)
    (cont_diff_at_smul_fderiv_apply : ∀ i, y i ≠ 0 → ∀ π : k, O.valuation (π : ℂ) < 1 → O.valuation (π : ℂ) ^ A < O.valuation (y i : ℂ)) :
    ∃ (c₀ c₁ : FiniteRelationWitnesses g M) (a : is_admissible_complex_matrix g r M → Fin (A + (C + 1) * A * A * r)),
      has_prescribed_valuation_weights_1 (fun c => y (c, none, c₀)) integral_field_realization_norm_of_coords C ((C + 1) * A) c₁ (fun c => a c) O := by
  haveI : Nonempty (FiniteRelationWitnesses g M) := ⟨fun _ => ⟨0, M0⟩⟩
  obtain ⟨c₀, homogeneous_relation_matrix⟩ := Finite.exists_max fun c => O.valuation (is_admissible_matrix.co M T (none, c))
  obtain ⟨b₀, hb₀⟩ := not_forall.1 reduction_of_canonical_height_hypotheses
  obtain ⟨c₁, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hU.2 b₀
  have d0 : 0 < O.valuation (is_admissible_matrix.co M T (none, c₀)) := (zero_lt_iff.2 ((map_ne_zero _).2 (off c₁ bracket_quadratic_form_le))).trans_le (homogeneous_relation_matrix c₁)
  have v : ∀ x, O.valuation (y (x, none, c₀) : ℂ) = O.valuation (is_admissible_matrix.co M T x) / O.valuation (is_admissible_matrix.co M T (none, c₀)) :=
    fun x => by rw [hy.2.2, definable_coordinate_bounds, map_div₀]
  have exists_uniform_adjoint_residual_bound : ∀ x, y ((none, c₀), x) = (y (x, none, c₀))⁻¹ := fun x => Subtype.ext (by
    rw [IntermediateField.coe_inv, hy.2.2, hy.2.2, definable_coordinate_bounds, definable_coordinate_bounds, inv_div])
  have z0 : y ((none, c₁), none, c₀) ≠ 0 := fun e => by
    have := v (none, c₁)
    rw [e, ZeroMemClass.coe_zero, map_zero] at this
    exact div_ne_zero ((map_ne_zero _).2 (off c₁ bracket_quadratic_form_le)) d0.ne' this.symm
  obtain ⟨π, h_loc_21154, h_loc_14093, h_loc_9459, ord⟩ := exists_uniformizer_and_valuation_decomposition (k := k) pp vp
  have symmetric_shear_conjugation : 0 < O.valuation (π : ℂ) := zero_lt_iff.2 ((map_ne_zero _).2 fun e => h_loc_21154 (Subtype.ext e))
  have : ∀ x : is_admissible_complex_matrix g r M, ∃ b : ℤ, -(A : ℤ) < b ∧ b < A ∧ (x.1 = none → 0 ≤ b) ∧ (y (x, none, c₀) ≠ 0 →
      O.valuation (y (x, none, c₀) : ℂ) = O.valuation (π : ℂ) ^ b ∧ (x.1 = none → SiegelGeometry.weighted_degree_sequence_condition.PolynomialListBounds b₀ x.2 → 0 < b)) := fun x => by
    by_cases x0 : y (x, none, c₀) = 0
    · exact ⟨0, by omega, by omega, fun _ => le_rfl, fun h => (h x0).elim⟩
    obtain ⟨b, e⟩ := ord _ x0
    have a1 := cont_diff_at_smul_fderiv_apply _ x0 π h_loc_14093
    have a2 := cont_diff_at_smul_fderiv_apply ((none, c₀), x) (by rw [exists_uniform_adjoint_residual_bound]; exact inv_ne_zero x0) π h_loc_14093
    rw [exists_uniform_adjoint_residual_bound, IntermediateField.coe_inv, map_inv₀, e, ← _root_.zpow_neg, ← _root_.zpow_natCast,
      zpow_lt_zpow_iff_right_of_lt_one₀ symmetric_shear_conjugation h_loc_14093] at a2
    rw [e, ← _root_.zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ symmetric_shear_conjugation h_loc_14093] at a1
    obtain ⟨o, c⟩ := x
    refine ⟨b, by omega, a1, ?_, fun _ => ⟨e, ?_⟩⟩
    · rintro rfl
      rw [← zpow_le_one_iff_right_of_lt_one₀ symmetric_shear_conjugation h_loc_14093, ← e, v]
      exact div_le_one_of_le₀ (homogeneous_relation_matrix c) zero_le
    · rintro rfl cl
      rw [← zpow_lt_one_iff_right_of_lt_one₀ symmetric_shear_conjugation h_loc_14093, ← e, v, div_lt_one₀ d0]
      exact not_le.1 fun h => hb₀ ⟨c, cl, fun c' => (homogeneous_relation_matrix c').trans h⟩
  choose b evr_100 blm_100 def_100 par_102 using this
  obtain ⟨β, hβ⟩ := Int.eq_ofNat_of_zero_le (def_100 (none, c₁) rfl)
  have h_ne_zero_720 : 0 < β := by have := (par_102 _ z0).2 rfl definable_formula_exists_arrays; omega
  have h_loc_18859 : β ≤ A := by have := blm_100 (none, c₁); omega
  have : ∀ x : is_admissible_complex_matrix g r M, ∃ a : Fin (A + (C + 1) * A * A * r), ((a : ℕ) : ℤ) = b x + ((C + 1) * A * β * integral_field_realization_norm_of_coords x.1 : ℕ) := fun x => by
    have shifted_commutator_sandwich_eq_zero : (C + 1) * A * β * integral_field_realization_norm_of_coords x.1 ≤ (C + 1) * A * A * r := Nat.mul_le_mul (Nat.mul_le_mul_left _ h_loc_18859) (n1 _).1
    have mul_106 : 0 ≤ b x ∨ A ≤ (C + 1) * A * β * integral_field_realization_norm_of_coords x.1 := by
      by_cases h : x.1 = none
      · exact .inl (def_100 x h)
      · exact .inr (((Nat.le_mul_of_pos_left A C.succ_pos).trans (Nat.le_mul_of_pos_right _ h_ne_zero_720)).trans
          (Nat.le_mul_of_pos_right _ ((n1 _).2 h)))
    have := evr_100 x
    have := blm_100 x
    generalize (C + 1) * A * β * integral_field_realization_norm_of_coords x.1 = s at *
    exact ⟨⟨(b x + s).toNat, by omega⟩, by simp only; omega⟩
  choose a ha using this
  have ana_103 : ∀ c, ((a (none, c) : ℕ) : ℤ) = b (none, c) := fun c => by rw [ha, n0]; simp
  have a1 : (a (none, c₁) : ℕ) = β := by have := ana_103 c₁; omega
  refine ⟨c₀, c₁, a, h_loc_22997, z0, h_ne_zero_720.trans_eq a1.symm, ⟨b₀, fun c cl => or_iff_not_imp_left.2 fun h => ?_⟩, fun x _ => ?_, π, h_loc_21154, h_loc_14093, h_loc_9459,
    fun x h => ?_⟩
  · have := (par_102 _ h).2 rfl cl
    have := ana_103 c
    simp only; omega
  · have e : ((a x : ℕ) : ℚ) = b x + ((C + 1) * A : ℕ) * β * integral_field_realization_norm_of_coords x.1 := by exact_mod_cast ha x
    have f : |(b x : ℚ)| ≤ A := by exact_mod_cast (abs_lt.2 ⟨evr_100 x, blm_100 x⟩).le
    simp only [a1, e, add_sub_cancel_right]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℚ) C), Nat.cast_nonneg (α := ℚ) A]
  · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    rw [(par_102 _ h).1, (par_102 _ z0).1, hβ, ← _root_.zpow_natCast _ (a x : ℕ), ha, zpow_add₀ symmetric_shear_conjugation.ne', _root_.zpow_natCast,
      _root_.zpow_natCast, ← pow_mul]
    congr 2; ring

set_option maxHeartbeats 600000 in
theorem valuation_of_admissible_weight (local_section_compatible : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (hM : admissible_weight) : valuation_bound_property := by
  intro hC h2 wt evr_100 _ g M lw r
  classical
  have M0 := level_pos lw
  obtain ⟨m, I, hI⟩ := exists_embedding_preserving_parameters g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨integral_field_realization_norm_of_coords, n0, n1⟩ := optional_coordinate_norm_bounds r
  obtain ⟨c', 𝒯, g_of_lefschetz_and_symmetric_operators, hT⟩ := lw.2.1 g (.inl rfl)
  have combine_algebra_blocks := hM g r M c' 𝒯 g_of_lefschetz_and_symmetric_operators
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (FiniteRelationWitnesses g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (is_admissible_complex_matrix g r M) = q := ⟨_, rfl⟩
  have is_term_of_coordinate_selection := (Int_100.const 2).mul Int_100.analytic_at_matrix_of
  have residue_comparison_coordinate_transform := (Int_100.const (C + 1)).mul is_term_of_coordinate_selection
  have pE := is_term_of_coordinate_selection.add ((residue_comparison_coordinate_transform.mul is_term_of_coordinate_selection).mul (Int_100.const r))
  have exists_factorial_unit_bound := (Int_100.const q₀).mul ((Int_100.const q₀).mul (pE.pow q))
  have ad_mul_vec_decomposition := (((Int_100.const 2).mul pE).add (Int_100.const 1)).mul ((Int_100.const 1).add (residue_comparison_coordinate_transform.mul (Int_100.const r)))
  have coordinate_components_invariant_1 := ((is_term_of_coordinate_selection.mul (exists_factorial_unit_bound.mul ((Int_100.const m).mul ad_mul_vec_decomposition))).add pE).add (Int_100.const 2)
  obtain ⟨e, he⟩ := (Int_100.const (M + 1)).add ((exists_factorial_unit_bound.add (Int_100.const 1)).mul (coordinate_components_invariant_1.pow c))
  refine ⟨2 * e, fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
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
  obtain ⟨B, hC⟩ := hC P (by omega)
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
