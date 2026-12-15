module

public import P.ReduceLieEquationsNeZero_M28180

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
export _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures (local_submodule_congr_eventually_eq measure_union_of_general_position supported_on_union_of_general_position torsion_action_estimate finite_measure_expression evaluation_of_bounded_parameters)
export _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures (elimination_of_disjoint)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (disjoint_average_norm_dist_bounds projected_distance_le_dist matrix_weight_nonneg weighted_dist_triangle pairing_eq_entropy_of_observable bilinear_pairing_le_of_weighted)
export _root_.Ari_102.PrimeLocalAnalysis (squared_average_norm_le)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

abbrev relation_term_family (p j a b : ℕ) : characteristic_locus → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := exi_114 (prime_power_residue_family p j a) (prime_power_residue_family p j b)

def residue_vector_pair (p j a b : ℕ) [Fact p.Prime] : characteristic_locus → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (residue_coordinate_family_1 p (j + 1)) (residue_coordinate_family_1 p (j + 1)) ∘ relation_term_family p j a b

def prime_scale_element (W : prime_measure_space_2 p) (j m m' : ℕ) : W.M.F :=
  finite_measure_expression W (prime_index_block p j 0 1 ∪ prime_index_block p j m m') (relation_term_family p j 0 1) (relation_term_family p j m m')

def prime_measure_element (W : prime_measure_space_2 p) (j m m' : ℕ) : W.M.F :=
  finite_measure_expression W (prime_index_block p j 0 1 ∪ prime_index_block p j m m') (residue_vector_pair p j 0 1) (residue_vector_pair p j m m')

def local_filtration_transform (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • prime_scale_element W j (2 * i + 2) (2 * i + 3)

def prime_coordinate (W : prime_measure_space_2 p) (j : ℕ) : W.M.F := invariant_form_matrix W (j + 1) (prime_power_residue_family p j 0) ⊞₂ invariant_form_matrix W (j + 1) (prime_power_residue_family p j 1)

theorem general_position_of_ne {a b : ℕ} (h : a ≠ b) : GeneralPosition_1 (prime_index_block p j a b) (residue_vector_pair p j a b) := by
  unfold residue_vector_pair
  exact (general_position_of_ne_1 h).bijective_smul_differential_pow ((residue_coordinate_family_1 p (j + 1)).bijective.prodMap (residue_coordinate_family_1 p (j + 1)).bijective)

theorem residue_profile_add (D : CommonMeasureFamily W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) :
    sum_bilinear_columns_mul_transpose (weighted_characteristic_integral D γ) (weighted_characteristic_integral D γ') (residue_vector_pair p j a b) =
      residue_profile_mem D (j + 1) γ (prime_power_residue_family p j a) ⊞₂ residue_profile_mem D (j + 1) γ' (prime_power_residue_family p j b) := by
  simp only [sum_bilinear_columns_mul_transpose, weighted_characteristic_integral, residue_vector_pair]
  congr 2 <;> funext ω <;> simp [Function.comp]

omit [Fact p.Prime] in
theorem prime_block_subset_indices {a b d : ℕ} (ha : a < d) (hb : b < d) :
    prime_index_block p j a b ⊆ prime_measure_indices (p ^ (j + 1)) even_embedding d := by
  intro x hx
  simp only [prime_index_block, prime_measure_indices, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at hx ⊢
  rcases hx with rfl | rfl
  exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]

theorem uniformization_add_left {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 e e')) :
    siegel_uniformization_1 (exi_114 (fun ω => e ω + e' ω) e') := by
  have hf : Function.Bijective fun q : Γ × Γ => (q.1 + q.2, q.2) :=
    Function.bijective_iff_has_inverse.2 ⟨fun q => (q.1 - q.2, q.2), fun q => by simp,
        fun q => by simp⟩
  exact uniform_comp_bijective h hf

private theorem observable_relation_combine {A B C : Type} {a : characteristic_locus → A} {b : characteristic_locus → B} (f : A → B → C) :
    observable_relation (fun ω => f (a ω) (b ω)) (exi_114 a b) :=
  fun _ _ h => congrArg (fun q : A × B => f q.1 q.2) h

private theorem supported_on_prime_index_block {Z : characteristic_locus → ZMod (p ^ (j + 1))} (int_109 : Loc Z) {a b : ℕ} (hab : a ≠ b)
    (h : observable_relation Z (exi_114 (prime_power_residue_family p j a) (prime_power_residue_family p j b))) : supported_on_variables (prime_index_block p j a b) (witt_lift_matrix_condition W Z) :=
  ((bounded_parameter_set_of_loc int_109).mono h).supported_on_of_depends_on (general_position_of_ne_1 hab).exists_polynomial_relation_of_finrank_lt

private theorem residue_pair_observable_relation (c c' : ZMod p) (a b : ℕ) :
    observable_relation (exi_101 c c' (prime_power_residue_family p j a) (prime_power_residue_family p j b)) (exi_114 (prime_power_residue_family p j a) (prime_power_residue_family p j b)) :=
  observable_relation_combine fun x y => (residue_coordinate_family_1 p (j + 1)).symm (c • residue_coordinate_family_1 p (j + 1) x + c' • residue_coordinate_family_1 p (j + 1) y)

private theorem residue_pair_determined_by_terms (a b : ℕ) : observable_relation (residue_vector_pair p j a b) (relation_term_family p j a b) := by
  unfold residue_vector_pair; exact observable_relation_comp_1 _ _

private theorem terms_determined_by_residue_pair (a b : ℕ) : observable_relation (relation_term_family p j a b) (residue_vector_pair p j a b) := fun ω ω' h => by
  simpa [residue_vector_pair] using congrArg (Prod.map (residue_coordinate_family_1 p (j + 1)).symm (residue_coordinate_family_1 p (j + 1)).symm) h

variable [W.IsDense] {d : ℕ} {Ξ h_arg_3910 : W.M.F}

private theorem residue_profile_split (D : CommonMeasureFamily W) : witt_lift_matrix_condition W (residue_vector_pair p j 0 1) =
    residue_profile_mem D (j + 1) (fun _ => 1) (prime_power_residue_family p j 0) ⊞₂ residue_profile_mem D (j + 1) (fun _ => 1) (prime_power_residue_family p j 1) := by
  rw [residue_profile_one (prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable, residue_profile_one (prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable,
    ← ((prime_power_residues_general_position 0).alg_100 (prime_power_residues_general_position 1)
      (Finset.disjoint_singleton.2 (log_index_eq_iff.not.2 zero_ne_one)) |> independent_sum_and_orthogonality).1]
  exact valuation_matrix_eq_of_same_fibers (residue_pair_determined_by_terms 0 1) (terms_determined_by_residue_pair 0 1)

theorem InvariantOrthogonalityConditions.orthogonal_of_distinct_residues (R : InvariantOrthogonalityConditions W j d Ξ h_arg_3910) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (witt_lift_matrix_condition W (exi_101 1 1 (prime_power_residue_family p j a) (prime_power_residue_family p j b))) := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  have hU : siegel_uniformization_1 (exi_101 (1 : ZMod p) 1 (prime_power_residue_family p j a) (prime_power_residue_family p j b)) :=
    (uniform_marginals_and_independence (uniformization_affine_change one_ne_zero 1 (general_position_of_ne_1 hab).eventually_norm_sub_fderiv_le_second_variable)).1
  have h := R.admissible_ray_of_local_bounds D (fun _ => 1) (fun _ => measurable_bounded_on_fundamental_interval.const 1) _ hU fun i hi => by
    rw [digit_comp_linear_combination 1 1 _ _ hi]
    intro ω ω' h
    have ha' := congrFun h ⟨a, ha⟩
    have hb' := congrFun h ⟨b, hb⟩
    simp only at ha' hb'
    simp [ha', hb']
  rwa [residue_profile_one hU] at h

omit [W.IsDense] in
theorem InvariantOrthogonalityConditions.residue_profile_orthogonality (R : InvariantOrthogonalityConditions W j d Ξ h_arg_3910) (D : CommonMeasureFamily W) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) {a : ℕ}
    (ha : a < d) : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (residue_profile_mem D (j + 1) γ (prime_power_residue_family p j a)) := by
  refine R.admissible_ray_of_local_bounds D γ hγ _ (prime_power_residues_general_position a).eventually_norm_sub_fderiv_le_second_variable fun i _ ω ω' h => ?_
  have := congrFun h ⟨a, ha⟩
  simpa using this

theorem InvariantOrthogonalityConditions.prime_block_orthogonality (R : InvariantOrthogonalityConditions W j d Ξ h_arg_3910) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d)
    (hab : a ≠ b) :
    SquareCornerBounds Ξ (witt_lift_matrix_condition W fun ω => prime_power_residue_family p j a ω + prime_power_residue_family p j b ω) (witt_lift_matrix_condition W (exi_101 1 1 (prime_power_residue_family p j a) (prime_power_residue_family p j b))) := by
  have hU := (general_position_of_ne_1 (p := p) (j := j) hab).eventually_norm_sub_fderiv_le_second_variable
  have hP : siegel_uniformization_1 (exi_101 (1 : ZMod p) 1 (prime_power_residue_family p j a) (prime_power_residue_family p j b)) :=
      (uniform_marginals_and_independence (uniformization_affine_change one_ne_zero 1 hU)).1
  have hS : siegel_uniformization_1 fun ω => prime_power_residue_family p j a ω + prime_power_residue_family p j b ω := (uniform_marginals_and_independence (uniformization_add_left hU)).1
  unfold SquareCornerBounds
  rw [R.two a ha b hb hab _ _ (supported_on_prime_index_block hS.1 hab (observable_relation_combine (· + ·)))
    (supported_on_prime_index_block hP.1 hab (residue_pair_observable_relation 1 1 a b))]
  exact valuation_matrix_add hp hU

theorem InvariantOrthogonalityConditions.weighted_matrix_estimate (R : InvariantOrthogonalityConditions W j d Ξ h_arg_3910) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m')
    (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : bou_100 (relation_term_family p j 0 1) u) (hb : bou_100 (relation_term_family p j 0 1) b) (analytic_growth_bound_of_local_estimates : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 b)
    (mab_100 : SquareCornerBounds (prime_coordinate W j) u b) (θ : ℝ≥0) :
    SquareCornerBounds Ξ (u ⊞₂ θ • prime_scale_element W j m m') (b ⊞₂ θ • prime_measure_element W j m m') ∧
      Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (b ⊞₂ θ • prime_measure_element W j m m') := by
  obtain ⟨h_loc_6888, h_arg_13917, hmm⟩ := hm
  obtain ⟨h_le_3771, h_arg_2712⟩ := hd
  have d0 : 0 < d := by omega
  have d1 : 1 < d := by omega
  have hIJ : Disjoint (prime_index_block p j 0 1) (prime_index_block p j m m') := disjoint_of_pairwise_ne (by omega)
  have trace_ad_mul_ad_eq_dot_product : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (finite_coordinate_element W (prime_index_block p j 0 1 ∪ prime_index_block p j m m')) :=
    R.neg _ (Finset.union_subset (prime_block_subset_indices d0 d1) (prime_block_subset_indices h_le_3771 h_arg_2712))
  have lie_word_bound_condition := box_cone_of_compatible_pair R.adj_100
  have i0 := (general_position_of_ne_1 (p := p) (j := j) (show 0 ≠ m by omega)).alg_100
      (general_position_of_ne_1 (show 1 ≠ m' by omega))
    (disjoint_of_pairwise_ne (by omega))
  have coefficient_ring_hom_1 : Indep (fun ω => prime_power_residue_family p j 0 ω + prime_power_residue_family p j m ω) (fun ω => prime_power_residue_family p j 1 ω + prime_power_residue_family p j m' ω) :=
    i0.mono (observable_relation_combine (· + ·)) (observable_relation_combine (· + ·))
  have h_loc_9411 : Indep (exi_101 (1 : ZMod p) 1 (prime_power_residue_family p j 0) (prime_power_residue_family p j m))
      (exi_101 (1 : ZMod p) 1 (prime_power_residue_family p j 1) (prime_power_residue_family p j m')) :=
    i0.mono (residue_pair_observable_relation 1 1 0 m) (residue_pair_observable_relation 1 1 1 m')
  have logarithmic_error_bound_1 : witt_lift_matrix_condition W (fun ω => relation_term_family p j 0 1 ω + relation_term_family p j m m' ω) =
      witt_lift_matrix_condition W (fun ω => prime_power_residue_family p j 0 ω + prime_power_residue_family p j m ω) ⊞₂ witt_lift_matrix_condition W (fun ω => prime_power_residue_family p j 1 ω + prime_power_residue_family p j m' ω) :=
    (independent_sum_and_orthogonality coefficient_ring_hom_1).1
  have lie_derivation_defects : witt_lift_matrix_condition W (fun ω => residue_vector_pair p j 0 1 ω + residue_vector_pair p j m m' ω) =
      witt_lift_matrix_condition W (exi_101 (1 : ZMod p) 1 (prime_power_residue_family p j 0) (prime_power_residue_family p j m)) ⊞₂
        witt_lift_matrix_condition W (exi_101 (1 : ZMod p) 1 (prime_power_residue_family p j 1) (prime_power_residue_family p j m')) := by
    rw [← (independent_sum_and_orthogonality h_loc_9411).1]
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;>
      [have e := congrArg (Prod.map (residue_coordinate_family_1 p (j + 1)) (residue_coordinate_family_1 p (j + 1))) h;
        have e := congrArg (Prod.map (residue_coordinate_family_1 p (j + 1)).symm (residue_coordinate_family_1 p (j + 1)).symm) h] <;>
      exact Prod.ext (by simpa [exi_101, residue_vector_pair] using congrArg Prod.fst e)
        (by simpa [exi_101, residue_vector_pair] using congrArg Prod.snd e)
  have fintype_matrix_fiber : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (witt_lift_matrix_condition W (fun ω => residue_vector_pair p j 0 1 ω + residue_vector_pair p j m m' ω)) :=
    lie_derivation_defects ▸ lie_word_bound_condition.box _ (R.orthogonal_of_distinct_residues d0 h_le_3771 (by omega)) _ (R.orthogonal_of_distinct_residues d1 h_arg_2712 (by omega))
  have h_loc_20774 : SquareCornerBounds Ξ (witt_lift_matrix_condition W (fun ω => relation_term_family p j 0 1 ω + relation_term_family p j m m' ω))
      (witt_lift_matrix_condition W (fun ω => residue_vector_pair p j 0 1 ω + residue_vector_pair p j m m' ω)) := by
    rw [logarithmic_error_bound_1, lie_derivation_defects]
    refine (bilinear_le_of_corner_bounds R.adj_100 (R.orthogonal_of_distinct_residues d0 h_le_3771 (by omega)) (R.orthogonal_of_distinct_residues d1 h_arg_2712 (by omega))
      (R.prime_block_orthogonality hp d0 h_le_3771 (by omega)) (R.prime_block_orthogonality hp d1 h_arg_2712 (by omega))).2 (le_of_eq ?_)
    rw [(independent_sum_and_orthogonality coefficient_ring_hom_1).2, (independent_sum_and_orthogonality h_loc_9411).2]
  have hI := general_position_of_ne_1 (p := p) (j := j) zero_ne_one
  have preserves_sum_symplectic_forms := hI.exi_114 (general_position_of_ne_1 hmm) hIJ
  have h_loc_6031 : ∀ {Γ : Type} {Z : characteristic_locus → Γ}, Loc Z →
      observable_relation Z (exi_114 (relation_term_family p j 0 1) (relation_term_family p j m m')) →
      matrix_family_bilinear_form (witt_lift_matrix_condition W Z) (finite_coordinate_element W (prime_index_block p j 0 1 ∪ prime_index_block p j m m')) = -isi_100 (witt_lift_matrix_condition W Z) ^ 2 := by
    intro Γ Z int_109 hf
    have hon : (FilteredNilpotentGenerators.extract_weighted_indices (prime_index_block p j 0 1 ∪ prime_index_block p j m m')).power_series_evaluation_condition (witt_lift_matrix_condition W Z) :=
      evaluation_of_bounded_parameters preserves_sum_symplectic_forms.is ((bounded_parameter_set_of_loc int_109).mono hf)
    have := elimination_of_disjoint hon
    rw [preserves_sum_symplectic_forms.is.top (W := W), extract_coordinates_eq] at this
    rw [local_value_sq_eq (W := W) int_109, ← pairing_eq_entropy_of_observable (W := W) preserves_sum_symplectic_forms.eventually_norm_sub_fderiv_le_second_variable.1 hf]
    unfold MetricCone.HomogeneousEliminationData at this
    linarith [MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W Z) (finite_coordinate_element W (prime_index_block p j 0 1 ∪ prime_index_block p j m m')),
      MetricCone.matrix_family_pairing_comm (witt_lift_matrix_condition W Z) (witt_lift_matrix_condition W (exi_114 (relation_term_family p j 0 1) (relation_term_family p j m m')))]
  have lift_of_bounded_product : Loc fun ω => relation_term_family p j 0 1 ω + relation_term_family p j m m' ω := preserves_sum_symplectic_forms.eventually_norm_sub_fderiv_le_second_variable.1.smooth_curve_pair_function (observable_relation_combine (· + ·))
  have specialize_bivariate_coeffs_2 : observable_relation (fun ω => residue_vector_pair p j 0 1 ω + residue_vector_pair p j m m' ω) (exi_114 (relation_term_family p j 0 1) (relation_term_family p j m m')) :=
    observable_relation_combine fun x y =>
      Prod.map (residue_coordinate_family_1 p (j + 1)) (residue_coordinate_family_1 p (j + 1)) x + Prod.map (residue_coordinate_family_1 p (j + 1)) (residue_coordinate_family_1 p (j + 1)) y
  have coordinate_not_mem : SquareCornerBounds Ξ (prime_scale_element W j m m') (prime_measure_element W j m m') := by
    refine (bilinear_le_of_corner_bounds R.adj_100 fintype_matrix_fiber trace_ad_mul_ad_eq_dot_product h_loc_20774 (square_corner_refl _ _)).2 (le_of_eq ?_)
    rw [h_loc_6031 (preserves_sum_symplectic_forms.eventually_norm_sub_fderiv_le_second_variable.1.smooth_curve_pair_function specialize_bivariate_coeffs_2) specialize_bivariate_coeffs_2, h_loc_6031 lift_of_bounded_product (observable_relation_combine (· + ·)), h_loc_20774.exists_computable_theta_level.2.1]
  have h_loc_15904 : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (prime_measure_element W j m m') := lie_word_bound_condition.box _ fintype_matrix_fiber _ trace_ad_mul_ad_eq_dot_product
  have integer_ring_data_1 : SquareCornerBounds Ξ u b := by
    unfold SquareCornerBounds; rwa [R.two 0 d0 1 d1 zero_ne_one u b (hu.supported_on_of_depends_on hI.exists_polynomial_relation_of_finrank_lt) (hb.supported_on_of_depends_on hI.exists_polynomial_relation_of_finrank_lt)]
  have h_loc_2651 : witt_lift_matrix_condition W (residue_vector_pair p j 0 1) = witt_lift_matrix_condition W (relation_term_family p j 0 1) := valuation_matrix_eq_of_same_fibers (residue_pair_determined_by_terms 0 1) (terms_determined_by_residue_pair 0 1)
  have h_loc_13568 : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (witt_lift_matrix_condition W (relation_term_family p j 0 1)) := by
    obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
    rw [← h_loc_2651, residue_profile_split D]
    exact lie_word_bound_condition.box _ (R.residue_profile_orthogonality D (fun _ => measurable_bounded_on_fundamental_interval.const 1) d0) _
        (R.residue_profile_orthogonality D (fun _ => measurable_bounded_on_fundamental_interval.const 1) d1)
  have h_loc_20307 := bilinear_pairing_le_of_weighted R.adj_100 analytic_growth_bound_of_local_estimates h_loc_13568 (x := u)
  rw [show weighted_pairing Ξ u b = 0 from integer_ring_data_1, zero_mul, add_zero] at h_loc_20307
  obtain ⟨B, hB, h_le_952⟩ := (measure_union_of_general_position (W := W) hI (general_position_of_ne_1 hmm) hIJ).1
  obtain ⟨B', hB', h_arg_8878⟩ := (measure_union_of_general_position (W := W) (general_position_of_ne zero_ne_one) (general_position_of_ne hmm) hIJ).1
  have h_loc_15673 : bou_100 (residue_vector_pair p j 0 1) b := hb.mono (terms_determined_by_residue_pair 0 1)
  have pu := elimination_of_disjoint (evaluation_of_bounded_parameters hB hu)
  have pb := elimination_of_disjoint (evaluation_of_bounded_parameters hB' h_loc_15673)
  unfold MetricCone.HomogeneousEliminationData at pu pb
  rw [hB.top, h_le_952] at pu
  rw [hB'.top, h_arg_8878, h_loc_2651] at pb
  refine ⟨(bilinear_le_of_corner_bounds R.adj_100 analytic_growth_bound_of_local_estimates (lie_word_bound_condition.smul θ _ h_loc_15904) integer_ring_data_1 (torsion_action_estimate coordinate_not_mem θ)).2 ?_,
    lie_word_bound_condition.box _ analytic_growth_bound_of_local_estimates _ (lie_word_bound_condition.smul θ _ h_loc_15904)⟩
  rw [MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.matrix_family_bilinear_form_smul_right]
  exact mul_le_mul_of_nonneg_left (by unfold prime_scale_element prime_measure_element; linarith) θ.coe_nonneg

omit [W.IsDense] in
theorem local_transform_support {u : W.M.F} (hu : bou_100 (relation_term_family p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    supported_on_variables (prime_index_block p j 0 1 ∪ prime_index_block p j (2 * i + 2) (2 * i + 3)) (local_filtration_transform j θ u i) := by
  have C := (supported_box_cone_and_closed (X := W.M.F) (prime_index_block p j 0 1 ∪ prime_index_block p j (2 * i + 2) (2 * i + 3))).1
  exact C.box _ ((hu.supported_on_of_depends_on (general_position_of_ne_1 (by omega)).exists_polynomial_relation_of_finrank_lt).mono Finset.subset_union_left) _
    (C.smul θ _ (supported_on_union_of_general_position (general_position_of_ne_1 (by omega)) (general_position_of_ne_1 (by omega))
      (disjoint_of_pairwise_ne (by omega))))

theorem compare_local_measure_profiles (D : CommonMeasureFamily W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i))
    (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i)) (θ : ℝ≥0) {u ξ : W.M.F} (hu : bou_100 (relation_term_family p j 0 1) u)
    (mab_100 : SquareCornerBounds (prime_coordinate W j) u (residue_profile_mem D (j + 1) γ (prime_power_residue_family p j 0) ⊞₂ residue_profile_mem D (j + 1) γ' (prime_power_residue_family p j 1)))
    (hξ : ξ = residue_profile_mem D (j + 1) (γ - fun _ _ => θ) (prime_power_residue_family p j 0) ⊞₂
      residue_profile_mem D (j + 1) (γ' - fun _ _ => θ) (prime_power_residue_family p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧
      isi_100 (disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ isi_100 ξ ^ 2 + C / (N + 1) ∧
      ∀ x, supported_on_variables (prime_index_block p j 0 1) x →
        weighted_pairing (prime_coordinate W j) x ξ ≤ dist x (disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have pow_mul_pow_mem := general_position_of_ne (p := p) (j := j) zero_ne_one
  have hU := (general_position_of_ne_1 (p := p) (j := j) zero_ne_one).eventually_norm_sub_fderiv_le_second_variable
  have hs : ∀ {g : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bounded_on_fundamental_interval p (g i)) →
      (∀ i, measurable_bounded_on_fundamental_interval p ((g - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i)) ∧
        ∀ i, measurable_bounded_on_fundamental_interval p ((g ⊓ fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun h => ⟨fun i => (h i).fg_adjoin_and_is_transcendence_basis measurable_const, fun i => (h i).min measurable_const⟩
  obtain ⟨hα, hβ⟩ := hs hγ
  obtain ⟨hα', hβ'⟩ := hs hγ'
  have h1 : ∀ i, measurable_bounded_on_fundamental_interval p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => measurable_bounded_on_fundamental_interval.const 1
  have polynomial_witness_bound := (equivariant_pair_of_measurable (n := j + 1) D hγ θ).sum_bilinear_columns_mul_transpose (equivariant_pair_of_measurable (n := j + 1) D hγ' θ)
  have h_le_2281 := residue_profile_add (j := j) D (γ ⊓ fun _ _ => θ) (γ' ⊓ fun _ _ => θ) 0 1
  set InvolutionPreservingRepresentation := sum_bilinear_columns_mul_transpose (weighted_characteristic_integral (n := j + 1) D (γ ⊓ fun _ _ => θ)) (weighted_characteristic_integral D (γ' ⊓ fun _ _ => θ)) with h_le_69
  have hb : residue_profile_mem D (j + 1) γ (prime_power_residue_family p j 0) ⊞₂ residue_profile_mem D (j + 1) γ' (prime_power_residue_family p j 1) =
      ξ ⊞₂ InvolutionPreservingRepresentation (residue_vector_pair p j 0 1) := by
    rw [hξ, h_le_2281, ← (residue_profile_add_1 D hα hα' hβ hβ' hU).1]
    congr 2 <;> funext i μ <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply] <;>
      [rcases le_total (γ i μ) θ with h | h; rcases le_total (γ' i μ) θ with h | h] <;>
          simp [h, tsub_add_cancel_of_le, tsub_eq_zero_of_le]
  have h_loc_18339 : bou_100 (residue_vector_pair p j 0 1) ξ := by
    rw [hξ, ← residue_profile_add]
    exact joint_parameter_comparison (equivariant_weighted_integral D hα).eqv (equivariant_weighted_integral D hα').eqv pow_mul_pow_mem.eventually_norm_sub_fderiv_le_second_variable
  have hip : θ * matrix_family_bilinear_form ξ (witt_lift_matrix_condition W (residue_vector_pair p j 0 1)) ≤ matrix_family_bilinear_form ξ (InvolutionPreservingRepresentation (residue_vector_pair p j 0 1)) := by
    rw [residue_profile_split D, h_le_2281, hξ, (residue_profile_add_1 D hα hα' h1 h1 hU).2, (residue_profile_add_1 D hα hα' hβ hβ' hU).2,
      (residue_profile_add_smul hα h1 0 (prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable).2.2, (residue_profile_add_smul hα' h1 0 (prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable).2.2,
      (residue_profile_add_smul hα hβ 0 (prime_power_residues_general_position 0).eventually_norm_sub_fderiv_le_second_variable).2.2, (residue_profile_add_smul hα' hβ' 0 (prime_power_residues_general_position 1).eventually_norm_sub_fderiv_le_second_variable).2.2]
    apply le_of_eq
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
        rw [← MeasureTheory.integral_const_mul] <;>
      congr 1 <;> funext μ <;> simp only [Pi.sub_apply, Pi.inf_apply]
    all_goals
      rcases le_total (γ i μ) θ with h | h <;> rcases le_total (γ' i μ) θ with h' | h' <;>
        simp [tsub_eq_zero_of_le, h, h', mul_comm]
  refine ⟨isi_100 (sum_bilinear_columns_mul_transpose (weighted_characteristic_integral (n := j + 1) D ((fun _ _ => θ) - γ)) (weighted_characteristic_integral D ((fun _ _ => θ) - γ'))
      (residue_vector_pair p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, h_arg_3910, R⟩ := exists_invariant_orthogonality_data W j (2 * (m + N) + 4)
  have B := polynomial_witness_bound.disjoint_average_norm_dist_bounds pow_mul_pow_mem (J := fun i => prime_index_block p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (w := fun i => residue_vector_pair p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (fun i => general_position_of_ne (by omega))
    (fun i => disjoint_of_pairwise_ne (by omega)) (fun i i' h => disjoint_of_pairwise_ne (by omega)) h_loc_18339 hip N
  have analytic_growth_bound_of_local_estimates : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (ξ ⊞₂ InvolutionPreservingRepresentation (residue_vector_pair p j 0 1)) :=
    hb ▸ (box_cone_of_compatible_pair R.adj_100).box _ (R.residue_profile_orthogonality D hγ (by omega)) _ (R.residue_profile_orthogonality D hγ' (by omega))
  have hbf : bou_100 (relation_term_family p j 0 1) (ξ ⊞₂ InvolutionPreservingRepresentation (residue_vector_pair p j 0 1)) := by
    rw [← hb, ← residue_profile_add]
    exact (joint_parameter_comparison (equivariant_weighted_integral D hγ).eqv (equivariant_weighted_integral D hγ').eqv pow_mul_pow_mem.eventually_norm_sub_fderiv_le_second_variable).mono (residue_pair_determined_by_terms 0 1)
  have specialization_of_eventually_local : SquareCornerBounds (prime_coordinate W j) u (ξ ⊞₂ InvolutionPreservingRepresentation (residue_vector_pair p j 0 1)) := hb ▸ mab_100
  let y : ℕ → W.M.F := fun i => if i ≤ N then (ξ ⊞₂ InvolutionPreservingRepresentation (residue_vector_pair p j 0 1)) ⊞₂ θ • finite_measure_expression W (prime_index_block p j 0 1 ∪
    prime_index_block p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (residue_vector_pair p j 0 1)
      (residue_vector_pair p j (2 * (m + i) + 2) (2 * (m + i) + 3)) else 0
  let x : ℕ → W.M.F := fun i => if i ≤ N then local_filtration_transform j θ u (m + i) else 0
  have hxy : ∀ i, SquareCornerBounds Ξ (x i) (y i) ∧ Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (y i) := fun i => by
    by_cases hi : i ≤ N
    · simp only [x, y, if_pos hi]
      exact R.weighted_matrix_estimate hp ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ hu hbf analytic_growth_bound_of_local_estimates specialization_of_eventually_local θ
    · simp only [x, y, if_neg hi]
      exact ⟨square_corner_refl _ _, (box_cone_of_compatible_pair R.adj_100).zero⟩
  have mul_pair_matrix_eq_mul_single := squared_average_norm_le R.adj_100 (fun i => (hxy i).2) (fun i => (hxy i).1) N
  have ex : disjoint_average_norm_dist_bounds x N = disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j θ u (m + i)) N := local_submodule_congr_eventually_eq fun i hi => if_pos hi
  have specialize_coefficients := local_submodule_congr_eventually_eq (u := y) (N := N) fun i hi => if_pos hi
  rw [ex] at mul_pair_matrix_eq_mul_single
  rw [← specialize_coefficients] at B
  refine ⟨weighted_pairing Ξ (disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j θ u (m + i)) N) (disjoint_average_norm_dist_bounds y N), matrix_weight_nonneg _ _ _,
    by nlinarith [B.1, mul_pair_matrix_eq_mul_single], ?_⟩
  intro z hz
  have h_loc_7422 : supported_on_variables (prime_index_block p j 0 1) ξ := h_loc_18339.supported_on_of_depends_on pow_mul_pow_mem.exists_polynomial_relation_of_finrank_lt
  have e2 : weighted_pairing (prime_coordinate W j) z ξ = weighted_pairing Ξ z ξ :=
    (R.two 0 (by omega) 1 (by omega) zero_ne_one z ξ hz h_loc_7422).symm
  have valuation_of_lie_reduction_1 := Real.abs_le_sqrt B.2
  rw [abs_of_nonneg dist_nonneg] at valuation_of_lie_reduction_1
  linarith [weighted_dist_triangle Ξ z (disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j θ u (m + i)) N) ξ,
    weighted_dist_triangle Ξ (disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j θ u (m + i)) N) (disjoint_average_norm_dist_bounds y N) ξ,
    projected_distance_le_dist Ξ z (disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j θ u (m + i)) N), projected_distance_le_dist Ξ (disjoint_average_norm_dist_bounds y N) ξ]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
