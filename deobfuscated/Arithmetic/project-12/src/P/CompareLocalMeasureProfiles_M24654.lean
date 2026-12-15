module

public import P.ReduceLieEquationsNeZero_M99996

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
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

theorem general_position_of_ne {a b : ℕ} (h : a ≠ b) : GeneralPosition_1 (prime_index_block p j a b) (residue_vector_pair p j a b) :=
  (general_position_of_ne_1 h).bijective_smul_differential_pow ((residue_coordinate_family_1 p (j + 1)).prodCongr (residue_coordinate_family_1 p (j + 1))).bijective
theorem residue_profile_add (D : CommonMeasureFamily W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) : sum_bilinear_columns_mul_transpose (weighted_characteristic_integral D γ) (weighted_characteristic_integral D γ') (residue_vector_pair p j a b) =
    residue_profile_mem D (j + 1) γ (prime_power_residue_family p j a) ⊞₂ residue_profile_mem D (j + 1) γ' (prime_power_residue_family p j b) := by
  rw [sum_bilinear_columns_mul_transpose, weighted_characteristic_integral, weighted_characteristic_integral]
  congr 2 <;> exact funext fun ω => (residue_coordinate_family_1 p (j + 1)).symm_apply_apply _
omit [Fact p.Prime] in
theorem prime_block_subset_indices {a b d : ℕ} (ha : a < d) (hb : b < d) : prime_index_block p j a b ⊆ prime_measure_indices (p ^ (j + 1)) even_embedding d :=
  Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hb)))
theorem uniformization_add_left {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 e e')) :
    siegel_uniformization_1 (exi_114 (fun ω => e ω + e' ω) e') :=
  let ⟨u, u', i⟩ := uniform_pair_iff.1 h
  have sh := Indep.finite_polynomial_system_estimate u i fun z => Equiv.addRight z
  uniform_pair_iff.2 ⟨sh.1, u', sh.2⟩

variable [W.IsDense] {d : ℕ} {Ξ h_arg_3910 : W.M.F}
theorem InvariantOrthogonalityConditions.orthogonal_of_distinct_residues (R : InvariantOrthogonalityConditions W j d Ξ h_arg_3910) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (witt_lift_matrix_condition W (exi_101 1 1 (prime_power_residue_family p j a) (prime_power_residue_family p j b))) := by
  obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
  have u := (uniform_pair_iff.1 (uniformization_affine_change one_ne_zero 1 (general_position_of_ne_1 (p := p) (j := j) hab).eventually_norm_sub_fderiv_le_second_variable)).1
  rw [← residue_profile_one (D := D) u]
  refine R.admissible_ray_of_local_bounds D _ (fun _ => measurable_bounded_on_fundamental_interval.const 1) _ u fun i hi ω ω' e => ?_
  rw [digit_comp_linear_combination _ _ _ _ hi]
  exact congrArg₂ (fun x y => 1 * x + 1 * y) (congrFun e ⟨a, ha⟩) (congrFun e ⟨b, hb⟩)

omit [W.IsDense] in
theorem InvariantOrthogonalityConditions.residue_profile_orthogonality (R : InvariantOrthogonalityConditions W j d Ξ h_arg_3910) (D : CommonMeasureFamily W) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) {a : ℕ}
    (ha : a < d) : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (residue_profile_mem D (j + 1) γ (prime_power_residue_family p j a)) :=
  R.admissible_ray_of_local_bounds D γ hγ _ (prime_power_residues_general_position a).eventually_norm_sub_fderiv_le_second_variable fun _ _ _ _ e => congrFun e ⟨a, ha⟩

theorem InvariantOrthogonalityConditions.prime_block_orthogonality (R : InvariantOrthogonalityConditions W j d Ξ h_arg_3910) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    SquareCornerBounds Ξ (witt_lift_matrix_condition W fun ω => prime_power_residue_family p j a ω + prime_power_residue_family p j b ω) (witt_lift_matrix_condition W (exi_101 1 1 (prime_power_residue_family p j a) (prime_power_residue_family p j b))) := by
  have g := general_position_of_ne_1 (p := p) (j := j) hab
  have on : ∀ {Z : characteristic_locus → ZMod (p ^ (j + 1))}, observable_relation Z (relation_term_family p j a b) → supported_on_variables (prime_index_block p j a b) (witt_lift_matrix_condition W Z) := fun f =>
    g.supported_on_of_depends_on ((bounded_parameter_set_of_loc (g.eventually_norm_sub_fderiv_le_second_variable.1.smooth_curve_pair_function f)).mono f)
  exact (R.two a ha b hb hab _ _ (on (observable_relation_comp_1 (relation_term_family p j a b) fun x => x.1 + x.2))
    (on (observable_relation_comp_1 (relation_term_family p j a b) fun x => (residue_coordinate_family_1 p _).symm (1 • residue_coordinate_family_1 p _ x.1 + 1 • residue_coordinate_family_1 p _ x.2)))).trans
    (valuation_matrix_add hp g.eventually_norm_sub_fderiv_le_second_variable)

theorem InvariantOrthogonalityConditions.weighted_matrix_estimate (R : InvariantOrthogonalityConditions W j d Ξ h_arg_3910) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m') (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : bou_100 (relation_term_family p j 0 1) u) (hb : bou_100 (relation_term_family p j 0 1) b) (analytic_growth_bound_of_local_estimates : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 b)
    (mab_100 : SquareCornerBounds (prime_coordinate W j) u b) (θ : ℝ≥0) :
    SquareCornerBounds Ξ (u ⊞₂ θ • prime_scale_element W j m m') (b ⊞₂ θ • prime_measure_element W j m m') ∧ Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (b ⊞₂ θ • prime_measure_element W j m m') := by
  have g₀ := general_position_of_ne_1 (p := p) (j := j) zero_ne_one
  have g₁ := general_position_of_ne_1 (p := p) (j := j) hm.2.2
  have disjoint_span_image_1 : Disjoint (prime_index_block p j 0 1) (prime_index_block p j m m') := disjoint_of_pairwise_ne (by omega)
  have g := g₀.exi_114 g₁ disjoint_span_image_1
  have cone := box_cone_of_compatible_pair R.adj_100
  let A : characteristic_locus → _ := fun ω => relation_term_family p j 0 1 ω + relation_term_family p j m m' ω
  let A' : characteristic_locus → _ := fun ω => residue_vector_pair p j 0 1 ω + residue_vector_pair p j m m' ω
  obtain ⟨eval_det_mul_det_mem, -, iA⟩ := uniform_pair_iff.1 (uniformization_add_left (finite_group_coordinate_comparison g.eventually_norm_sub_fderiv_le_second_variable))
  obtain ⟨h_loc_8035, -, h_loc_20611⟩ := uniform_pair_iff.1 (uniformization_add_left (finite_group_coordinate_comparison ((general_position_of_ne zero_ne_one).exi_114 (general_position_of_ne hm.2.2) disjoint_span_image_1).eventually_norm_sub_fderiv_le_second_variable))
  simp only [add_comm (relation_term_family p j m m' _)] at eval_det_mul_det_mem iA
  simp only [add_comm (residue_vector_pair p j m m' _)] at h_loc_8035 h_loc_20611
  replace h_loc_20611 : Indep A' (relation_term_family p j 0 1) := h_loc_20611.mono (fun _ _ e => e) fun _ _ e =>
    ((residue_coordinate_family_1 p (j + 1)).prodCongr (residue_coordinate_family_1 p (j + 1))).injective e
  have eA := independent_sum_and_orthogonality (W := W) (uniform_marginals_and_independence eval_det_mul_det_mem).2.2
  have h_loc_23199 : siegel_uniformization_1 (exi_114 (exi_101 1 1 (prime_power_residue_family p j 0) (prime_power_residue_family p j m)) (exi_101 1 1 (prime_power_residue_family p j 1) (prime_power_residue_family p j m'))) := by
    convert h_loc_8035.comp (uniform_fibers_of_equiv ((residue_coordinate_family_1 p (j + 1)).symm.prodCongr (residue_coordinate_family_1 p (j + 1)).symm)) using 1
    funext ω
    simp [exi_101, residue_vector_pair]
  have eB := independent_sum_and_orthogonality (W := W) (uniform_pair_iff.1 h_loc_23199).2.2
  have iterate_le_growth_bound : witt_lift_matrix_condition W A' = witt_lift_matrix_condition W (exi_101 1 1 (prime_power_residue_family p j 0) (prime_power_residue_family p j m)) ⊞₂ witt_lift_matrix_condition W (exi_101 1 1 (prime_power_residue_family p j 1) (prime_power_residue_family p j m')) := by
    rw [← eB.1]
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simpa [A', exi_101, residue_vector_pair] using e
  have k₀ := R.orthogonal_of_distinct_residues (a := 0) (by omega) hd.1 (by omega)
  have k₁ := R.orthogonal_of_distinct_residues (a := 1) (by omega) hd.2 (by omega)
  have pow_mul_unit_identity : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (θ • witt_lift_matrix_condition W A') := cone.smul θ _ (iterate_le_growth_bound ▸ cone.box _ k₀ _ k₁)
  have n746359 : SquareCornerBounds Ξ (witt_lift_matrix_condition W A) (witt_lift_matrix_condition W A') := by
    rw [iterate_le_growth_bound, show witt_lift_matrix_condition W A = _ from eA.1]
    exact (bilinear_le_of_corner_bounds R.adj_100 k₀ k₁ (R.prime_block_orthogonality hp (by omega) hd.1 (by omega)) (R.prime_block_orthogonality hp (by omega) hd.2 (by omega))).2
      (eB.2.trans eA.2.symm).le
  have nu : SquareCornerBounds Ξ u b := by
    rw [SquareCornerBounds, R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ (g₀.supported_on_of_depends_on hu) (g₀.supported_on_of_depends_on hb)]
    exact mab_100
  have n₁ : SquareCornerBounds Ξ (u ⊞₂ θ • witt_lift_matrix_condition W A) (b ⊞₂ θ • witt_lift_matrix_condition W A') := (bilinear_le_of_corner_bounds R.adj_100 analytic_growth_bound_of_local_estimates pow_mul_unit_identity nu (torsion_action_estimate n746359 θ)).2 (by
    rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm, matrix_family_pairing_comm u, bilinear_form_eq_zero_of_indep iA (mem_polar_cone_of_local eval_det_mul_det_mem.1) (bounded_parameter_set_of_loc eval_det_mul_det_mem.1) hu,
      bilinear_form_eq_zero_of_indep h_loc_20611 (mem_polar_cone_of_local h_loc_8035.1) (bounded_parameter_set_of_loc h_loc_8035.1) hb])
  set B := FilteredNilpotentGenerators.extract_weighted_indices (prime_index_block p j 0 1 ∪ prime_index_block p j m m')
  have transformed_component : observable_relation A (exi_114 (relation_term_family p j 0 1) (relation_term_family p j m m')) := observable_relation_comp_1 (exi_114 _ _) fun x => x.1 + x.2
  have h_loc_15632 : observable_relation A' (exi_114 (relation_term_family p j 0 1) (relation_term_family p j m m')) :=
    observable_relation_comp_1 (exi_114 _ _) fun x => Prod.map (residue_coordinate_family_1 p _) (residue_coordinate_family_1 p _) x.1 + Prod.map (residue_coordinate_family_1 p _) (residue_coordinate_family_1 p _) x.2
  have ou : B.power_series_evaluation_condition u := evaluation_of_bounded_parameters g.is (hu.mono (observable_relation_prime_power_zero_one _ _))
  have permuted_coordinate_valuation_gap : B.power_series_evaluation_condition b := evaluation_of_bounded_parameters g.is (hb.mono (observable_relation_prime_power_zero_one _ _))
  have h_loc_16640 : B.power_series_evaluation_condition (witt_lift_matrix_condition W A) := evaluation_of_bounded_parameters g.is ((bounded_parameter_set_of_loc eval_det_mul_det_mem.1).mono transformed_component)
  have h_loc_1245 : B.power_series_evaluation_condition (witt_lift_matrix_condition W A') := evaluation_of_bounded_parameters g.is ((bounded_parameter_set_of_loc h_loc_8035.1).mono h_loc_15632)
  have norm_lt_one_of_trace_bounds : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (B.exi_106 W) := by
    rw [extract_coordinates_eq]
    exact R.neg _ (Finset.union_subset (prime_block_subset_indices (by omega) (by omega)) (prime_block_subset_indices hd.1 hd.2))
  have kt : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (B.top W) := by
    obtain ⟨D⟩ := exists_indep_uniform_split (W := W)
    have fintype_matrix_fiber : ∀ a < d, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (witt_lift_matrix_condition W (prime_power_residue_family p j a)) := fun a ha =>
      residue_profile_one (D := D) (prime_power_residues_general_position (p := p) (j := j) a).eventually_norm_sub_fderiv_le_second_variable ▸ R.residue_profile_orthogonality D (fun _ => measurable_bounded_on_fundamental_interval.const 1) ha
    rw [g.is.top, (independent_sum_and_orthogonality (g₀.alg_100 g₁ disjoint_span_image_1)).1, (independent_sum_and_orthogonality (uniform_pair_iff.1 g₀.eventually_norm_sub_fderiv_le_second_variable).2.2).1,
      (independent_sum_and_orthogonality (uniform_pair_iff.1 g₁.eventually_norm_sub_fderiv_le_second_variable).2.2).1]
    exact cone.box _ (cone.box _ (fintype_matrix_fiber 0 (by omega)) _ (fintype_matrix_fiber 1 (by omega))) _ (cone.box _ (fintype_matrix_fiber m hd.1) _ (fintype_matrix_fiber m' hd.2))
  have k₂ := cone.box _ analytic_growth_bound_of_local_estimates _ pow_mul_unit_identity
  rw [prime_scale_element, prime_measure_element, finite_measure_expression, finite_measure_expression, ← extract_coordinates_eq, scaled_add_assoc ou h_loc_16640, scaled_add_assoc permuted_coordinate_valuation_gap h_loc_1245]
  refine ⟨(bilinear_le_of_corner_bounds R.adj_100 k₂ (cone.smul θ _ norm_lt_one_of_trace_bounds) n₁ (square_corner_refl _ _)).2 ?_, cone.box _ k₂ _ (cone.smul θ _ norm_lt_one_of_trace_bounds)⟩
  have h₁ := bilinear_pairing_le_of_weighted (x := u ⊞₂ θ • witt_lift_matrix_condition W A) R.adj_100 k₂ kt
  have h₂ : _ + _ = _ := elimination_of_disjoint ((box_cone_and_is_closed B).1.box _ ou _ ((box_cone_and_is_closed B).1.smul θ _ h_loc_16640))
  have h₃ : _ + _ = _ := elimination_of_disjoint ((box_cone_and_is_closed B).1.box _ permuted_coordinate_valuation_gap _ ((box_cone_and_is_closed B).1.smul θ _ h_loc_1245))
  rw [n₁, zero_mul, add_zero] at h₁
  rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right]
  exact mul_le_mul_of_nonneg_left (by linarith) θ.2

omit [W.IsDense] in
theorem local_transform_support {u : W.M.F} (hu : bou_100 (relation_term_family p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    supported_on_variables (prime_index_block p j 0 1 ∪ prime_index_block p j (2 * i + 2) (2 * i + 3)) (local_filtration_transform j θ u i) :=
  (supported_box_cone_and_closed _).1.box _ (((general_position_of_ne_1 zero_ne_one).supported_on_of_depends_on hu).mono Finset.subset_union_left) _
    ((supported_box_cone_and_closed _).1.smul θ _
      (supported_on_union_of_general_position (general_position_of_ne_1 zero_ne_one) (general_position_of_ne_1 (by omega)) (disjoint_of_pairwise_ne (by omega))))

theorem compare_local_measure_profiles (D : CommonMeasureFamily W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bounded_on_fundamental_interval p (γ i)) (hγ' : ∀ i, measurable_bounded_on_fundamental_interval p (γ' i))
    (θ : ℝ≥0) {u ξ : W.M.F} (hu : bou_100 (relation_term_family p j 0 1) u)
    (mab_100 : SquareCornerBounds (prime_coordinate W j) u (residue_profile_mem D (j + 1) γ (prime_power_residue_family p j 0) ⊞₂ residue_profile_mem D (j + 1) γ' (prime_power_residue_family p j 1)))
    (hξ : ξ = residue_profile_mem D (j + 1) (γ - fun _ _ => θ) (prime_power_residue_family p j 0) ⊞₂ residue_profile_mem D (j + 1) (γ' - fun _ _ => θ) (prime_power_residue_family p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧ isi_100 (disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ isi_100 ξ ^ 2 + C / (N + 1) ∧
      ∀ x, supported_on_variables (prime_index_block p j 0 1) x →
        weighted_pairing (prime_coordinate W j) x ξ ≤ dist x (disjoint_average_norm_dist_bounds (fun i => local_filtration_transform j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have g₀ := general_position_of_ne_1 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, -⟩ := uniform_pair_iff.1 g₀.eventually_norm_sub_fderiv_le_second_variable
  have data := (equivariant_pair_of_measurable (n := j + 1) D hγ θ).sum_bilinear_columns_mul_transpose (equivariant_pair_of_measurable (n := j + 1) D hγ' θ)
  have pos : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → ∀ i, measurable_bounded_on_fundamental_interval p ((γ - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun hγ i => (hγ i).fg_adjoin_and_is_transcendence_basis measurable_const
  have low : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → ∀ i, measurable_bounded_on_fundamental_interval p ((γ ⊓ fun _ _ => θ) i) :=
    fun hγ i => (hγ i).min measurable_const
  have split : ∀ γ : ℕ → ℝ → ℝ≥0, (γ - fun _ _ => θ) + (γ ⊓ fun _ _ => θ) = γ := fun γ => by
    funext i μ
    exact tsub_add_min
  have h_loc_20147 : bou_100 (relation_term_family p j 0 1) ξ := hξ ▸ joint_parameter_comparison (residue_profile_equivariant (pos hγ)).eqv (residue_profile_equivariant (pos hγ')).eqv g₀.eventually_norm_sub_fderiv_le_second_variable
  have antilinear_part_eq := (residue_profile_add_1 D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.eventually_norm_sub_fderiv_le_second_variable).1
  rw [split, split, ← hξ, ← residue_profile_add D (γ ⊓ _)] at antilinear_part_eq
  have hip : θ * matrix_family_bilinear_form ξ (witt_lift_matrix_condition W (residue_vector_pair p j 0 1)) ≤
      matrix_family_bilinear_form ξ (sum_bilinear_columns_mul_transpose (weighted_characteristic_integral D (γ ⊓ fun _ _ => θ)) (weighted_characteristic_integral D (γ' ⊓ fun _ _ => θ)) (residue_vector_pair p j 0 1)) := by
    have one : ∀ {γ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bounded_on_fundamental_interval p (γ i)) → ∀ {L : characteristic_locus → ZMod (p ^ (j + 1))}, siegel_uniformization_1 L →
        matrix_family_bilinear_form (residue_profile_mem D _ (γ - fun _ _ => θ) L) (residue_profile_mem D _ (fun _ _ => θ) L) =
          matrix_family_bilinear_form (residue_profile_mem D _ (γ - fun _ _ => θ) L) (residue_profile_mem D _ (γ ⊓ fun _ _ => θ) L) := fun {γ} hγ L hL => by
      rw [(residue_profile_add_smul (pos hγ) (fun _ => measurable_bounded_on_fundamental_interval.const θ) 1 hL).2.2, (residue_profile_add_smul (pos hγ) (low hγ) 1 hL).2.2]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun μ => ?_)
      rcases le_total (γ i μ) θ with h | h <;> simp [h, tsub_eq_zero_of_le]
    rw [← matrix_family_bilinear_form_smul_right, valuation_matrix_eq_of_same_fibers (Z := residue_vector_pair p j 0 1) (Z' := relation_term_family p j 0 1) (observable_relation_comp_1 _ _) fun _ _ e =>
        ((residue_coordinate_family_1 p (j + 1)).prodCongr (residue_coordinate_family_1 p (j + 1))).injective e,
      (independent_sum_and_orthogonality (uniform_pair_iff.1 g₀.eventually_norm_sub_fderiv_le_second_variable).2.2).1, smul_metric_cone_box, ← residue_profile_constant D θ u₀, ← residue_profile_constant D θ u₁, residue_profile_add, hξ,
      (residue_profile_add_1 D (pos hγ) (pos hγ') (low hγ) (low hγ') g₀.eventually_norm_sub_fderiv_le_second_variable).2,
      (residue_profile_add_1 D (pos hγ) (pos hγ') (fun _ => measurable_bounded_on_fundamental_interval.const θ) (fun _ => measurable_bounded_on_fundamental_interval.const θ) g₀.eventually_norm_sub_fderiv_le_second_variable).2,
      one hγ u₀, one hγ' u₁]
  refine ⟨isi_100 (sum_bilinear_columns_mul_transpose (weighted_characteristic_integral D ((fun _ _ => θ) - γ)) (weighted_characteristic_integral D ((fun _ _ => θ) - γ')) (residue_vector_pair p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, h_arg_3910, R⟩ := exists_invariant_orthogonality_data W j (2 * (m + N) + 4)
  obtain ⟨b₁, b₂⟩ := data.disjoint_average_norm_dist_bounds (general_position_of_ne zero_ne_one) (J := fun i => prime_index_block p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (fun i => general_position_of_ne (by omega)) (fun i => disjoint_of_pairwise_ne (by omega)) (fun i i' h => disjoint_of_pairwise_ne (by omega))
    (h_loc_20147.mono fun _ _ e => ((residue_coordinate_family_1 p (j + 1)).prodCongr (residue_coordinate_family_1 p (j + 1))).injective e) hip N
  rw [← antilinear_part_eq] at b₁ b₂
  have cone := box_cone_of_compatible_pair R.adj_100
  have step := fun i => R.weighted_matrix_estimate hp (m := 2 * (m + min i N) + 2) (m' := 2 * (m + min i N) + 3) (by omega)
    (by omega) hu (joint_parameter_comparison (residue_profile_equivariant hγ).eqv (residue_profile_equivariant hγ').eqv g₀.eventually_norm_sub_fderiv_le_second_variable)
    (cone.box _ (R.residue_profile_orthogonality D hγ (by omega)) _ (R.residue_profile_orthogonality D hγ' (by omega))) mab_100 θ
  have d3 := squared_average_norm_le R.adj_100 (fun i => (step i).2) (fun i => (step i).1) N
  rw [local_submodule_congr_eventually_eq (v := fun i => local_filtration_transform j θ u (m + i)) fun i hi => by rw [min_eq_left hi, local_filtration_transform],
    local_submodule_congr_eventually_eq (u := fun i => _ ⊞₂ θ • prime_measure_element W j _ _) fun i hi => by rw [min_eq_left hi]] at d3
  refine ⟨_, matrix_weight_nonneg _ _ _, d3.trans b₁, fun x hx => ?_⟩
  rw [prime_coordinate, ← R.two 0 (by omega) 1 (by omega) zero_ne_one _ _ hx (g₀.supported_on_of_depends_on h_loc_20147), add_assoc]
  exact (weighted_dist_triangle _ _ _ _).trans (add_le_add (projected_distance_le_dist _ _ _) ((weighted_dist_triangle _ _ _ _).trans
    (add_le_add le_rfl ((projected_distance_le_dist _ _ _).trans (Real.le_sqrt_of_sq_le b₂)))))

end Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures
