module
public import P.AffineRelationSystem_M23717
public import P.PowMulMemOfSpanMulLe_M04117
public import P.DistLeOfRareResidueError_M99724
public import P.FlatConditionTranspose_M03472
public import P.FiniteCoordinateProjectionDependsOn_M61418

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime]

def compare_local_measure_profiles (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) := ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem bijective_prime_power_digit_split {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (dist_le_of_rare_residue_error p j x, compare_local_measure_profiles p n j x) := by
  have pow : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have val : ∀ x : ZMod (p ^ n), (compare_local_measure_profiles p n j x).val = x.val / p ^ j := fun x =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow ▸ x.val_lt))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simpa using pow⟩
  have low : x.val % p ^ j = y.val % p ^ j := by
    simpa only [dist_le_of_rare_residue_error, ZMod.val_natCast] using congrArg (fun q => q.1.val) e
  have high : x.val / p ^ j = y.val / p ^ j := by
    simpa only [val] using congrArg (fun q => q.2.val) e
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod x.val (p ^ j), low, high, Nat.div_add_mod]

variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : WeightedIrreducibilityBounds p m}

abbrev signed_matrix_term (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : prime_measure_index := sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (ι l)

def omit_coordinate (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset prime_measure_index := (prime_measure_indices (p ^ (m + 1)) ι d).erase (signed_matrix_term p m ι l)

omit [Fact p.Prime] in
theorem disjoint_signed_term_omit : Disjoint {signed_matrix_term p m ι l} (omit_coordinate p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)

omit [Fact p.Prime] in
theorem signed_term_mem_omit_coordinate {k : ℕ} (hk : k < d) (ne : k ≠ l) : signed_matrix_term p m ι k ∈ omit_coordinate p m ι l d :=
  Finset.mem_erase.2 ⟨fun e => ne (ι.injective (ResidueLinearAlgebra.factorial_exp_bound_inj.1 e)), ResidueLinearAlgebra.mem_index_set_iff.2 ⟨k, hk, rfl⟩⟩

omit [Fact p.Prime] in
theorem insert_signed_term_eq_prime_indices (hl : l < d) : omit_coordinate p m ι l d ∪ {signed_matrix_term p m ι l} = prime_measure_indices (p ^ (m + 1)) ι d := by
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact Finset.insert_erase (ResidueLinearAlgebra.mem_index_set_iff.2 ⟨l, hl, rfl⟩)

omit [Fact p.Prime] in
theorem depends_on_of_index_mem {I : Finset prime_measure_index} (h : signed_matrix_term p m ι l ∈ I) : DependsOn (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (I : Set prime_measure_index) := by
  rw [exists_valuation_comparison_family, lie_preservation_equations, gram_single_eq]
  exact ResidueLinearAlgebra.depends_on_local_coordinates h

omit [Fact p.Prime] in
theorem eq_zero_of_mem_hyp {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h : a ∈ hyp 1 l) : a l = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lapply l))).2 ?_ h
  rintro _ ⟨k, hk, rfl⟩
  exact Finsupp.single_eq_of_ne' hk

omit [Fact p.Prime] in
theorem residue_depends_on_omitted_coordinates (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (prime_power_residue_function ι N) (omit_coordinate p m ι l d : Set prime_measure_index) := fun ω ω' e => funext fun a => by
  simp only [prime_power_residue_function, exists_valuation_comparison_family, gram_form_eq_quadratic_of_sum]
  refine Finsupp.sum_congr fun k hk => congrArg (a.1 k * ·) (ResidueLinearAlgebra.depends_on_local_coordinates (signed_term_mem_omit_coordinate ?_ ?_) e)
  · exact (Finsupp.mem_supported _ _).1 (h a.2) hk
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hk (eq_zero_of_mem_hyp (h' a.2))

theorem lie_equations_valuation_comparison : (FilteredNilpotentGenerators.extract_weighted_indices {signed_matrix_term p m ι l}).Is (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  rw [exists_valuation_comparison_family, lie_preservation_equations, gram_single_eq]
  exact factorial_exp_bound_spec (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt) _

theorem weighted_integer_admissible : matrix_absolute_value_condition_1 (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) := local_fraction_spec 1 l

theorem lie_equations_uniformization : siegel_uniformization_1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := uniformization_of_residue_condition weighted_integer_admissible

variable {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0} (ok : AffineRelationSystem p γ lam)
namespace DerivationEmbeddingInvariance
include ok

theorem exists_bounded_automorphy_factor {n j : ℕ} (hj : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : ∃ y, mem_polar_cone_1 y ∧ bou_100 E y ∧
    S.G γ n j E ⊞₂ y = lam • witt_lift_matrix_condition W E ∧
    ∀ j' ≤ j, lam * matrix_family_bilinear_form (S.G γ n j' E) (witt_lift_matrix_condition W E) ≤ matrix_family_bilinear_form (S.G γ n j' E) (S.G γ n j E) + matrix_family_bilinear_form (S.G γ n j' E) y := by
  have bij := bijective_prime_power_digit_split (p := p) hj
  have two : siegel_uniformization_1 (exi_114 (dist_le_of_rare_residue_error p j ∘ E) (compare_local_measure_profiles p n j ∘ E)) := FiniteMeasureModels.siegel_uniformization_comp_equiv hE (.ofBijective _ bij)
  obtain ⟨u₁, finite_index_system_data, ind⟩ := uniform_pair_iff.1 two
  have co := S.equivariant_filtration_co ok.pf lam j
  have h_loc_20774 : mem_polar_cone_1 (lam • witt_lift_matrix_condition W (compare_local_measure_profiles p n j ∘ E)) := (mem_polar_cone_of_local finite_index_system_data.1).smul lam
  have arithmetic_parameter_bound_3 : bou_100 (compare_local_measure_profiles p n j ∘ E) (lam • witt_lift_matrix_condition W (compare_local_measure_profiles p n j ∘ E)) := (box_cone_and_is_closed_of_bounded_parameters _).1.smul lam _ (bounded_parameter_set_of_loc finite_index_system_data.1)
  have low : ∀ j' ≤ j, S.G γ n j' E = S.G γ j j' (dist_le_of_rare_residue_error p j ∘ E) := fun j' h => by rw [← S.filtration_up_trans h hj]
  have equivariant_filtration_assignment_of_approx := fun j' (h : j' ≤ j) => S.equivariant_filtration_of_le ok.pf h
  refine ⟨S.co γ lam j (dist_le_of_rare_residue_error p j ∘ E) ⊞₂ lam • witt_lift_matrix_condition W (compare_local_measure_profiles p n j ∘ E),
    (indep_sum_polar_properties ind (co.preserved_under_nonneg_shift _ u₁) (co.eqv.exists_base_coordinates_of_galois_stable_line u₁) arithmetic_parameter_bound_3).2 h_loc_20774,
    (box_cone_and_is_closed_of_bounded_parameters E).1.box _ ((co.eqv.exists_base_coordinates_of_galois_stable_line u₁).mono (FiniteMeasureModels.observable_relation_comp_1 E _)) _ (arithmetic_parameter_bound_3.mono (FiniteMeasureModels.observable_relation_comp_1 E _)), ?_,
    fun j' h => ?_⟩
  · rw [low j le_rfl, binary_sum_comm, binary_sum_comm (S.co _ _ _ _),
      ← (indep_dist_and_assoc ind.symm h_loc_20774 arithmetic_parameter_bound_3 (co.eqv.exists_base_coordinates_of_galois_stable_line u₁) ((equivariant_filtration_assignment_of_approx j le_rfl).eqv.exists_base_coordinates_of_galois_stable_line u₁)).2, binary_sum_comm (S.co _ _ _ _),
      S.add_complement_eq_smul ok.pf ok.le u₁, ← smul_metric_cone_box, binary_sum_comm, ← (independent_sum_and_orthogonality ind).1]
    exact congrArg _ (valuation_matrix_eq_of_same_fibers (FiniteMeasureModels.observable_relation_comp_1 E fun x => (dist_le_of_rare_residue_error p j x, compare_local_measure_profiles p n j x))
      fun _ _ e => bij.1 e)
  · have lower := pairing_box_add_of_opposite (S.G γ n j' E) (S.co γ lam j (dist_le_of_rare_residue_error p j ∘ E)) (lam • witt_lift_matrix_condition W (compare_local_measure_profiles p n j ∘ E))
    have gram := S.gram γ γ n j' j E ok.pf ok.pf (h.trans hj) hj hE
    rw [min_eq_left h] at gram
    rw [matrix_family_pairing_comm _ (witt_lift_matrix_condition W E), S.pairing_eq_index_mul ok.pf (h.trans hj) hE, gram]
    nth_rw 1 2 [low j' h] at lower
    rw [S.profile_coefficient_eq_scaled_difference ok.pf ok.le h u₁, bilinear_form_eq_zero_of_indep ind ((equivariant_filtration_assignment_of_approx j' h).preserved_under_nonneg_shift _ u₁) ((equivariant_filtration_assignment_of_approx j' h).eqv.exists_base_coordinates_of_galois_stable_line u₁) arithmetic_parameter_bound_3] at lower
    linarith

theorem exists_compatible_filtration_pair (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    Mri_100.compatible_ring_filtrations (S.G γ (m + 1) j (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) o ∧ mem_polar_cone_1 o ∧ supported_on_variables {signed_matrix_term p m ι l} o ∧
      ∀ j' ≤ j, Mri_100.weighted_witt_matrix_condition (S.G γ (m + 1) j (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) o (S.G γ (m + 1) j' (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) := by
  obtain ⟨y, hN, fix, sum, prod⟩ := S.exists_bounded_automorphy_factor ok hj (lie_equations_uniformization (ι := ι) (l := l))
  have on := fun j' (h : j' ≤ j) =>
    ((S.equivariant_filtration_of_le ok.pf (h.trans hj)).eqv.exists_base_coordinates_of_galois_stable_line (lie_equations_uniformization (ι := ι) (l := l))).on lie_equations_valuation_comparison.ge
  obtain ⟨adj_100, hN', finset_condition_4, the_104⟩ := polar_cone_membership_pair ⟨hN, fix.on lie_equations_valuation_comparison.ge⟩ (on j le_rfl) (by rw [sum, lie_equations_valuation_comparison.top])
  refine ⟨_, adj_100, hN', by simpa [FilteredNilpotentGenerators.power_series_evaluation_condition, FilteredNilpotentGenerators.extract_weighted_indices] using finset_condition_4, fun j' h => the_104 _ (on j' h) ?_⟩
  rw [lie_equations_valuation_comparison.top]
  exact prod j' h

theorem sum_eq_term_add_erase (hl : l < d) :
    (prime_power_fiber_scaling_finset_sum (Finset.range d) fun k => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m))) =
      S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊞₂
        prime_power_fiber_scaling_finset_sum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  have co := S.equivariant_filtration_co ok.pf lam (m + 1)
  obtain ⟨𝒦, flat, mem, -⟩ := exists_pairing_cone_subset_polar (joint_iff_marginals_and_independence.1 (uniformization_of_basis_images (ι := ι) (1 : fib_100 p m) d)).2
    (x := fun k : Fin d => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m))) fun k => ⟨co.preserved_under_nonneg_shift _ lie_equations_uniformization, co.eqv.exists_base_coordinates_of_galois_stable_line lie_equations_uniformization⟩
  have ins := Finset.insert_erase (Finset.mem_range.2 hl)
  nth_rw 1 [← ins]
  exact uniformized_polar_family_bound flat (Finset.notMem_erase l _) fun k hk => mem ⟨k, Finset.mem_range.1 (ins ▸ hk)⟩

theorem supported_on_omit_coordinate (hl : l < d) (nonproportional_of_distinct_unit_residues : ∀ k, d ≤ k → lie_preservation_equations k ∈ N) (mem : lie_preservation_equations l ∈ N) :
    supported_on_variables (omit_coordinate p m ι l d) (S.blo_106 γ lam ι N) := by
  set N₀ := N ⊓ low p m d ⊓ hyp 1 l with hN₀
  set J := omit_coordinate p m ι l d
  set E := exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)
  have h_loc_20226 : N₀.FG := fg_of_le_1 (low_fg d) (inf_le_left.trans inf_le_right)
  have line : homogeneous_gluing_base_change (lie_preservation_equations l) (m + 1) ≤ N ⊓ low p m d := by
    rw [gluing_at_succ, Submodule.span_singleton_le_iff_mem]
    exact ⟨mem, Finsupp.single_mem_supported _ _ hl⟩
  have compl : IsCompl (homogeneous_gluing_base_change (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1)) (hyp 1 l) := gluing_at_succ (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) ▸ is_compl_span_hyperplane 1 l
  have split : S.irreducibility_scalar γ ι (N ⊓ low p m d) = S.G γ (m + 1) (m + 1) E ⊞₂ S.irreducibility_scalar γ ι N₀ := by
    rw [← S.gluing_component_eq_comparison ok.pf weighted_integer_admissible le_rfl, S.scalar_join_meet_identity ok.pf (homogeneous_base_change_fg _ _) h_loc_20226,
      (compl.disjoint.mono_right inf_le_right).eq_bot, S.irreducibility_scalar_bot ok.pf, box_zero_eq_top, hN₀, inf_comm _ (hyp 1 l),
      ← sup_inf_assoc_of_le _ line, compl.sup_eq_top, top_inf_eq]
  have co := S.equivariant_filtration_co ok.pf lam (m + 1)
  have top := S.equivariant_filtration_of_le ok.pf (le_refl (m + 1))
  have sum := S.add_complement_eq_smul ok.pf ok.le (lie_equations_uniformization (ι := ι) (l := l) (m := m))
  have h_loc_4578 : bou_100 (fin_110 J) (S.irreducibility_scalar γ ι N₀) := (S.prime_profile_mem_and_norm_sq ok.pf h_loc_20226).2.1.mono
    (FiniteWeights_1.observable_of_depends_on_coordinates (residue_depends_on_omitted_coordinates (inf_le_left.trans inf_le_right) inf_le_right))
  set C := prime_power_fiber_scaling_finset_sum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m))
  have exists_cartan_fixed_pointwise : bou_100 (fin_110 J) C := (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun k hk => (co.eqv.exists_base_coordinates_of_galois_stable_line lie_equations_uniformization).mono
    (FiniteWeights_1.observable_of_depends_on_coordinates (depends_on_of_index_mem
      (signed_term_mem_omit_coordinate (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))))
  have h_loc_19461 : DependsOn E ({signed_matrix_term p m ι l} : Finset prime_measure_index) := depends_on_of_index_mem (Finset.mem_singleton_self _)
  have ind : Indep E (fin_110 J) := indep_of_disjoint_supports h_loc_19461 (FiniteMeasureModels.finite_coordinate_projection_depends_on J) disjoint_signed_term_omit
  have o := ((finite_coordinate_compatible_pair (W := W) (prime_measure_indices (p ^ (m + 1)) ι d)).smul lam).symm
  have exists_kernel_vector_detecting_rows : ∀ {y : W.M.F}, bou_100 E y → supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) y := fun h =>
    (h.supported_on_of_depends_on h_loc_19461).mono (insert_signed_term_eq_prime_indices hl ▸ Finset.subset_union_right)
  have h_loc_4494 : ∀ {y : W.M.F}, bou_100 (fin_110 J) y → supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) y := fun h =>
    (h.supported_on_of_depends_on (FiniteMeasureModels.finite_coordinate_projection_depends_on J)).mono (Finset.erase_subset _ _)
  have local_derivation_defect_le := fun {y : W.M.F} (h : supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) y) =>
    ((finite_coordinate_compatible_pair _).weighted_matrix_condition_smul_1 h.the_104 lam).symm
  have cone := (supported_box_cone_and_closed (X := W.M.F) (prime_measure_indices (p ^ (m + 1)) ι d)).1
  have fixed_vector_of_unipotent_conjugacy := (box_cone_and_is_closed_of_bounded_parameters _).1.box _ h_loc_4578 _ exists_cartan_fixed_pointwise
  have mem_subfield_of_fixed_by_aut : bou_100 E (lam • witt_lift_matrix_condition W E) := (box_cone_and_is_closed_of_bounded_parameters _).1.smul lam _ (bounded_parameter_set_of_loc ⟨_, h_loc_19461⟩)
  have drop : finite_coordinate_element W J = witt_lift_matrix_condition W E ⊞₂ finite_coordinate_element W (prime_measure_indices (p ^ (m + 1)) ι d) := by
    rw [finite_coordinate_union_eq disjoint_signed_term_omit.symm, insert_signed_term_eq_prime_indices hl, ← lie_equations_valuation_comparison.top]
    rfl
  rw [S.decompose_at_filtration_cut ok nonproportional_of_distinct_unit_residues, split, prime_model_element, S.sum_eq_term_add_erase ok hl,
    ← o.independent_sum_assoc (local_derivation_defect_le (cone.box _ (exists_kernel_vector_detecting_rows (top.eqv.exists_base_coordinates_of_galois_stable_line lie_equations_uniformization)) _ (h_loc_4494 h_loc_4578)))
      (local_derivation_defect_le (cone.box _ (exists_kernel_vector_detecting_rows (co.eqv.exists_base_coordinates_of_galois_stable_line lie_equations_uniformization)) _ (h_loc_4494 exists_cartan_fixed_pointwise))),
    (polar_cone_of_indep ind (top.preserved_under_nonneg_shift _ lie_equations_uniformization) (co.preserved_under_nonneg_shift _ lie_equations_uniformization) (sum ▸ (mem_polar_cone_of_local ⟨_, h_loc_19461⟩).smul lam)
      (top.eqv.exists_base_coordinates_of_galois_stable_line lie_equations_uniformization) (co.eqv.exists_base_coordinates_of_galois_stable_line lie_equations_uniformization) h_loc_4578 exists_cartan_fixed_pointwise).2.2, sum, binary_sum_comm (lam • witt_lift_matrix_condition W E),
    o.independent_sum_assoc (local_derivation_defect_le (h_loc_4494 fixed_vector_of_unipotent_conjugacy)) (local_derivation_defect_le (exists_kernel_vector_detecting_rows mem_subfield_of_fixed_by_aut)), ← smul_metric_cone_box, ← drop]
  exact (supported_box_cone_and_closed J).1.box _ (fixed_vector_of_unipotent_conjugacy.supported_on_of_depends_on (FiniteMeasureModels.finite_coordinate_projection_depends_on J)) _
    ((supported_box_cone_and_closed J).1.smul lam _ (FiniteWeights_1.supported_on_finite_coordinates J))

theorem exists_support_omit_coordinate (h : fiber_irreducibility_condition 1 l N) : ∃ d, supported_on_variables (omit_coordinate p m ι l d) (S.blo_106 γ lam ι N) := by
  rcases h with ⟨fg, le⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 fg
    exact ⟨d, S.submodule_constructions_eq_of_fg fg ▸ (S.prime_profile_mem_and_norm_sq ok.pf fg).2.1.supported_on_of_depends_on (residue_depends_on_omitted_coordinates hd le)⟩
  · obtain ⟨d, nonproportional_of_distinct_unit_residues, hl⟩ := ((eventually_forall_ge_atTop.2 cof).and (eventually_gt_atTop l)).exists
    exact ⟨d, S.supported_on_omit_coordinate ok hl nonproportional_of_distinct_unit_residues mem⟩

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
