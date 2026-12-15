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

def compare_local_measure_profiles (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) :=
  ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem bijective_prime_power_digit_split {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (dist_le_of_rare_residue_error p j x, compare_local_measure_profiles p n j x) := by
  have lt : ∀ x : ZMod (p ^ n), x.val / p ^ j < p ^ (n - j) := fun x =>
    Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' h]; exact x.val_lt)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ZMod.val_injective _ ?_, ?_⟩
  · have e₁ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.fst e)
    have e₂ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.snd e)
    rw [Nat.mod_eq_of_lt (lt x), Nat.mod_eq_of_lt (lt y)] at e₂
    rw [← Nat.div_add_mod x.val (p ^ j), ← Nat.div_add_mod y.val (p ^ j), e₁, e₂]
  · simp [← pow_add, Nat.add_sub_of_le h]
variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : WeightedIrreducibilityBounds p m}

abbrev signed_matrix_term (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : prime_measure_index := sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (ι l)

def omit_coordinate (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset prime_measure_index :=
  (prime_measure_indices (p ^ (m + 1)) ι d).erase (signed_matrix_term p m ι l)

omit [Fact p.Prime] in
theorem disjoint_signed_term_omit : Disjoint {signed_matrix_term p m ι l} (omit_coordinate p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
omit [Fact p.Prime] in
theorem signed_term_mem_omit_coordinate {k : ℕ} (hk : k < d) (ne : k ≠ l) : signed_matrix_term p m ι k ∈ omit_coordinate p m ι l d :=
  Finset.mem_erase.2
    ⟨fun e => ne (ι.injective (ResidueLinearAlgebra.factorial_exp_bound_inj.1 e)), ResidueLinearAlgebra.mem_index_set_iff.2 ⟨k, hk, rfl⟩⟩
omit [Fact p.Prime] in
theorem insert_signed_term_eq_prime_indices (hl : l < d) : omit_coordinate p m ι l d ∪ {signed_matrix_term p m ι l} = prime_measure_indices (p ^ (m + 1)) ι d := by
  rw [omit_coordinate, Finset.union_comm, ← Finset.insert_eq,
    Finset.insert_erase (ResidueLinearAlgebra.mem_index_set_iff.2 ⟨l, hl, rfl⟩)]
omit [Fact p.Prime] in
theorem depends_on_of_index_mem {I : Finset prime_measure_index} (h : signed_matrix_term p m ι l ∈ I) :
    DependsOn (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (I : Set prime_measure_index) := by
  simp only [exists_valuation_comparison_family, lie_preservation_equations, gram_single_eq]
  exact ResidueLinearAlgebra.depends_on_local_coordinates h
omit [Fact p.Prime] in
private theorem unit_hyperplane_support : hyp (1 : fib_100 p m) l = Finsupp.supported _ _ {l}ᶜ :=
  (Finsupp.supported_eq_span_single _ _).symm
omit [Fact p.Prime] in
theorem eq_zero_of_mem_hyp {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h : a ∈ hyp 1 l) : a l = 0 :=
  (Finsupp.mem_supported' _ _).1 (unit_hyperplane_support ▸ h) l (by simp)
omit [Fact p.Prime] in
theorem residue_depends_on_omitted_coordinates (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (prime_power_residue_function ι N) (omit_coordinate p m ι l d : Set prime_measure_index) :=
  fun ω ω' e => funext fun a => PrimeMeasureTheory_1.depends_on_reindexed_support ι subset_rfl fun n hn => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    exact e _ (signed_term_mem_omit_coordinate ((Finsupp.mem_supported _ _).1 (h a.2) hk)
      fun e' => Finsupp.mem_support_iff.1 hk (e' ▸ eq_zero_of_mem_hyp (h' a.2)))
theorem lie_equations_valuation_comparison : (FilteredNilpotentGenerators.extract_weighted_indices {signed_matrix_term p m ι l}).Is (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  simp only [exists_valuation_comparison_family, lie_preservation_equations, gram_single_eq]
  exact factorial_exp_bound_spec (PrimeLinearIndependence_1.two_le_prime_pow_succ (p := p) (j := m)) _
theorem weighted_integer_admissible : matrix_absolute_value_condition_1 (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) :=
  local_fraction_spec 1 l
theorem lie_equations_uniformization : siegel_uniformization_1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
  uniformization_of_residue_condition weighted_integer_admissible
variable {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} [W.IsDense] (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  (ok : AffineRelationSystem p γ lam)
namespace DerivationEmbeddingInvariance
include ok

theorem exists_bounded_automorphy_factor {n j : ℕ} (hj : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    ∃ y, mem_polar_cone_1 y ∧ bou_100 E y ∧
    S.G γ n j E ⊞₂ y = lam • witt_lift_matrix_condition W E ∧
    ∀ j' ≤ j, lam * matrix_family_bilinear_form (S.G γ n j' E) (witt_lift_matrix_condition W E) ≤
      matrix_family_bilinear_form (S.G γ n j' E) (S.G γ n j E) + matrix_family_bilinear_form (S.G γ n j' E) y := by
  have hγ := ok.pf
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1
    (show siegel_uniformization_1 (exi_114 (dist_le_of_rare_residue_error p j ∘ E) fun ω => compare_local_measure_profiles p n j (E ω)) from
      hE.comp (uniform_fibers_of_equiv (Equiv.ofBijective _ (bijective_prime_power_digit_split hj))))
  have up : ∀ i ≤ j, S.G γ n i E = S.G γ j i (dist_le_of_rare_residue_error p j ∘ E) := fun i hi =>
    (congrFun (S.filtration_up_trans hi hj) E).symm
  have fU := (box_cone_and_is_closed_of_bounded_parameters (fun ω => compare_local_measure_profiles p n j (E ω))).1.smul lam _ (bounded_parameter_set_of_loc (W := W) h₂.1)
  have fN := (mem_polar_cone_of_local (W := W) h₂.1).smul lam
  have cN := (S.equivariant_filtration_co hγ lam j).preserved_under_nonneg_shift _ h₁
  have block_matrix_complexity_bound := (S.equivariant_filtration_co hγ lam j).eqv.exists_base_coordinates_of_galois_stable_line h₁
  refine ⟨_ ⊞₂ S.co γ lam j (dist_le_of_rare_residue_error p j ∘ E), (indep_sum_polar_properties ind.symm fN fU block_matrix_complexity_bound).2 cN,
    (box_cone_and_is_closed_of_bounded_parameters E).1.box _ (bou_100.mono fU fun _ _ e => congrArg (compare_local_measure_profiles p n j) e) _
      (block_matrix_complexity_bound.mono fun _ _ e => congrArg (dist_le_of_rare_residue_error p j) e), ?_,
    fun j' hj' => ?_⟩
  · rw [up j le_rfl, binary_sum_comm,
      ← (indep_dist_and_assoc ind.symm fN fU block_matrix_complexity_bound ((S.equivariant_filtration_of_le hγ le_rfl).eqv.exists_base_coordinates_of_galois_stable_line h₁)).2,
      binary_sum_comm (S.co _ _ _ _), S.add_complement_eq_smul hγ ok.le h₁, binary_sum_comm, ← smul_metric_cone_box, ← (independent_sum_and_orthogonality ind).1]
    exact congrArg _ (valuation_matrix_eq_of_same_fibers (fun _ _ e => by simp only [exi_114, Function.comp, e])
      fun _ _ e => (bijective_prime_power_digit_split hj).1 e)
  · have d := bilinear_form_eq_zero_of_indep ind ((S.equivariant_filtration_of_le hγ hj').preserved_under_nonneg_shift _ h₁) ((S.equivariant_filtration_of_le hγ hj').eqv.exists_base_coordinates_of_galois_stable_line h₁) fU
    have c := S.profile_coefficient_eq_scaled_difference hγ ok.le hj' h₁
    rw [← up j' hj'] at d c
    have b := pairing_box_add_of_opposite (S.G γ n j' E) (lam • witt_lift_matrix_condition W fun ω => compare_local_measure_profiles p n j (E ω))
      (S.co γ lam j (dist_le_of_rare_residue_error p j ∘ E))
    rw [matrix_family_pairing_comm, S.pairing_eq_index_mul hγ (hj'.trans hj) hE, S.gram γ γ n j' j E hγ hγ (hj'.trans hj) hj hE,
      min_eq_left hj']
    linarith
theorem exists_compatible_filtration_pair (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    Mri_100.compatible_ring_filtrations (S.G γ (m + 1) j (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) o ∧ mem_polar_cone_1 o ∧ supported_on_variables {signed_matrix_term p m ι l} o ∧
      ∀ j' ≤ j, Mri_100.weighted_witt_matrix_condition (S.G γ (m + 1) j (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) o
        (S.G γ (m + 1) j' (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) := by
  have hB := lie_equations_valuation_comparison (p := p) (m := m) (ι := ι) (l := l)
  have hE : siegel_uniformization_1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := lie_equations_uniformization
  obtain ⟨y, computable_growth_bound, specialized_y_eq_d, sum, norm_sq_mul_pow_le_sum_of_squares⟩ := S.exists_bounded_automorphy_factor ok hj hE
  have on : ∀ {x : W.M.F}, bou_100 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) x → (FilteredNilpotentGenerators.extract_weighted_indices {signed_matrix_term p m ι l}).power_series_evaluation_condition x :=
    fun h => h.on hB.ge
  obtain ⟨adj_100, preserved_under_nonneg_shift, finset_condition_4, the_104⟩ := polar_cone_membership_pair ⟨computable_growth_bound, on specialized_y_eq_d⟩ (on ((S.equivariant_filtration_of_le ok.pf hj).eqv.exists_base_coordinates_of_galois_stable_line hE))
    (by rw [hB.top]; exact sum)
  exact ⟨_, adj_100, preserved_under_nonneg_shift, PrimeMeasureTheory_1.evaluation_iff_supported_on_variables.1 finset_condition_4, fun j' hj' =>
    the_104 _ (on ((S.equivariant_filtration_of_le ok.pf (hj'.trans hj)).eqv.exists_base_coordinates_of_galois_stable_line hE)) (by rw [hB.top]; exact norm_sq_mul_pow_le_sum_of_squares j' hj')⟩
theorem sum_eq_term_add_erase (hl : l < d) :
    (prime_power_fiber_scaling_finset_sum (Finset.range d) fun k => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m))) =
      S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊞₂
        prime_power_fiber_scaling_finset_sum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  have ind : joint_observable_condition fun k : Finset.range d => exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m) := by
    simpa [exists_valuation_comparison_family, lie_preservation_equations, gram_single_eq] using (joint_iff_marginals_and_independence.1
      (uniformization_row_sum (PrimeLinearIndependence_1.two_le_prime_pow_succ (p := p) (j := m))
        ((Function.Embedding.subtype (· ∈ Finset.range d)).trans ι))).2
  exact (PrimeMeasureTheory_1.polar_family_of_bounded_parameters (Z := fun k => exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m)) ind fun k _ =>
    ⟨(S.equivariant_filtration_co ok.pf lam _).preserved_under_nonneg_shift _ lie_equations_uniformization, (S.equivariant_filtration_co ok.pf lam _).eqv.exists_base_coordinates_of_galois_stable_line lie_equations_uniformization⟩).erase
      (Finset.mem_range.2 hl)
theorem supported_on_omit_coordinate (hl : l < d) (nonproportional_of_distinct_unit_residues : ∀ k, d ≤ k → lie_preservation_equations k ∈ N) (mem : lie_preservation_equations l ∈ N) :
    supported_on_variables (omit_coordinate p m ι l d) (S.blo_106 γ lam ι N) := by
  have hd : signed_matrix_term p m ι l ∈ prime_measure_indices (p ^ (m + 1)) ι d := ResidueLinearAlgebra.mem_index_set_iff.2 ⟨l, hl, rfl⟩
  have hE : siegel_uniformization_1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := lie_equations_uniformization
  have deriv_adjoint_exponential := depends_on_of_index_mem hd
  have co := S.equivariant_filtration_co ok.pf lam (m + 1)
  have eval_eq_zero_of_aeval_eq_zero_of_indep := S.add_complement_eq_smul ok.pf ok.le hE
  have hA : homogeneous_gluing_base_change (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1) = Finsupp.supported _ _ {l} := by
    rw [homogeneous_gluing_base_change, Nat.sub_self, pow_zero, one_smul, Finsupp.supported_eq_span_single, Set.image_singleton]
  have hle : homogeneous_gluing_base_change (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1) ≤ N ⊓ low p m d :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_inf.2
      ⟨N.smul_mem _ mem, (low p m d).smul_mem _ (Finsupp.single_mem_supported _ _ hl)⟩)
  have sup : homogeneous_gluing_base_change (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1) ⊔ hyp 1 l ⊓ (N ⊓ low p m d) = N ⊓ low p m d := by
    rw [← sup_inf_assoc_of_le _ hle, hA, unit_hyperplane_support, ← Finsupp.supported_union, Set.union_compl_self,
      Finsupp.supported_univ, top_inf_eq]
  have inf : homogeneous_gluing_base_change (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1) ⊓ (hyp 1 l ⊓ (N ⊓ low p m d)) = ⊥ := by
    rw [hA, unit_hyperplane_support, ← inf_assoc, ← Finsupp.supported_inter, Set.inter_compl_self,
      Finsupp.supported_empty, bot_inf_eq]
  have le' : hyp 1 l ⊓ (N ⊓ low p m d) ≤ low p m d := inf_le_right.trans inf_le_right
  have fg := fg_of_le_1 (low_fg d) le'
  have trace_mul_nilpotent_eq_zero := (S.prime_profile_mem_and_norm_sq (ι := ι) ok.pf fg).2.1.mono
    (PrimeMeasureTheory_1.trace_bound_observable_of_projection (residue_depends_on_omitted_coordinates le' inf_le_left))
  have spec_sup_to_inverse : bou_100 (fin_110 (omit_coordinate p m ι l d)) (prime_power_fiber_scaling_finset_sum ((Finset.range d).erase l) _) :=
    (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun k hk => (co.eqv.exists_base_coordinates_of_galois_stable_line lie_equations_uniformization).mono (PrimeMeasureTheory_1.trace_bound_observable_of_projection
      (depends_on_of_index_mem (signed_term_mem_omit_coordinate (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk))))
  have evaluate_relation_family := (S.equivariant_filtration_of_le ok.pf le_rfl).eqv.exists_base_coordinates_of_galois_stable_line hE
  have coordinate_mem_lie_word := co.eqv.exists_base_coordinates_of_galois_stable_line hE
  have adj_100 := compatible_pair_smul_1 ((binary_sum_comm _ _).trans (finite_coordinate_compatible_pair (W := W) (prime_measure_indices (p ^ (m + 1)) ι d))) lam
  have par := fun {x : W.M.F} (h : supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) x) =>
    (FiniteWeights_1.elimination_data_of_generators h).symm.bilinear_rat_smul_left lam
  have lc := trace_mul_nilpotent_eq_zero.supported_on_of_depends_on (PrimeMeasureTheory_1.finite_coordinate_projection_depends_on _)
  have h_le_5680 := spec_sup_to_inverse.supported_on_of_depends_on (PrimeMeasureTheory_1.finite_coordinate_projection_depends_on _)
  have pc := par (lc.mono (Finset.erase_subset _ _))
  have pB := par (h_le_5680.mono (Finset.erase_subset _ _))
  have hF : witt_lift_matrix_condition W (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) = witt_lift_matrix_condition W (fin_110 {signed_matrix_term p m ι l}) := lie_equations_valuation_comparison.top.symm
  rw [S.decompose_at_filtration_cut ok nonproportional_of_distinct_unit_residues, ← sup, ← box_zero_eq_top (S.irreducibility_scalar γ ι (_ ⊔ _)), ← S.irreducibility_scalar_bot (ι := ι) (m := m) ok.pf,
    ← inf,
    ← S.scalar_join_meet_identity (ι := ι) (N := homogeneous_gluing_base_change (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1)) ok.pf (Submodule.fg_span_singleton _) fg,
    S.gluing_component_eq_comparison ok.pf weighted_integer_admissible le_rfl, prime_model_element, S.sum_eq_term_add_erase ok hl,
    ← HomogeneousEliminationData.indep_pair_reassoc adj_100 ((par (evaluate_relation_family.supported_on_of_depends_on deriv_adjoint_exponential)).box adj_100 pc)
      ((par (coordinate_mem_lie_word.supported_on_of_depends_on deriv_adjoint_exponential)).box adj_100 pB),
    (polar_cone_of_indep (indep_of_disjoint_supports (depends_on_of_index_mem (Finset.mem_singleton_self _))
      (PrimeMeasureTheory_1.finite_coordinate_projection_depends_on _) disjoint_signed_term_omit) ((S.equivariant_filtration_of_le ok.pf le_rfl).preserved_under_nonneg_shift _ hE)
      (co.preserved_under_nonneg_shift _ hE) (by rw [eval_eq_zero_of_aeval_eq_zero_of_indep]; exact (mem_polar_cone_of_local hE.1).smul lam)
      evaluate_relation_family coordinate_mem_lie_word trace_mul_nilpotent_eq_zero spec_sup_to_inverse).2.2, eval_eq_zero_of_aeval_eq_zero_of_indep, binary_sum_comm (lam • _),
    HomogeneousEliminationData.indep_pair_reassoc adj_100 (pc.box adj_100 pB) ((par ((bounded_parameter_set_of_loc (W := W) hE.1).supported_on_of_depends_on deriv_adjoint_exponential)).smul lam),
    hF, ← smul_metric_cone_box, ← insert_signed_term_eq_prime_indices hl, ← finite_coordinate_union_eq disjoint_signed_term_omit.symm]
  exact (supported_box_cone_and_closed _).1.box _ ((supported_box_cone_and_closed _).1.box _ lc _ h_le_5680) _
    ((supported_box_cone_and_closed _).1.smul _ _ (FiniteWeights_1.supported_on_finite_coordinates _))
theorem exists_support_omit_coordinate (h : fiber_irreducibility_condition 1 l N) : ∃ d, supported_on_variables (omit_coordinate p m ι l d) (S.blo_106 γ lam ι N) := by
  rcases h with ⟨fg, hy⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 fg
    refine ⟨d, ?_⟩
    rw [S.submodule_constructions_eq_of_fg fg]
    exact (S.prime_profile_mem_and_norm_sq ok.pf fg).2.1.supported_on_of_depends_on (residue_depends_on_omitted_coordinates hd hy)
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    exact ⟨max d (l + 1), S.supported_on_omit_coordinate ok (lt_max_of_lt_right l.lt_succ_self)
      (fun k hk => hd k (le_of_max_le_left hk)) mem⟩
end DerivationEmbeddingInvariance
end Ari_102.Pri_101
