module
public import P.PairingOfLeFg_M95491
public import P.LowTermCancel_M95674
public import P.FiniteCoordinateProjectionDependsOn_M61418
import P.ExistsHomogeneousOfBoundedPolynomial_M96762

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeMass_5
open MetricCone PrimeLocalAnalysis PrimeMeasureTheory_1
variable {p m : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {d : ℕ} {N C C' : WeightedIrreducibilityBounds p m}

theorem lower_space_eq_shifted_diagonal (d : ℕ) : low p m d = exists_rational_shift_diagonal (1 : fib_100 p m) fun _ : Fin d => m + 1 := by
  rw [low, Finsupp.supported_eq_span_single, exists_rational_shift_diagonal]
  simp only [gluing_at_succ, ← Submodule.span_range_eq_iSup]
  exact congrArg _ (Set.ext fun a => ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨l, e⟩ => ⟨l, l.2, e⟩⟩)

theorem polynomial_subspace_condition_mono {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' := by
  exact Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem disjoint_low_span (d : ℕ) : Disjoint (low p m d) (.span _ {lie_preservation_equations d}) := by
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  simpa [lie_preservation_equations] using (Finsupp.mem_supported' _ _).1 hx d (lt_irrefl d)

omit [Fact p.Prime] in
private theorem low_succ_eq_span_sup (d : ℕ) : low p m (d + 1) = .span _ {lie_preservation_equations d} ⊔ low p m d := by
  rw [low, low, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
    ← Submodule.span_insert, ← Set.image_insert_eq]
  congr 2
  ext l
  simp [le_iff_lt_or_eq, or_comm]

theorem inf_low_succ (h : lie_preservation_equations d ∈ C) : C ⊓ low p m (d + 1) = .span _ {lie_preservation_equations d} ⊔ C ⊓ low p m d := by
  rw [low_succ_eq_span_sup, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h),
    inf_comm]

theorem sup_inf_low_eq (h : ∀ l, d ≤ l → lie_preservation_equations l ∈ C) (h' : ∀ l, d ≤ l → lie_preservation_equations l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = C ⊓ low p m d ⊔ C' ⊓ low p m d ⊔ nonproportional_of_distinct_unit_residues 1 d := by
    conv_lhs => rw [subspace_eq_inf_low_sup_complement h, subspace_eq_inf_low_sup_complement h']
    rw [sup_sup_sup_comm, sup_idem]
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (is_compl_low d).symm.inf_eq_bot, sup_bot_eq]

theorem weighted_pair_bound_eq_sub (h : N.FG) (C : WeightedIrreducibilityBounds p m) : weighted_pair_bound N C = weighted_pair_bound N ⊥ - weighted_pair_bound (N ⊓ C) ⊥ := by
  have e := relative_bound_add (N'' := ⊥) bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h)
  rw [weighted_pair_bound_inf] at e
  linarith

theorem weight_top_eq_sub (h : ∀ l, d ≤ l → lie_preservation_equations l ∈ C) :
    weighted_pair_bound ⊤ C = weighted_pair_bound (low p m d) ⊥ - weighted_pair_bound (C ⊓ low p m d) ⊥ := by
  have le : nonproportional_of_distinct_unit_residues 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  have top : (⊤ : WeightedIrreducibilityBounds p m) = low p m d ⊔ C :=
    le_antisymm ((is_compl_low d).sup_eq_top.ge.trans (sup_le_sup_left le _)) le_top
  rw [top, weighted_pair_bound_sup_right, weighted_pair_bound_eq_sub (low_fg d), inf_comm (low p m d)]

theorem profile_pairing_smul_sub_1 (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) :
    pri_101 p γ γ + pri_101 p γ (lam • nonnegative_profile p - γ) = lam * prime_profile_value p γ := by
  rw [← prime_profile_pairing_add_right_1 hγ.1 ((inseparable_residue_comparison.smul lam).fg_adjoin_and_is_transcendence_basis hγ.1.1).1 hγ.1, pri_101, prime_profile_value,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ ima_100 p
  · simp [nonnegative_profile, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem lie_equations_uniformization (l : ℕ) : siegel_uniformization_1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  exact ResidueLinearAlgebra.uniformization_of_reindexed_orbit ι 1 l

theorem joint_observable_family (s : Finset ℕ) : joint_observable_condition fun l : s => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) := by
  exact (joint_iff_marginals_and_independence.1 (ResidueLinearAlgebra.uniformization_orbit_matrix ι 1 s)).2

theorem bounded_projection_parameter {l : ℕ} (h : l < d) {y : W.M.F} (hy : bou_100 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) y) :
    bou_100 (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) y := by
  refine hy.mono (FiniteWeights_1.observable_of_depends_on_coordinates (depends_on_of_support_subset_range ι ?_))
  exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 h))

theorem prime_measure_indices_succ (q d : ℕ) : prime_measure_indices q ι (d + 1) = prime_measure_indices q ι d ∪ embedded_prime_indices q ι {d} := by
  rw [prime_measure_indices, prime_measure_indices, embedded_prime_indices, Finset.range_add_one, Finset.image_insert, Finset.image_singleton,
    Finset.insert_eq, Finset.union_comm]

theorem disjoint_prime_embedded_indices (q d : ℕ) : Disjoint (prime_measure_indices q ι d) (embedded_prime_indices q ι {d}) := by
  exact disjoint_embedded_prime_indices (Finset.disjoint_singleton_right.2 (by simp))

theorem independent_coordinate_projection (d : ℕ) : Indep (exists_valuation_comparison_family ι (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p m)) (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) := by
  exact indep_of_disjoint_supports (depends_on_reindexed_support ι Finsupp.support_single_subset) (finite_coordinate_projection_depends_on _)
    (disjoint_prime_embedded_indices _ d).symm

theorem prime_power_projection_condition (d : ℕ) : witt_lift_matrix_condition W (exists_valuation_comparison_family ι (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p m)) = witt_lift_matrix_condition W (fin_110 (embedded_prime_indices (p ^ (m + 1)) ι {d})) := by
  rw [show exists_valuation_comparison_family ι (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p m) = exists_geometric_bound_of_generators _ (ι d) from gram_single_eq ι d,
    ← (factorial_exp_bound_spec (effective_bound_of_prime_power_window p m) (ι d)).top, top_eq_projection_matrix, embedded_prime_indices, Finset.image_singleton]

variable [W.IsDense]

theorem coordinate_smul_add_assoc {I : Finset prime_measure_index} {x y : W.M.F} (hx : supported_on_variables I x) (hy : supported_on_variables I y)
    (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • finite_coordinate_element W I) = x ⊞₂ y ⊞₂ c • finite_coordinate_element W I := by
  exact (MetricCone.HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 (low_term_cancel I) c) ((elimination_data_of_supported_on hx).bilinear_rat_smul_left c)
    ((elimination_data_of_supported_on hy).bilinear_rat_smul_left c)).symm

theorem bounded_partial_sums {x : ℕ → W.M.F} (hx : ∀ l, mem_polar_cone_1 (x l) ∧ bou_100 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (x l))
    (d : ℕ) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum (Finset.range d) x) ∧ bou_100 (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) (prime_power_fiber_scaling_finset_sum (Finset.range d) x) := by
  exact ⟨(finset_sum_pairing_identities (Z := fun l => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (joint_observable_family _)
    fun l _ => admissible_polar_pair_zero (hx l).1 (hx l).2).1,
    (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun l hl => bounded_projection_parameter (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : DerivationEmbeddingInvariance D) (hγ : InseparableResidueComparison p γ)
include hγ

theorem bounded_coordinate_projection (h : N ≤ low p m d) : bou_100 (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) (S.irreducibility_scalar γ ι N) := by
  refine (S.prime_profile_mem_and_norm_sq hγ (fg_of_le_1 (low_fg d) h)).2.1.mono (FiniteWeights_1.observable_of_depends_on_coordinates
    fun _ _ agree => funext fun a => depends_on_of_support_subset_range ι (fun l hl => ?_) agree)
  exact Finset.mem_range.2 ((Finsupp.mem_supported _ _).1 (h a.2) hl)

theorem scalar_supported_of_le_low (h : N ≤ low p m d) : supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) (S.irreducibility_scalar γ ι N) := by
  exact (bounded_coordinate_projection S hγ h).supported_on_of_depends_on (finite_coordinate_projection_depends_on _)

private theorem cone_coeff_eq_eval_weighted_component {n : ℕ} {E : characteristic_locus → ZMod (p ^ n)} (lam : ℝ≥0) :
    Cone (S.exists_finite_bihomogeneous_relations n E) (S.co γ lam n E) := by
  rw [DerivationEmbeddingInvariance.co, ← S.diagonal_eq_partition]
  exact (Cone.gen (.inl ⟨_, n, (inseparable_residue_comparison.smul lam).fg_adjoin_and_is_transcendence_basis hγ.1.1, le_rfl, rfl⟩)).box
    (.smul lam (.gen (.inr (.inl rfl))))

omit hγ in
private theorem admissible_polar_pair_of_cone {n : ℕ} {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) {x y : W.M.F}
    (hx : Cone (S.exists_finite_bihomogeneous_relations n E) x) (hy : Cone (S.exists_finite_bihomogeneous_relations n E) y) : AdmissiblePolarPair E x y :=
  have f := (S.cone_additive_and_bounded hE).2
  ⟨(f _ hx).1, (f _ hy).1, (f _ (hx.box hy)).1, (f _ hx).2, (f _ hy).2⟩

theorem cone_of_inseparable_residue_comparison {n : ℕ} {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    mem_polar_cone_1 (S.G γ n n E) ∧ bou_100 E (S.G γ n n E) := by
  exact (S.cone_additive_and_bounded hE).2 _ (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩))

theorem rat_linear_map_mem_lie_subalgebra {n : ℕ} {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (lam : ℝ≥0) :
    mem_polar_cone_1 (S.co γ lam n E) ∧ bou_100 E (S.co γ lam n E) := by
  exact (S.cone_additive_and_bounded hE).2 _ (cone_coeff_eq_eval_weighted_component S hγ lam)

theorem admissible_polar_pair (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    AdmissiblePolarPair E (S.G γ n n E) (S.co γ lam n E) := by
  exact admissible_polar_pair_of_cone S hE (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩)) (cone_coeff_eq_eval_weighted_component S hγ lam)

theorem scalar_low_eq_sum (d : ℕ) : S.irreducibility_scalar γ ι (low p m d) =
    prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  have flat : finite_family_measure_condition (Finset.univ.map (Fin.valEmbedding (n := d)))
      fun l => S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
    polar_family_of_bounded_parameters (joint_observable_family _) fun l _ => cone_of_inseparable_residue_comparison S hγ (lie_equations_uniformization l)
  rw [lower_space_eq_shifted_diagonal, S.eval_rational_shift hγ fun _ => le_rfl, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    flat.map]
  rfl

theorem irreducible_decomposition (h : N ≤ low p m d) :
    S.irreducibility_scalar γ ι (.span _ {lie_preservation_equations d} ⊔ N) = S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊞₂ S.irreducibility_scalar γ ι N := by
  have mod := S.scalar_join_meet_identity (ι := ι) hγ (Submodule.fg_span_singleton (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p m))
    (fg_of_le_1 (low_fg d) h)
  rw [((disjoint_low_span d).symm.mono_right h).eq_bot, S.irreducibility_scalar_bot hγ, box_zero_eq_top, ← gluing_at_succ,
    S.gluing_component_eq_comparison hγ (a := (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p m)) (local_fraction_spec 1 d) le_rfl, gluing_at_succ] at mod
  exact mod.symm

theorem evaluation_matrix_condition_of_weight_le (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.irreducibility_scalar γ ι (low p m d) ⊞₂
        prime_power_fiber_scaling_finset_sum (Finset.range d) (fun l => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) =
      lam • witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) := by
  rw [scalar_low_eq_sum S hγ, (finset_sum_pairing_identities (joint_observable_family _) fun l _ => admissible_polar_pair S hγ le (lie_equations_uniformization l)).2.2,
    gram_form_valuation_condition ι (exists_bounded_weight_map d), smul_finset_sum_character]
  exact PrimeMeasureTheory_1.finset_sum_character_congr_1 fun l _ => S.add_complement_eq_smul hγ le (lie_equations_uniformization l)

theorem coefficient_sum_identity (h : N ≤ low p m d) : pri_101 p γ (lam • nonnegative_profile p - γ) * weighted_pair_bound N ⊥ ≤
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) := by
  have co : InseparableResidueComparison p (lam • nonnegative_profile p - γ) := (inseparable_residue_comparison.smul lam).fg_adjoin_and_is_transcendence_basis hγ.1.1
  have h_loc_17109 := fun l (_ : l ∈ Finset.range d) => admissible_polar_pair_of_cone S (lie_equations_uniformization (ι := ι) (m := m) l)
    (.gen (.inl ⟨_, _, co, le_rfl, rfl⟩)) (.smul lam (.gen (.inr (.inl rfl))))
  simp only [DerivationEmbeddingInvariance.co, ← S.diagonal_eq_partition]
  rw [← (finset_sum_pairing_identities (joint_observable_family _) h_loc_17109).2.2, ← scalar_low_eq_sum S co]
  refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
  rw [S.irreducibility_pairing_low hγ co h]
  linarith [S.bilinear_form_nonneg_of_admissible (ι := ι) hγ (fg_of_le_1 (low_fg d) h)
    ⟨_, (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun l hl => bounded_projection_parameter (Finset.mem_range.1 hl) (h_loc_17109 l hl).fix'⟩]

end Ari_102.Pri_101.PrimeMass_5
