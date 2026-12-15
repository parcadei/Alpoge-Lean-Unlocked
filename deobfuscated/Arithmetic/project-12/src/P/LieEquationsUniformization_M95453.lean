module
public import P.PairingOfLeFg_M95491
public import P.LowTermCancel_M95674
public import P.FiniteCoordinateProjectionDependsOn_M61418
import P.ExistsHomogeneousOfBoundedPolynomial_M96762

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.Pri_101.PrimeMass_5
open MetricCone PrimeLocalAnalysis PrimeMeasureTheory_1
variable {p m : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {d : ℕ}
  {N C C' : WeightedIrreducibilityBounds p m}

theorem lower_space_eq_shifted_diagonal (d : ℕ) : low p m d = exists_rational_shift_diagonal (1 : fib_100 p m) fun _ : Fin d => m + 1 := by
  ext a
  rw [mem_box_iff_1 fun _ => le_rfl, low, Finsupp.mem_supported']
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and, Set.mem_Iio, not_lt]
  rfl

theorem polynomial_subspace_condition_mono {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' :=
  Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem disjoint_low_span (d : ℕ) : Disjoint (low p m d) (.span _ {lie_preservation_equations d}) :=
  (is_compl_low d).disjoint.mono_right (Submodule.span_mono (by rintro _ rfl; exact ⟨d, Set.self_mem_Ici, rfl⟩))

theorem inf_low_succ (h : lie_preservation_equations d ∈ C) : C ⊓ low p m (d + 1) = .span _ {lie_preservation_equations d} ⊔ C ⊓ low p m d := by
  have e : low p m (d + 1) = .span _ {lie_preservation_equations d} ⊔ low p m d := by
    rw [low, low, show Set.Iio (d + 1) = {d} ∪ Set.Iio d by ext; simp, Finsupp.supported_union,
      Finsupp.supported_eq_span_single _ {d}, Set.image_singleton]
  rw [e, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h), inf_comm]

theorem sup_inf_low_eq (h : ∀ l, d ≤ l → lie_preservation_equations l ∈ C) (h' : ∀ l, d ≤ l → lie_preservation_equations l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = (C ⊓ low p m d ⊔ C' ⊓ low p m d) ⊔ nonproportional_of_distinct_unit_residues 1 d := by
    rw [sup_sup_distrib_right, ← subspace_eq_inf_low_sup_complement h, ← subspace_eq_inf_low_sup_complement h']
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right), (is_compl_low d).symm.inf_eq_bot, sup_bot_eq]

theorem weighted_pair_bound_eq_sub (h : N.FG) (C : WeightedIrreducibilityBounds p m) : weighted_pair_bound N C = weighted_pair_bound N ⊥ - weighted_pair_bound (N ⊓ C) ⊥ := by
  rw [relative_bound_add bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h), weighted_pair_bound_inf, add_sub_cancel_right]

theorem weight_top_eq_sub (h : ∀ l, d ≤ l → lie_preservation_equations l ∈ C) : weighted_pair_bound ⊤ C = weighted_pair_bound (low p m d) ⊥ - weighted_pair_bound (C ⊓ low p m d) ⊥ := by
  have top : low p m d ⊔ C = ⊤ :=
    top_le_iff.1 ((is_compl_low d).sup_eq_top.ge.trans (sup_le_sup_left (le_sup_right.trans (subspace_eq_inf_low_sup_complement h).ge) _))
  rw [← top, weighted_pair_bound_sup_right, weighted_pair_bound_eq_sub (low_fg d), inf_comm]

theorem profile_pairing_smul_sub_1 (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) :
    pri_101 p γ γ + pri_101 p γ (lam • nonnegative_profile p - γ) = lam * prime_profile_value p γ := by
  rw [← prime_profile_pairing_add_right_1 hγ.1 ((inseparable_residue_comparison.smul lam).fg_adjoin_and_is_transcendence_basis hγ.1.1).1 hγ.1, pri_101, prime_profile_value, ← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ ima_100 p
  · simp [nonnegative_profile, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem lie_equations_uniformization (l : ℕ) : siegel_uniformization_1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := uniformization_reindexed_fiber ι 1 l

theorem joint_observable_family (s : Finset ℕ) : joint_observable_condition fun l : s => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) :=
  (joint_iff_marginals_and_independence.1 (ResidueLinearAlgebra.uniformization_orbit_matrix ι (1 : fib_100 p m) s)).2

theorem bounded_projection_parameter {l : ℕ} (h : l < d) {y : W.M.F} (hy : bou_100 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) y) :
    bou_100 (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) y :=
  hy.mono (trace_bound_observable_of_projection (depends_on_of_support_subset_range ι (Finsupp.support_single_subset.trans (by simpa using h))))

theorem prime_measure_indices_succ (q d : ℕ) : prime_measure_indices q ι (d + 1) = prime_measure_indices q ι d ∪ embedded_prime_indices q ι {d} := by
  rw [prime_measure_indices, prime_measure_indices, ← Finset.image_union, Finset.range_add_one, Finset.insert_eq, Finset.union_comm]

theorem disjoint_prime_embedded_indices (q d : ℕ) : Disjoint (prime_measure_indices q ι d) (embedded_prime_indices q ι {d}) := disjoint_embedded_prime_indices (by simp)

theorem independent_coordinate_projection (d : ℕ) : Indep (exists_valuation_comparison_family ι (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p m)) (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) :=
  indep_of_disjoint_supports (depends_on_reindexed_support ι (s := {d}) Finsupp.support_single_subset) (finite_coordinate_projection_depends_on _)
    (disjoint_prime_embedded_indices _ d).symm

theorem prime_power_projection_condition (d : ℕ) : witt_lift_matrix_condition W (exists_valuation_comparison_family ι (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p m)) = witt_lift_matrix_condition W (fin_110 (embedded_prime_indices (p ^ (m + 1)) ι {d})) := by
  rw [finite_projection_matrix_condition, PrimeMeasureTheory_1.finset_sum_character_singleton, exists_valuation_comparison_family, gram_single_eq, ← (factorial_exp_bound_spec (effective_bound_of_prime_power_window p m) _).top, top_eq_projection_matrix]

variable [W.IsDense]

theorem coordinate_smul_add_assoc {I : Finset prime_measure_index} {x y : W.M.F} (hx : supported_on_variables I x) (hy : supported_on_variables I y) (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • finite_coordinate_element W I) = x ⊞₂ y ⊞₂ c • finite_coordinate_element W I :=
  (MetricCone.HomogeneousEliminationData.indep_pair_reassoc (compatible_pair_smul_1 (low_term_cancel I) c) ((elimination_data_of_supported_on hx).bilinear_rat_smul_left c) ((elimination_data_of_supported_on hy).bilinear_rat_smul_left c)).symm

theorem bounded_partial_sums {x : ℕ → W.M.F} (hx : ∀ l, mem_polar_cone_1 (x l) ∧ bou_100 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (x l)) (d : ℕ) :
    mem_polar_cone_1 (prime_power_fiber_scaling_finset_sum (Finset.range d) x) ∧ bou_100 (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) (prime_power_fiber_scaling_finset_sum (Finset.range d) x) :=
  ⟨(finset_sum_pairing_identities (Z := fun l => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (joint_observable_family _) fun l _ => admissible_polar_pair_zero (hx l).1 (hx l).2).1,
    (box_cone_and_is_closed_of_bounded_parameters _).1.prime_power_fiber_scaling_finset_sum fun l hl => bounded_projection_parameter (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : DerivationEmbeddingInvariance D) (hγ : InseparableResidueComparison p γ)
include hγ

theorem bounded_coordinate_projection (h : N ≤ low p m d) : bou_100 (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) (S.irreducibility_scalar γ ι N) :=
  (S.prime_profile_mem_and_norm_sq hγ (fg_of_le_1 (low_fg d) h)).2.1.mono (trace_bound_observable_of_projection (residue_measure_prime_power h))

theorem scalar_supported_of_le_low (h : N ≤ low p m d) : supported_on_variables (prime_measure_indices (p ^ (m + 1)) ι d) (S.irreducibility_scalar γ ι N) :=
  (bounded_coordinate_projection S hγ h).supported_on_of_depends_on (finite_coordinate_projection_depends_on _)

theorem cone_of_inseparable_residue_comparison {n : ℕ} {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) : mem_polar_cone_1 (S.G γ n n E) ∧ bou_100 E (S.G γ n n E) :=
  ⟨(S.equivariant_filtration_of_le hγ le_rfl).preserved_under_nonneg_shift E hE, (S.equivariant_filtration_of_le hγ le_rfl).eqv.exists_base_coordinates_of_galois_stable_line hE⟩

theorem rat_linear_map_mem_lie_subalgebra {n : ℕ} {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (lam : ℝ≥0) :
    mem_polar_cone_1 (S.co γ lam n E) ∧ bou_100 E (S.co γ lam n E) :=
  ⟨(S.equivariant_filtration_co hγ lam n).preserved_under_nonneg_shift E hE, (S.equivariant_filtration_co hγ lam n).eqv.exists_base_coordinates_of_galois_stable_line hE⟩

theorem admissible_polar_pair (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    AdmissiblePolarPair E (S.G γ n n E) (S.co γ lam n E) :=
  ⟨(cone_of_inseparable_residue_comparison S hγ hE).1, (rat_linear_map_mem_lie_subalgebra S hγ hE lam).1, S.add_complement_eq_smul hγ le hE ▸ (mem_polar_cone_of_local hE.1).smul lam, (cone_of_inseparable_residue_comparison S hγ hE).2,
    (rat_linear_map_mem_lie_subalgebra S hγ hE lam).2⟩

theorem scalar_low_eq_sum (d : ℕ) : S.irreducibility_scalar γ ι (low p m d) =
    prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  have flat : finite_family_measure_condition (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
    polar_family_of_bounded_parameters (Z := fun l => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (joint_observable_family _) fun l _ => cone_of_inseparable_residue_comparison S hγ (lie_equations_uniformization l)
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ] at flat ⊢
  rw [flat.map, lower_space_eq_shifted_diagonal, S.eval_rational_shift hγ fun _ => le_rfl]
  rfl

theorem irreducible_decomposition (h : N ≤ low p m d) :
    S.irreducibility_scalar γ ι (.span _ {lie_preservation_equations d} ⊔ N) = S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p m)) ⊞₂ S.irreducibility_scalar γ ι N := by
  rw [← S.gluing_component_eq_comparison hγ (show matrix_absolute_value_condition_1 (lie_preservation_equations d : weighted_polynomial_submodule_of_lattice_pairs p m) from local_fraction_spec 1 d) le_rfl, gluing_at_succ,
    S.scalar_join_meet_identity hγ (Submodule.fg_span_singleton _) (fg_of_le_1 (low_fg d) h),
    ((disjoint_low_span d).symm.mono_right h).eq_bot, S.irreducibility_scalar_bot hγ, box_zero_eq_top]

theorem evaluation_matrix_condition_of_weight_le (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.irreducibility_scalar γ ι (low p m d) ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.range d) (fun l => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) =
      lam • witt_lift_matrix_condition W (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) := by
  rw [scalar_low_eq_sum S hγ, gram_form_valuation_condition ι (exists_bounded_weight_map d : finitary_linear_group.GeneratedFunctionAlgebra (1 : fib_100 p m) d), smul_finset_sum_character,
    (finset_sum_pairing_identities (Z := fun l => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (joint_observable_family _) fun l _ => admissible_polar_pair S hγ le (lie_equations_uniformization l)).2.2]
  exact PrimeMeasureTheory_1.finset_sum_character_congr_1 fun l _ => S.add_complement_eq_smul hγ le (lie_equations_uniformization l)

theorem coefficient_sum_identity (h : N ≤ low p m d) : pri_101 p γ (lam • nonnegative_profile p - γ) * weighted_pair_bound N ⊥ ≤
    matrix_family_bilinear_form (S.irreducibility_scalar γ ι N) (prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => S.co γ lam (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) := by
  have hγ' : InseparableResidueComparison p (lam • nonnegative_profile p - γ) := (inseparable_residue_comparison.smul lam).fg_adjoin_and_is_transcendence_basis hγ.1.1
  have filtration_from_generators : ∀ l, mem_polar_cone_1 (lam • com_108 D (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) ∧
      bou_100 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (lam • com_108 D (m + 1) (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m))) := fun l =>
    ⟨((DerivationEmbeddingInvariance.equivariant_filtration_comap (D := D) _).preserved_under_nonneg_shift _ (lie_equations_uniformization l)).smul lam,
      (box_cone_and_is_closed_of_bounded_parameters _).1.smul lam _ ((DerivationEmbeddingInvariance.equivariant_filtration_comap (D := D) _).eqv.exists_base_coordinates_of_galois_stable_line (lie_equations_uniformization l))⟩
  have coefficient_eq_mul_exp : ∀ E, S.G (lam • nonnegative_profile p - γ) (m + 1) (m + 1) E ⊞₂ lam • com_108 D (m + 1) E = S.co γ lam (m + 1) E :=
    fun E => by rw [S.diagonal_eq_partition]; rfl
  have split := (finset_sum_pairing_identities (s := Finset.range d) (Z := fun l => exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) (joint_observable_family _) fun l _ =>
    ⟨(cone_of_inseparable_residue_comparison S hγ' (lie_equations_uniformization l)).1, (filtration_from_generators l).1, coefficient_eq_mul_exp _ ▸ (rat_linear_map_mem_lie_subalgebra S hγ (lie_equations_uniformization l) lam).1,
      (cone_of_inseparable_residue_comparison S hγ' (lie_equations_uniformization l)).2, (filtration_from_generators l).2⟩).2.2
  simp only [coefficient_eq_mul_exp] at split
  rw [← split, ← scalar_low_eq_sum S hγ', ← S.irreducibility_pairing_low hγ hγ' h]
  exact (le_add_of_nonneg_right
    (S.bilinear_form_nonneg_of_admissible hγ (fg_of_le_1 (low_fg d) h) ⟨_, (bounded_partial_sums filtration_from_generators d).2⟩)).trans (pairing_box_add_of_opposite _ _ _)

end Ari_102.Pri_101.PrimeMass_5
