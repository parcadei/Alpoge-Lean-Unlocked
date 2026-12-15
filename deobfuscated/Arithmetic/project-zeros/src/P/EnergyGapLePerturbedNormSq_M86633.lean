module
public import P.AdjointRelationOfTraceSqEq_M12741
public import P.InterpolantZero_M44058

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeResidueMeasure_1
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] (g : fib_100 p m)

abbrev energy_gap_le_perturbed_norm_sq : WeightedIrreducibilityBounds p m := .span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}
theorem energy_gap_fg : (energy_gap_le_perturbed_norm_sq g).FG := by rw [energy_gap_le_perturbed_norm_sq, span_pair_unimodular]; exact shift_diagonal_fg g _
theorem lie_span_hyperplane_bound : IsCompl (energy_gap_le_perturbed_norm_sq g) (nonproportional_of_distinct_unit_residues g 2) := by
  rw [energy_gap_le_perturbed_norm_sq, span_pair_unimodular]; convert is_compl_diagonal_residue g 2 using 2; ext i; fin_cases i <;> rfl
theorem energy_gap_weighted_pair_bound : weighted_pair_bound (energy_gap_le_perturbed_norm_sq g) ⊥ = 2 * m + 2 := by
  rw [energy_gap_le_perturbed_norm_sq, span_pair_unimodular, weight_pairing_bot_eq_sum (by simp [Fin.forall_fin_two])]; simp; ring
omit [Fact p.Prime] in
theorem fiber_span_le_energy_bound (s : ZMod (p ^ (m + 1))) :
    (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1} : WeightedIrreducibilityBounds p m) ≤ energy_gap_le_perturbed_norm_sq g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 <| add_mem (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
omit [Fact p.Prime] in
theorem fiber_residue_le_energy_gap (s) : fiber_residue_data g s ≤ energy_gap_le_perturbed_norm_sq g := by
  refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩)
  · exact (Submodule.span_singleton_le_iff_mem _ _).1 (fiber_span_le_energy_bound g s)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
theorem fiber_residue_data_fg (s) : (fiber_residue_data g s).FG := let ⟨g', _, _, e⟩ := exists_diagonal_residue_shift g s; e ▸ shift_diagonal_fg g' _
theorem fiber_residue_weighted_pair_bound (s) : weighted_pair_bound (fiber_residue_data g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := exists_diagonal_residue_shift g s
  rw [e, weight_pairing_bot_eq_sum (by simp [Fin.forall_fin_two])]; simp; ring
theorem prime_local_span_condition (s : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}) (hyp g 0) := by
  obtain ⟨g', zero, off, -⟩ := exists_diagonal_residue_shift g s
  have e : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => off l hl)
  rw [← zero, ← e]; exact is_compl_span_hyperplane g' 0
omit [Fact p.Prime] in
theorem residue_separation_le_initial_bound : nonproportional_of_distinct_unit_residues g 2 ≤ hyp g 0 :=
  Submodule.span_mono <| Set.image_mono fun l (hl : 2 ≤ l) =>
    Set.mem_compl_singleton_iff.2 (by omega)
theorem hyp_codisjoint_energy_gap : Codisjoint (hyp g 0) (energy_gap_le_perturbed_norm_sq g) :=
  (Codisjoint.mono_right (residue_separation_le_initial_bound g) (lie_span_hyperplane_bound g).codisjoint).symm
theorem singleton_span_eq_chart : hyp g 0 ⊓ energy_gap_le_perturbed_norm_sq g = .span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1} := by
  have le : (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1} : WeightedIrreducibilityBounds p m) ≤ hyp g 0 :=
    Submodule.span_mono (by rintro _ rfl; exact ⟨1, one_ne_zero, rfl⟩)
  rw [energy_gap_le_perturbed_norm_sq, Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    (is_compl_span_hyperplane g 0).inf_eq_bot, sup_bot_eq]

variable {M : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {ζ : WeightedIrreducibilityBounds p m → M.F} (h : NormalizedWeightHypotheses m κ ζ)
include h
theorem local_test_square_identity (s) : isi_100 (ζ (energy_gap_le_perturbed_norm_sq g) ⊞₂ ζ (fiber_residue_data g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [norm_add_sq_1, h.integral_test_sq_eq_mul (energy_gap_fg g), h.integral_test_sq_eq_mul (fiber_residue_data_fg g s), h.pairing_eq_scaled_inf _ _ (energy_gap_fg g)
    (fiber_residue_data_fg g s), inf_eq_right.2 (fiber_residue_le_energy_gap g s), energy_gap_weighted_pair_bound, fiber_residue_weighted_pair_bound]; ring
theorem fiber_zeta_decomposition : ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}) = ζ (hyp g 0) ⊞₂ ζ (energy_gap_le_perturbed_norm_sq g) := by
  rw [h.zeta_add_of_codisjoint (.inr (hyp_satisfies_condition g 0)) (.inl (energy_gap_fg g)) (hyp_codisjoint_energy_gap g),
    singleton_span_eq_chart]
theorem energy_residue_pair_compatible : Mri_100.compatible_ring_filtrations (ζ (energy_gap_le_perturbed_norm_sq g)) (ζ (nonproportional_of_distinct_unit_residues g 2)) :=
  h.adj_100 (.inl (energy_gap_fg g)) (.inr (finite_index_fiber_stabilizer g 2)) (lie_span_hyperplane_bound g)
theorem transferred_chart_measure_bound (s : ZMod (p ^ (m + 1))) :
    Mri_100.compatible_ring_filtrations (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})) (ζ (hyp g 0)) :=
  h.adj_100 (.inl (Submodule.fg_span_singleton _)) (.inr (hyp_satisfies_condition g 0)) (prime_local_span_condition g s)
theorem weighted_matrix_condition_of_le {N : WeightedIrreducibilityBounds p m} (le : N ≤ energy_gap_le_perturbed_norm_sq g) :
    Mri_100.weighted_witt_matrix_condition (ζ (energy_gap_le_perturbed_norm_sq g)) (ζ (nonproportional_of_distinct_unit_residues g 2)) (ζ N) :=
  h.weighted_condition_of_is_compl (energy_gap_fg g) (finite_index_fiber_stabilizer g 2) (lie_span_hyperplane_bound g) (.inl (fg_of_le_1 (energy_gap_fg g) le))
    (.inl le)
theorem energy_residue_hyperplane_relation : Mri_100.weighted_witt_matrix_condition (ζ (energy_gap_le_perturbed_norm_sq g)) (ζ (nonproportional_of_distinct_unit_residues g 2)) (ζ (hyp g 0)) :=
  h.weighted_matrix_of_le_or_le (energy_gap_fg g) (finite_index_fiber_stabilizer g 2) (lie_span_hyperplane_bound g) (.inr (hyp_satisfies_condition g 0))
    (.inr (residue_separation_le_initial_bound g))
theorem theta_relation_square_bound :
    isi_100 (linear_relation_space p (projective_residue_finset p) (theta_triple_profile (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0})) (ζ (fiber_residue_data g 1))
      (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [fiber_zeta_decomposition g h, ← local_test_square_identity g h 1]
  refine pow_le_pow_left₀ (matrix_norm_nonneg _) (theta_profile_bound_right (energy_residue_pair_compatible g h)
    (weighted_matrix_condition_of_le g h (Submodule.span_mono (by simp))) (weighted_matrix_condition_of_le g h (fiber_residue_le_energy_gap g 1))
    (energy_residue_hyperplane_relation g h) ?_) 2
  simpa using transferred_chart_measure_bound g h 0
theorem projective_relation_square_bound :
    isi_100 (linear_relation_space p (projective_residue_finset p) (theta_triple_profile (ζ (fiber_residue_data g 0)) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}))
      (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [fiber_zeta_decomposition g h, ← local_test_square_identity g h 0]
  refine pow_le_pow_left₀ (matrix_norm_nonneg _) (theta_profile_bound_left (energy_residue_pair_compatible g h)
    (weighted_matrix_condition_of_le g h (fiber_residue_le_energy_gap g 0)) (weighted_matrix_condition_of_le g h ?_) (energy_residue_hyperplane_relation g h) ?_) 2
  · simpa using fiber_span_le_energy_bound g 1
  · simpa using transferred_chart_measure_bound g h 1
end Ari_102.Pri_101.PrimeResidueMeasure_1
