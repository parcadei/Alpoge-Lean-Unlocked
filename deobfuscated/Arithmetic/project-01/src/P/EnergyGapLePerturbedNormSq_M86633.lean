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

theorem energy_gap_fg : (energy_gap_le_perturbed_norm_sq g).FG := by
  rw [energy_gap_le_perturbed_norm_sq, span_pair_unimodular]
  exact shift_diagonal_fg g _
theorem lie_span_hyperplane_bound : IsCompl (energy_gap_le_perturbed_norm_sq g) (nonproportional_of_distinct_unit_residues g 2) := by
  convert is_compl_diagonal_residue g 2 using 1
  rw [energy_gap_le_perturbed_norm_sq, span_pair_unimodular]
  exact congrArg (exists_rational_shift_diagonal g) (funext fun l => by fin_cases l <;> rfl)
theorem energy_gap_weighted_pair_bound : weighted_pair_bound (energy_gap_le_perturbed_norm_sq g) ⊥ = 2 * m + 2 := by
  rw [energy_gap_le_perturbed_norm_sq, span_pair_unimodular, weight_pairing_bot_eq_sum (Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
omit [Fact p.Prime] in
theorem fiber_span_le_energy_bound (s : ZMod (p ^ (m + 1))) : (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1} : WeightedIrreducibilityBounds p m) ≤ energy_gap_le_perturbed_norm_sq g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
omit [Fact p.Prime] in
theorem fiber_residue_le_energy_gap (s) : fiber_residue_data g s ≤ energy_gap_le_perturbed_norm_sq g :=
  Submodule.span_le.2 (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
    (Submodule.mem_span_pair.2 ⟨0, p, by rw [zero_smul, zero_add]⟩))
theorem fiber_residue_data_fg (s) : (fiber_residue_data g s).FG := fg_of_le_1 (energy_gap_fg g) (fiber_residue_le_energy_gap g s)
theorem fiber_residue_weighted_pair_bound (s) : weighted_pair_bound (fiber_residue_data g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := exists_diagonal_residue_shift g s
  rw [e, weight_pairing_bot_eq_sum (Fin.forall_fin_two.2 ⟨le_rfl, Nat.le_succ m⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
theorem prime_local_span_condition (s : ZMod (p ^ (m + 1))) : IsCompl (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}) (hyp g 0) := by
  obtain ⟨g', e₀, e, -⟩ := exists_diagonal_residue_shift g s
  have sta_101 : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => e l hl)
  exact e₀ ▸ sta_101 ▸ is_compl_span_hyperplane g' 0
omit [Fact p.Prime] in
theorem residue_separation_le_initial_bound : nonproportional_of_distinct_unit_residues g 2 ≤ hyp g 0 :=
  Submodule.span_mono (Set.image_mono fun l (hl : 2 ≤ l) => show l ≠ 0 by omega)
theorem hyp_codisjoint_energy_gap : Codisjoint (hyp g 0) (energy_gap_le_perturbed_norm_sq g) :=
  (is_compl_span_hyperplane g 0).symm.codisjoint.mono_right (Submodule.span_mono (by simp))
theorem singleton_span_eq_chart : hyp g 0 ⊓ energy_gap_le_perturbed_norm_sq g = .span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1} := by
  have le : (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1} : WeightedIrreducibilityBounds p m) ≤ hyp g 0 := Submodule.span_mono (by rintro _ rfl; exact ⟨1, by simp, rfl⟩)
  rw [energy_gap_le_perturbed_norm_sq, Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _ le, (is_compl_span_hyperplane g 0).inf_eq_bot,
    sup_bot_eq]

variable {M : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {ζ : WeightedIrreducibilityBounds p m → M.F} (h : NormalizedWeightHypotheses m κ ζ)
include h

theorem local_test_square_identity (s) : isi_100 (ζ (energy_gap_le_perturbed_norm_sq g) ⊞₂ ζ (fiber_residue_data g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [norm_add_sq_1, h.integral_test_sq_eq_mul (energy_gap_fg g), h.integral_test_sq_eq_mul (fiber_residue_data_fg g s), h.pairing_eq_scaled_inf _ _ (energy_gap_fg g) (fiber_residue_data_fg g s),
    inf_eq_right.2 (fiber_residue_le_energy_gap g s), energy_gap_weighted_pair_bound, fiber_residue_weighted_pair_bound]
  ring
theorem fiber_zeta_decomposition : ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1}) = ζ (hyp g 0) ⊞₂ ζ (energy_gap_le_perturbed_norm_sq g) := by
  rw [h.zeta_add_of_codisjoint (.inr (hyp_satisfies_condition g 0)) (.inl (energy_gap_fg g)) (hyp_codisjoint_energy_gap g), singleton_span_eq_chart]
theorem energy_residue_pair_compatible : Mri_100.compatible_ring_filtrations (ζ (energy_gap_le_perturbed_norm_sq g)) (ζ (nonproportional_of_distinct_unit_residues g 2)) :=
  h.adj_100 (.inl (energy_gap_fg g)) (.inr (finite_index_fiber_stabilizer g 2)) (lie_span_hyperplane_bound g)
theorem transferred_chart_measure_bound (s : ZMod (p ^ (m + 1))) : Mri_100.compatible_ring_filtrations (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + s • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})) (ζ (hyp g 0)) :=
  h.adj_100 (.inl (Submodule.fg_span_singleton _)) (.inr (hyp_satisfies_condition g 0)) (prime_local_span_condition g s)
theorem weighted_matrix_condition_of_le {N : WeightedIrreducibilityBounds p m} (le : N ≤ energy_gap_le_perturbed_norm_sq g) : Mri_100.weighted_witt_matrix_condition (ζ (energy_gap_le_perturbed_norm_sq g)) (ζ (nonproportional_of_distinct_unit_residues g 2)) (ζ N) :=
  h.weighted_condition_of_is_compl (energy_gap_fg g) (finite_index_fiber_stabilizer g 2) (lie_span_hyperplane_bound g) (.inl (fg_of_le_1 (energy_gap_fg g) le)) (.inl le)
theorem energy_residue_hyperplane_relation : Mri_100.weighted_witt_matrix_condition (ζ (energy_gap_le_perturbed_norm_sq g)) (ζ (nonproportional_of_distinct_unit_residues g 2)) (ζ (hyp g 0)) :=
  h.weighted_matrix_of_le_or_le (energy_gap_fg g) (finite_index_fiber_stabilizer g 2) (lie_span_hyperplane_bound g) (.inr (hyp_satisfies_condition g 0)) (.inr (residue_separation_le_initial_bound g))

theorem theta_relation_square_bound :
    isi_100 (linear_relation_space p (projective_residue_finset p) (theta_triple_profile (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0})) (ζ (fiber_residue_data g 1)) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have adj_100 := transferred_chart_measure_bound g h 0
  have the_104 := weighted_matrix_condition_of_le g h (fiber_span_le_energy_bound g 0)
  rw [zero_smul, add_zero] at adj_100 the_104
  rw [fiber_zeta_decomposition g h, ← local_test_square_identity g h 1]
  exact pow_le_pow_left₀ (matrix_norm_nonneg _)
    (theta_profile_bound_right (energy_residue_pair_compatible g h) the_104 (weighted_matrix_condition_of_le g h (fiber_residue_le_energy_gap g 1)) (energy_residue_hyperplane_relation g h) adj_100) 2

theorem projective_relation_square_bound :
    isi_100 (linear_relation_space p (projective_residue_finset p) (theta_triple_profile (ζ (fiber_residue_data g 0)) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 + PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})) (ζ (.span _ {PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have adj_100 := transferred_chart_measure_bound g h 1
  have the_104 := weighted_matrix_condition_of_le g h (fiber_span_le_energy_bound g 1)
  rw [one_smul] at adj_100 the_104
  rw [fiber_zeta_decomposition g h, ← local_test_square_identity g h 0]
  exact pow_le_pow_left₀ (matrix_norm_nonneg _)
    (theta_profile_bound_left (energy_residue_pair_compatible g h) (weighted_matrix_condition_of_le g h (fiber_residue_le_energy_gap g 0)) the_104 (energy_residue_hyperplane_relation g h) adj_100) 2

end Ari_102.Pri_101.PrimeResidueMeasure_1
