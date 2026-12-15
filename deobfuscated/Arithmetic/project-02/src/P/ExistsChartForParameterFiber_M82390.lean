module

public import P.PolynomialExpressionBoundMapOfMonomial_M16159
import P.ComputableIte_M72847
import P.WindowIndicatorMeasurableBounded_M60142

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem observable_eq_range_character_sum {n : ℕ} {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : observable_family_value W n (fun α => polynomial_expression_bound_map_of_monomials (g α) E) = observable_family_value W n E ∧
      observable_family_value W n E = prime_power_fiber_scaling_finset_sum (Finset.range n) fun i => witt_lift_matrix_condition W fun ω α => dist_le_of_rare_residue_error p i (E α ω) :=
  ⟨(residue_compatible_fraction_generators E hg).eval_auxiliary_family hE, valuation_matrix_eq_sum_1 hE⟩
theorem observable_family_satisfies_evaluation {n : ℕ} {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) {B : FilteredNilpotentGenerators}
    (hB : B.Is fun ω α => E α ω) : ∃ h_arg_3910, Mri_100.compatible_ring_filtrations (observable_family_value W n E) h_arg_3910 ∧ (mem_polar_cone_1 (observable_family_value W n E) ∧ B.power_series_evaluation_condition (observable_family_value W n E)) ∧
      (mem_polar_cone_1 h_arg_3910 ∧ B.power_series_evaluation_condition h_arg_3910) ∧ (∀ y, B.uniform_polynomial_criterion W y → Mri_100.weighted_witt_matrix_condition (observable_family_value W n E) h_arg_3910 y) ∧
      ∀ i < n, ∀ y, bou_100 (fun ω α => admissible_ray_of_local_bounds p i (E α ω)) y → Mri_100.weighted_witt_matrix_condition (observable_family_value W n E) h_arg_3910 y :=
  observable_family_polar_bounds hE hB
theorem exists_chart_for_parameter_fiber {n : ℕ} {E : σ → characteristic_locus → ZMod (p ^ (n + 1))} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0) (hγ : ∀ α i, measurable_bounded_on_fundamental_interval p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, bou_100 (polynomial_expression_bound_map_of_monomials (g α) E) (x α))
    (h : ∀ α, SquareCornerBounds (invariant_form_matrix W (n + 1) (polynomial_expression_bound_map_of_monomials (g α) E)) (x α) (residue_profile_mem D (n + 1) (γ α) (polynomial_expression_bound_map_of_monomials (g α) E))) (hp : 3 ≤ p) :
    SquareCornerBounds (observable_family_value W (n + 1) E) (prime_power_fiber_scaling_finset_sum Finset.univ x) (prime_power_fiber_scaling_finset_sum Finset.univ fun α =>
      prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun i => D.indicator_transform_at_six (γ α i) (linear_combination_digit i (g α) E)) := by
  have e : ∀ α, (prime_power_fiber_scaling_finset_sum (Finset.range (n + 1)) fun i => D.indicator_transform_at_six (γ α i) (linear_combination_digit i (g α) E)) =
      residue_profile_mem D (n + 1) (γ α) (residue_linear_combination (g α) E) :=
    fun α => finset_sum_character_congr_1 fun i hi => by rw [digit_linear_combination _ _ (Finset.mem_range.1 hi)]
  simpa only [e] using fundamental_interval_parameter_bound hE hg hγ hx h hp
theorem observable_square_corner_bounds {n : ℕ} {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : bou_100 (fun ω β => E (i β) ω) x) (hy : bou_100 (fun ω β => E (i β) ω) y) :
    SquareCornerBounds (observable_family_value W n E) x y ↔ SquareCornerBounds (observable_family_value W n (E ∘ i)) x y := by
  rw [SquareCornerBounds, SquareCornerBounds, weighted_pairing_of_parameter_bound hE i hx hy]
theorem uniformization_coefficient_estimate (h : HomogeneousEliminationData p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : measurable_bounded_on_fundamental_interval p γ) {q y : ReductionCompatible W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (quadratic_forms_eq_sum_embeddings : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (j + 1) L) (q L) (coefficient_bound_of_algebraic_independence D η l j ϱ γ L))
    (ny : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (j + 1) L) (y L) (coefficient_bound_of_algebraic_independence D η l j ϱ 0 L)) {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    isi_100 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂rea_101 p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (exists_integrable_majorant C).choose μ (γ μ) ∂rea_101 p ≤
        isi_100 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      SquareCornerBounds (observable_family_value W (j + 1) ![E₁, E₂]) (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • residue_pair_measure D η l j E₁ E₂ ⊞₂ projective_average_term D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, mem_polar_cone_1 (real_place_factor p C (scaled_pair_sum q y E₁ E₂) s ⊞₂ t • observable_family_value W (j + 1) ![E₁, E₂])) :=
  uniform_coefficient_control hE h hγ hq hy quadratic_forms_eq_sum_embeddings ny C s
theorem Num_100.bounded_multiplier_smul (h : HomogeneousEliminationData p η l) {j : ℕ} {G : ReductionCompatible W j} (hG : Num_100 D η l j G) {c ϱ : ℝ≥0} (h_loc_1054 : c ≤ ϱ)
    {E : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 E) : bounded_multiplier_of_cell_bounds W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h₂, ind⟩ := exists_independent_subset_rank_bound (ZMod (p ^ j)) hE.1
  have hle_121 : siegel_uniformization_1 (exi_114 E E') := uniform_pair_iff.2 ⟨hE, h₂, ind.symm⟩
  obtain ⟨hL, h_loc_5378⟩ := ind.symm.finite_polynomial_system_estimate hE fun a => Equiv.addRight a
  change siegel_uniformization_1 fun ω => E ω + E' ω at hL
  change Indep (fun ω => E ω + E' ω) E' at h_loc_5378
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.equivariant_filtration_assignment_of_approx.eqv g E hE]
  have fix := fun L hL => hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (E := L) hL
  rw [equivariant_transport_eq eqv c hle_121]
  obtain ⟨mem, sq, -, -, close⟩ := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters E).1 (box_cone_and_is_closed_of_bounded_parameters E).2 (ϱ • G E' ⊞₂ c • witt_lift_matrix_condition W fun ω => E ω + E' ω)
  have upper : isi_100 (filtration_level_condition_bounded_filtration_map E (ϱ • G E' ⊞₂ c • witt_lift_matrix_condition W fun ω => E ω + E' ω)) ^ 2 ≤
      isi_100 (c • G E) * isi_100 (filtration_level_condition_bounded_filtration_map E (ϱ • G E' ⊞₂ c • witt_lift_matrix_condition W fun ω => E ω + E' ω)) := by
    refine sq.symm.trans_le ?_
    cases j with
    | succ n =>
      have := hG.pairing_le_smul_norm_mul_norm hle_121 h h_loc_1054 mem
      rwa [binary_sum_comm (c • _)] at this
    | zero =>
      have zero : ∀ L, siegel_uniformization_1 L → G L = 0 := fun L hL => gauge_eq_zero_iff.1 (by simpa using hG.norm_sq_eq_step_sum h hL)
      have zero' : witt_lift_matrix_condition W (fun ω => E ω + E' ω) = 0 := by rw [← residue_profile_one (D := D) hL]; exact sum_character_empty _
      rw [zero E' h₂, zero E hE, zero', MetricCone.smul_zero_1, MetricCone.smul_zero_1, box_zero_eq_top, bilinear_form_zero_left, prime_local_map_zero, zero_mul]
  have lower : isi_100 (c • G E) ^ 2 ≤ matrix_family_bilinear_form (ϱ • G E' ⊞₂ c • witt_lift_matrix_condition W fun ω => E ω + E' ω) (c • G E) := by
    have quadratic_terms_le_exp_bound : EquivariantFiltrationAssignment (ConvexCoordinateChart D η l j) := residue_profile_equivariant fun _ => (measurable_bounded_on_fundamental_interval.const 1).fg_adjoin_and_is_transcendence_basis (window_indicator_measurable_bounded_1 (p := p) η l).1
    have definable_polynomial_system := (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (quadratic_terms_le_exp_bound.eqv.exists_base_coordinates_of_galois_stable_line hL)
    have flat : c • G (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' = c • G E ⊞₂ ϱ • G E' := by
      rw [← add_tsub_cancel_of_le h_loc_1054, ← add_smul_add_smul_same, ← add_smul_add_smul_same, ← smul_metric_cone_box, ← smul_metric_cone_box, hG.flat E E' hle_121]
    rw [← (hG.exists_coordinate_completion h hL).1, smul_metric_cone_box, (indep_dist_and_assoc h_loc_5378.symm ((hG.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ h₂).smul ϱ)
      ((box_cone_and_is_closed_of_bounded_parameters _).1.smul ϱ _ (fix _ h₂)) ((box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (fix _ hL)) definable_polynomial_system).2, binary_sum_comm (ϱ • _), flat, matrix_family_pairing_comm]
    have pos : ∀ u, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (c • G E) u := fun u hu => by
      rw [bilinear_form_smul_left]
      exact mul_nonneg c.2 (bilinear_form_nonneg_of_equivariant hG.equivariant_filtration_assignment_of_approx hG.flat hE hu)
    have e₁ := pairing_box_add_of_opposite (c • G E) (c • G E ⊞₂ ϱ • G E') (c • ConvexCoordinateChart D η l j fun ω => E ω + E' ω)
    have e₂ := pairing_box_add_of_opposite (c • G E) (c • G E) (ϱ • G E')
    rw [pairing_self_eq_norm_sq] at e₂
    linarith [pos _ (definable_polynomial_system.parameter_condition_of_local hL.1), pos _ (((box_cone_and_is_closed_of_bounded_parameters _).1.smul ϱ _ (fix _ h₂)).parameter_condition_of_local h₂.1)]
  have := close _ ((box_cone_and_is_closed_of_bounded_parameters E).1.smul c _ (fix E hE))
  rw [filtration_level_condition_bounded_filtration_map] at upper ⊢
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (isi_100 (c • G E) - isi_100 (proj {y | bou_100 E y} (ϱ • G E' ⊞₂ c • witt_lift_matrix_condition W fun ω => E ω + E' ω)))]
theorem Num_100.bounded_scaled_filtration_map (h : HomogeneousEliminationData p η l) {j : ℕ} {G : ReductionCompatible W j} (hG : Num_100 D η l j G) {c ϱ : ℝ≥0} (h_loc_1054 : c ≤ ϱ)
    {E : characteristic_locus → ZMod (p ^ (j + 1))} {E' : characteristic_locus → ZMod (p ^ j)} (hE : siegel_uniformization_1 (exi_114 E E')) :
    filtration_level_condition_bounded_filtration_map E (c • witt_lift_matrix_condition W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • reduction_compatible_succ G E := by
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  have split : siegel_uniformization_1 (exi_114 (admissible_ray_of_local_bounds p 0 ∘ E) (reduce_prime_power p j ∘ E)) :=
    h₁.comp (uniform_fibers_of_equiv (Equiv.ofBijective _ (bijective_residue_digit_split j)))
  obtain ⟨u₀, u₁, ind⟩ := uniform_pair_iff.1 split
  have back : observable_relation E (exi_114 (admissible_ray_of_local_bounds p 0 ∘ E) (reduce_prime_power p j ∘ E)) := fun _ _ e => (bijective_residue_digit_split j).1 e
  have bounded_polynomial_family_univ : observable_relation (exi_114 (admissible_ray_of_local_bounds p 0 ∘ E) (reduce_prime_power p j ∘ E)) E := fun _ _ e => by simp [e]
  have h_loc_8936 : Indep (admissible_ray_of_local_bounds p 0 ∘ E) (exi_114 E' (reduce_prime_power p j ∘ E)) :=
    ((h₁₂.symm.mono (fun _ _ e => e) bounded_polynomial_family_univ).indep_pair_reassoc ind).2
  have h_loc_11677 : Indep (reduce_prime_power p j ∘ E) E' := h₁₂.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hL := (h_loc_11677.finite_polynomial_system_estimate u₁ fun a => Equiv.addRight a).1
  change siegel_uniformization_1 fun ω => (reduce_prime_power p j ∘ E) ω + E' ω at hL
  have low : observable_relation (fun ω => (reduce_prime_power p j ∘ E) ω + E' ω) (exi_114 E' (reduce_prime_power p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have upper_half_plane_twist : witt_lift_matrix_condition W (fun ω => E ω + up p j (E' ω)) = witt_lift_matrix_condition W (admissible_ray_of_local_bounds p 0 ∘ E) ⊞₂ witt_lift_matrix_condition W fun ω => (reduce_prime_power p j ∘ E) ω + E' ω := by
    rw [← (independent_sum_and_orthogonality (h_loc_8936.mono (fun _ _ e => e) low)).1]
    refine valuation_matrix_eq_of_same_fibers (fun ω ω' e => (bijective_residue_digit_split j).1 ?_) fun ω ω' e => ?_
    · simp only [base_residue_add_up]
      exact e
    · have := congrArg (fun a => (admissible_ray_of_local_bounds p 0 a, reduce_prime_power p j a)) e
      simp only [base_residue_add_up] at this
      exact this
  have n₀ := (mem_polar_cone_of_local (W := W) u₀.1).smul c
  have f₀ := (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ (bounded_parameter_set_of_loc (W := W) u₀.1)
  have fL := (box_cone_and_is_closed_of_bounded_parameters _).1.smul c _ ((bounded_parameter_set_of_loc (W := W) hL.1).mono low)
  have evaluate_relation_family := (box_cone_and_is_closed_of_bounded_parameters (exi_114 E' (reduce_prime_power p j ∘ E))).1.smul ϱ _ ((hG.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h₂).mono fun _ _ => congrArg Prod.fst)
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.equivariant_filtration_assignment_of_approx.eqv g E hE]
  rw [upper_half_plane_twist, smul_metric_cone_box, ← (indep_dist_and_assoc h_loc_8936 n₀ f₀ fL evaluate_relation_family).2, filtration_map_eq_of_mutual_observability back bounded_polynomial_family_univ,
    filtration_map_independent_sum h_loc_8936 (fun _ _ => congrArg Prod.snd) n₀ f₀ ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ fL _ evaluate_relation_family), binary_sum_comm _ (ϱ • _),
    ← equivariant_transport_eq eqv c (uniform_pair_iff.2 ⟨u₁, h₂, h_loc_11677⟩), hG.bounded_multiplier_smul h h_loc_1054 u₁, reduction_compatible_succ, smul_metric_cone_box]

end Ari_102.PrimeLocalAnalysis
