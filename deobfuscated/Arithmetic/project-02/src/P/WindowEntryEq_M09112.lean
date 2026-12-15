module

public import P.ReduceLieEquationsNeZero_M35046

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteAverages
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l : ℝ}

theorem window_entry_eq {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ exists_group_factorization η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    localized_weight_1 η l j ϱ γ i μ = if i < j then ϱ * window_indicator η l μ else if i = j then γ μ else 0 := by
  have off : γ * (1 - window_indicator η l) = 0 := funext fun μ => by
    by_cases h : μ ∈ exists_group_factorization η l <;> simp [window_indicator, h, hγ]
  have on : γ * window_indicator η l = γ := funext fun μ => by
    by_cases h : μ ∈ exists_group_factorization η l <;> simp [window_indicator, h, hγ]
  rw [localized_weight_1, off, on, ite_self, add_zero]
  rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]
theorem inf_constant_localized_weight {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ exists_group_factorization η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ localized_weight_1 η l j ϱ γ = localized_weight_1 η l j c ((fun _ => c) ⊓ γ) := by
  funext i μ
  rw [Pi.inf_apply, Pi.inf_apply, window_entry_eq hγ, window_entry_eq fun μ hμ => by simp [hγ μ hμ]]
  by_cases h : μ ∈ exists_group_factorization η l <;> split_ifs <;> simp [window_indicator, h, le]
omit [Fact p.Prime] in
theorem integrable_of_bounded_on_interval_1 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bounded_on_fundamental_interval p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem mean_square_window_le (h : HomogeneousEliminationData p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • exists_bounded_degree_map η l) μ : ℝ) - (l.toNNReal • window_indicator η l) μ) ^ 2 ∂rea_101 p ≤ l ^ 2 / ρ := by
  refine le_trans (le_of_eq ?_) (h.integral_sq_positive_part_le (ρ := ρ) hρ)
  rw [← integral_indicator (s := exists_group_factorization η l) measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  have hl : (l.toNNReal : ℝ) = l := Real.coe_toNNReal l (by linarith [h.exists_square_decomposition_of_quartic])
  by_cases hμ : μ ∈ exists_group_factorization η l
  · simp only [window_indicator, Set.indicator_of_mem hμ, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_min,
      NNReal.coe_mul, hl, Pi.one_apply, mul_one]
    rcases le_total l (ρ * exists_bounded_degree_map η l μ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
      ring
  · have : exists_bounded_degree_map η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.degree_bound_le_smul_window μ).2.1 e))
    simp [window_indicator, hμ, this]

variable [W.IsDense] {D : CommonMeasureFamily W} {G : ReductionCompatible W j} {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l)
  (hG : Num_100 D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : ReductionCompatible W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem dist_sq_eq_integral_sq_sub (hx' : O.Lift ϱ β' x') {L} (hL : siegel_uniformization_1 L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂rea_101 p := by
  have int : ∀ {γ γ' : ℝ → ℝ≥0}, measurable_bounded_on_fundamental_interval p γ → measurable_bounded_on_fundamental_interval p γ' → Integrable (fun μ => (γ μ * γ' μ : ℝ)) (rea_101 p) :=
    fun hγ hγ' => O.exists_computable_theta_level h hG ▸ integrable_of_bounded_on_interval_1 O.Z.measure_compl_ico_eq_zero (hγ.mul hγ')
  have sq : ∀ μ, ((β μ : ℝ) - β' μ) ^ 2 = (β μ * β μ + β' μ * β' μ) - 2 * (β μ * β' μ) := fun μ => by ring
  simp only [sq]
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, hx.independent_sum_matrix_estimate h hG hx hL, hx'.independent_sum_matrix_estimate h hG hx' hL, hx.independent_sum_matrix_estimate h hG hx' hL,
    integral_sub ((int hx.frame_vanishing_and_independence hx.frame_vanishing_and_independence).fun_add (int hx'.frame_vanishing_and_independence hx'.frame_vanishing_and_independence)) ((int hx.frame_vanishing_and_independence hx'.frame_vanishing_and_independence).const_mul 2),
    integral_add (int hx.frame_vanishing_and_independence hx.frame_vanishing_and_independence) (int hx'.frame_vanishing_and_independence hx'.frame_vanishing_and_independence), integral_const_mul]
  ring

theorem lift_truncated_weight (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ exists_group_factorization η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (bounded_multiplier_of_cell_bounds W c x) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.meromorphic_data
  have hδ : measurable_bounded_on_fundamental_interval p ((fun _ => c) ⊓ β) := (measurable_bounded_on_fundamental_interval.const c).min hx.frame_vanishing_and_independence.1
  have hL : siegel_uniformization_1 (even_coordinate_form (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) := uniformization_of_reduction_ne_zero (reduce_lie_equations_ne_zero 0)
  have eqv := equiv_bounded_multiplier hx.equivariant_filtration_assignment_of_approx.eqv c
  set Q := bounded_multiplier_of_cell_bounds W c x (even_coordinate_form (lie_preservation_equations 0)) with hQ
  set coordinate_values := c • O.G' (lie_preservation_equations 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with h_loc_11991
  have ske_100 : matrix_family_bilinear_form (O.G' (lie_preservation_equations 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero 0)).frame_vanishing_and_independence hδ).1 _ (by simp)
  have h_loc_20346 : isi_100 coordinate_values ^ 2 =
      c * c * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [norm_add_sq_1, bilinear_form_smul_left, ske_100, gauss_valuation_smul, mul_pow, generator_size_sq h hG, ← pairing_self_eq_norm_sq, O.Z.bilinear_form_eq_integral_mul hδ hδ (by simp)]
    ring
  have up := compare_local_measure_profiles D c (measurable_bounded_transform hx.frame_vanishing_and_independence) hp (ϱ := ϱ) (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [window_entry_eq supp]
      by_cases hμ : μ ∈ exists_group_factorization η l <;> split_ifs <;> simp [window_indicator, hμ, hβ]) hx.equivariant_filtration_assignment_of_approx.eqv hx.mab_100 sequence_locus_even_coordinate_form
  rw [inf_constant_localized_weight supp le, ← hQ, ← coefficient_bound_of_algebraic_independence, ← pairing_self_eq_norm_sq (coefficient_bound_of_algebraic_independence ..), pairing_same_level h hδ hδ hL, ← O.exists_computable_theta_level h hG, ← h_loc_20346] at up
  have lim := (sequence_locus_even_coordinate_form (p := p) (j := j)).tendsto_differential_average hx.equivariant_filtration_assignment_of_approx.eqv c
  have mem : ∀ i, local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations (i + 1))) ∈ local_model_submodule_2 G 1 := fun i =>
    subset_closure ⟨_, even_coordinate_average h hG hx i.succ_ne_zero hc le⟩
  have cone := fiber_closed_box_cone h hG (1 : fib_100 p j)
  have h_loc_4125 := fun N => (average_pairing_and_variance _ N).2.2.2 _ (cone.1.clo_100 cone.2) fun i _ => mem i
  have h_mem_213 : Q ∈ local_model_submodule_2 G 1 := cone.2.mem_of_tendsto lim (.of_forall h_loc_4125)
  have low : isi_100 coordinate_values ^ 2 ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate Q) coordinate_values := by
    have lim' : Tendsto (fun N => O.transfer_invariant_valuation_predicate (disjoint_average_norm_dist_bounds (fun i => local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations (i + 1)))) N)) atTop
        (𝓝 (O.transfer_invariant_valuation_predicate Q)) := tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N =>
          (fiber_map_dist_and_add h hG O.T (h_loc_4125 N) h_mem_213).1.symm)
    refine ge_of_tendsto' ((continuous_bilinear_form_1.tendsto (O.transfer_invariant_valuation_predicate Q, coordinate_values)).comp (lim'.prodMk_nhds tendsto_const_nhds))
      fun N => ?_
    rw [Function.comp_apply, PrimeLinearModel.transfer_invariant_valuation_predicate, adjoint_local_model_bound h hG O.T mem]
    refine le_trans ?_ ((average_pairing_and_variance _ N).1 coordinate_values)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      h_loc_20346.trans_le (eventually_plane_integral_estimate h hG hx i.succ_ne_zero le)
  have h_loc_20659 : isi_100 (O.transfer_invariant_valuation_predicate Q) = isi_100 Q := (Mri_100.pairing_le_and_norm_eq _ _ _ Q 0).2
  have transfer_invariant_valuation_predicate : O.transfer_invariant_valuation_predicate Q = coordinate_values := eq_of_sq_le_of_pairing_le
    ((sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by rw [h_loc_20659]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up))
    low
  have uniformized_family_estimate : SquareCornerBounds (invariant_form_matrix W (j + 1) (even_coordinate_form (lie_preservation_equations 0))) Q (coefficient_bound_of_algebraic_independence D η l j c ((fun _ => c) ⊓ β) (even_coordinate_form (lie_preservation_equations 0))) := by
    rw [← h_loc_20659, transfer_invariant_valuation_predicate, add_le_iff_nonpos_right] at up
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm up (sq_nonneg _))
  have mab_100 : ∀ L, siegel_uniformization_1 L → SquareCornerBounds (invariant_form_matrix W (j + 1) L) (bounded_multiplier_of_cell_bounds W c x L) (coefficient_bound_of_algebraic_independence D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL'
    obtain ⟨g, rfl⟩ := exists_disjoint_reindexing hL hL'
    rw [← invariant_form_equiv _ g _ hL, ← eqv g _ hL, coefficient_bound_of_algebraic_independence, ← (residue_profile_equivariant (measurable_bounded_transform hδ)).eqv g _ hL, SquareCornerBounds, weighted_pairing_invariant]
    exact uniformized_family_estimate
  have length_sq_le := O.exists_successor_lift h hG
  refine ⟨hδ, ⟨eqv, fun L hL' => ?_⟩, relation_coordinate_estimate hx.equivariant_filtration_assignment_of_approx.eqv c, fun L hL' => ?_, transfer_invariant_valuation_predicate, mab_100⟩
  · simpa using ((mab_100 L hL').admissible_ray_of_local_bounds hL' hp (measurable_bounded_transform hδ)).1 0
  · obtain ⟨g, rfl⟩ := exists_disjoint_reindexing hL hL'
    rw [← eqv g _ hL, ← length_sq_le.equivariant_filtration_assignment_of_approx.eqv g _ hL, bilinear_form_smul_invariant_1]
    refine (fiber_map_dist_and_add h hG O.T h_mem_213 (subset_closure ⟨_, length_sq_le.lift_single_coordinate_1 h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← PrimeLinearModel.transfer_invariant_valuation_predicate, transfer_invariant_valuation_predicate, matrix_family_pairing_comm]
    exact (pairing_smul_add (O.G' (lie_preservation_equations 0)) _ c).trans (by rw [ske_100, generator_size_sq h hG, add_zero])

end Ari_102.PrimeLocalAnalysis.FiniteAverages
