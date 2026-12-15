module

public import P.ReduceLieEquationsNeZero_M27148

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (relation_coordinate_estimate)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ} {η l : ℝ}

theorem window_entry_eq {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ exists_group_factorization η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    localized_weight_1 η l j ϱ γ i μ = if i < j then ϱ * window_indicator η l μ else if i = j then γ μ else 0 := by
  have h0 : γ μ * (1 - window_indicator η l μ) = 0 := by
    by_cases hμ : μ ∈ exists_group_factorization η l
    · simp [window_indicator, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  have h1 : γ μ * window_indicator η l μ = γ μ := by
    by_cases hμ : μ ∈ exists_group_factorization η l
    · simp [window_indicator, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  unfold localized_weight_1
  split_ifs <;> simp [h0, h1] <;> omega
theorem inf_constant_localized_weight {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ exists_group_factorization η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ localized_weight_1 η l j ϱ γ = localized_weight_1 η l j c ((fun _ => c) ⊓ γ) := by
  have hγ' : ∀ μ ∉ exists_group_factorization η l, ((fun _ => c) ⊓ γ) μ = 0 := fun μ hμ => by simp [hγ μ hμ]
  funext i μ
  show c ⊓ localized_weight_1 η l j ϱ γ i μ = localized_weight_1 η l j c ((fun _ => c) ⊓ γ) i μ
  rw [window_entry_eq hγ, window_entry_eq hγ']
  split_ifs
  · by_cases hμ : μ ∈ exists_group_factorization η l
    · simp [window_indicator, Set.indicator_of_mem hμ, le]
    · simp [window_indicator, Set.indicator_of_notMem hμ]
  · rfl
  · simp
omit [Fact p.Prime] in
theorem integrable_of_bounded_on_interval_1 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩
theorem mean_square_window_le (h : HomogeneousEliminationData p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • exists_bounded_degree_map η l) μ : ℝ) - (l.toNNReal • window_indicator η l) μ) ^ 2 ∂rea_101 p
      ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.exists_quartic_decomposition]
  have hw : MeasurableSet (exists_group_factorization η l) := measurableSet_Ioo
  calc _ = ∫ μ in exists_group_factorization η l, (max (l - ρ * exists_bounded_degree_map η l μ) 0) ^ 2 ∂rea_101 p := by
        rw [← integral_indicator hw]
        congr 1
        funext μ
        by_cases hμ : μ ∈ exists_group_factorization η l
        · simp only [Set.indicator_of_mem hμ, window_indicator, Pi.inf_apply, Pi.smul_apply, smul_eq_mul,
            Pi.one_apply, NNReal.coe_min, NNReal.coe_mul, mul_one, Real.coe_toNNReal _ hl.le]
          rcases le_total l (ρ * exists_bounded_degree_map η l μ) with hle | hle
          · rw [min_eq_left hle, max_eq_right (by linarith)]
            ring
          · rw [min_eq_right hle, max_eq_left (by linarith)]
            ring
        · have hψ : exists_bounded_degree_map η l μ = 0 := by
            by_contra eva_108
            exact hμ ((h.degree_bound_le_smul_window μ).2.1 (pos_iff_ne_zero.2 eva_108))
          simp [Set.indicator_of_notMem hμ, window_indicator, hψ]
    _ ≤ _ := h.integral_sq_positive_part_le (ρ := ρ) (by exact_mod_cast hρ)
variable [W.IsDense] {D : CommonMeasureFamily W} {G : ReductionCompatible W j} {O : PrimeLinearModel D η l G} (h : HomogeneousEliminationData p η l)
  (hG : Num_100 D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : ReductionCompatible W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem dist_sq_eq_integral_sq_sub (hx' : O.Lift ϱ β' x') {L} (hL : siegel_uniformization_1 L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂rea_101 p := by
  rw [hx.galois_family_estimate h hG hx' hL]
  exact PrimeMeasureIndependence.sq_distance_eq_integral hx.frame_vanishing_and_independence hx'.frame_vanishing_and_independence hL h
theorem lift_truncated_weight (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ exists_group_factorization η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (bounded_multiplier_of_cell_bounds W c x) := by
  have hp : 3 ≤ p := by have := h.meromorphic_data; omega
  have hδ : measurable_bounded_on_fundamental_interval p ((fun _ => c) ⊓ β) := (measurable_bounded_on_fundamental_interval.const c).min hx.frame_vanishing_and_independence.1
  have h0 : siegel_uniformization_1 (even_coordinate_form (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) := uniformization_of_reduction_ne_zero (reduce_lie_equations_ne_zero 0)
  have hm := equiv_bounded_multiplier hx.equivariant_filtration_assignment_of_approx.eqv c
  set Q := bounded_multiplier_of_cell_bounds W c x (even_coordinate_form (lie_preservation_equations 0)) with hQ
  set ξ := c • O.G' (lie_preservation_equations 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with hξ
  have ske_100 : matrix_family_bilinear_form (O.G' (lie_preservation_equations 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.image_condition_of_nonzero_reduction h hG (reduce_lie_equations_ne_zero 0)).frame_vanishing_and_independence hδ).1 _ (by simp)
  have h_loc_21314 : isi_100 ξ ^ 2 =
      c * c * (j * det_scaled_evaluations_eq_smul η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [norm_add_sq_1, bilinear_form_smul_left, ske_100, gauss_valuation_smul, mul_pow, generator_size_sq h hG, ← pairing_self_eq_norm_sq,
      O.Z.bilinear_form_eq_integral_mul hδ hδ (by simp)]
    ring
  have up := compare_local_measure_profiles D c (measurable_bounded_transform hx.frame_vanishing_and_independence) hp (ϱ := ϱ)
    (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [window_entry_eq supp]
      split_ifs
      · by_cases hμ : μ ∈ exists_group_factorization η l <;> simp [window_indicator, hμ]
      · exact hβ μ
      · exact zero_le) hx.equivariant_filtration_assignment_of_approx.eqv hx.mab_100 sequence_locus_even_coordinate_form
  rw [inf_constant_localized_weight supp le, ← hQ, ← coefficient_bound_of_algebraic_independence, ← pairing_self_eq_norm_sq (coefficient_bound_of_algebraic_independence ..), pairing_same_level h hδ hδ h0,
    ← O.exists_computable_theta_level h hG, ← h_loc_21314] at up
  have lim := (sequence_locus_even_coordinate_form (p := p) (j := j)).tendsto_differential_average hx.equivariant_filtration_assignment_of_approx.eqv c
  have mem : ∀ i, local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations (i + 1))) ∈ local_model_submodule_2 G 1 := fun i =>
    subset_closure ⟨_, even_coordinate_average h hG hx i.succ_ne_zero hc le⟩
  have cone := fiber_closed_box_cone h hG (1 : fib_100 p j)
  have h_loc_4125 := fun N => (average_pairing_and_variance _ N).2.2.2 _ (cone.1.clo_100 cone.2) fun i _ => mem i
  have h_mem_213 : Q ∈ local_model_submodule_2 G 1 := cone.2.mem_of_tendsto lim (.of_forall h_loc_4125)
  have low : isi_100 ξ ^ 2 ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate Q) ξ := by
    have lim' : Tendsto (fun N => O.transfer_invariant_valuation_predicate (disjoint_average_norm_dist_bounds (fun i => local_differential_average c x (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations (i + 1)))) N))
        atTop (𝓝 (O.transfer_invariant_valuation_predicate Q)) := tendsto_iff_dist_tendsto_zero.2
      ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N => (fiber_map_dist_and_add h hG O.T (h_loc_4125 N) h_mem_213).1.symm)
    refine ge_of_tendsto' ((continuous_bilinear_form_1.tendsto (O.transfer_invariant_valuation_predicate Q, ξ)).comp
      (lim'.prodMk_nhds tendsto_const_nhds)) fun N => ?_
    rw [Function.comp_apply, PrimeLinearModel.transfer_invariant_valuation_predicate, adjoint_local_model_bound h hG O.T mem]
    refine le_trans ?_ ((average_pairing_and_variance _ N).1 ξ)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      h_loc_21314.trans_le (eventually_plane_integral_estimate h hG hx i.succ_ne_zero le)
  have h_loc_20795 : isi_100 (O.transfer_invariant_valuation_predicate Q) = isi_100 Q := (Mri_100.pairing_le_and_norm_eq _ _ _ Q 0).2
  have coordinate_valuation : O.transfer_invariant_valuation_predicate Q = ξ := eq_of_sq_le_of_pairing_le ((sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1
    (by rw [h_loc_20795]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up)) low
  have h_loc_20471 : SquareCornerBounds (invariant_form_matrix W (j + 1) (even_coordinate_form (lie_preservation_equations 0))) Q (coefficient_bound_of_algebraic_independence D η l j c ((fun _ => c) ⊓ β) (even_coordinate_form (lie_preservation_equations 0))) := by
    rw [← h_loc_20795, coordinate_valuation, add_le_iff_nonpos_right] at up
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm up (sq_nonneg _))
  have galois_valuation_estimate : ∀ L, siegel_uniformization_1 L →
      SquareCornerBounds (invariant_form_matrix W (j + 1) L) (bounded_multiplier_of_cell_bounds W c x L) (coefficient_bound_of_algebraic_independence D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL
    obtain ⟨g, rfl⟩ := exists_disjoint_reindexing h0 hL
    rw [← invariant_form_equiv _ g _ h0, ← hm g _ h0, coefficient_bound_of_algebraic_independence, ← (residue_profile_equivariant (measurable_bounded_transform hδ)).eqv g _ h0, SquareCornerBounds,
      weighted_pairing_invariant]
    exact h_loc_20471
  have length_sq_le := O.exists_successor_lift h hG
  refine ⟨hδ, ⟨hm, fun L hL => ?_⟩, relation_coordinate_estimate hx.equivariant_filtration_assignment_of_approx.eqv c, fun L hL => ?_, coordinate_valuation, galois_valuation_estimate⟩
  · simpa using ((galois_valuation_estimate L hL).admissible_ray_of_local_bounds hL hp (measurable_bounded_transform hδ)).1 0
  · obtain ⟨g, rfl⟩ := exists_disjoint_reindexing h0 hL
    rw [← hm g _ h0, ← length_sq_le.equivariant_filtration_assignment_of_approx.eqv g _ h0, bilinear_form_smul_invariant_1]
    refine (fiber_map_dist_and_add h hG O.T h_mem_213 (subset_closure ⟨_, length_sq_le.lift_single_coordinate_1 h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← PrimeLinearModel.transfer_invariant_valuation_predicate, coordinate_valuation, matrix_family_pairing_comm]
    exact (pairing_smul_add (O.G' (lie_preservation_equations 0)) _ c).trans (by rw [ske_100, generator_size_sq h hG, add_zero])
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages
